#!/usr/bin/env python3
"""Check the printed PDF by containment, separating lines and area.

Independent of the boundary certificate, its code, the TeX and the Lean
data. Read the tables, vectors and polygon vertex lists from the PDF. The
board and line formulas from Section 4 are transcribed below. Comparison
with the two text files is an additional test. Uses only integer and rational
arithmetic, in the power basis of w.
"""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import isqrt
from pathlib import Path
from subprocess import check_output
import re

ROOT = Path(__file__).resolve().parents[1]
PDF = ROOT/"paper"/"four-translations.pdf"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def pdf_text(mode):
    return check_output(["pdftotext", "-enc", "UTF-8", mode, PDF, "-"],
                        encoding="utf8").replace("−", "-")


def tables():
    source = pdf_text("-raw")
    compact = "".join(source.split())
    translations = re.findall(r"12v([ABCD])=\((-?\d+),s\((\d+)w-(\d+)\)\)", compact)
    check([v[0] for v in translations] == list("ABCD"), "translation vectors")
    rims = re.findall(r"(\d+(?:,\d+){3})and([ABCD]\d+(?:,[ABCD]\d+){5})\.", compact)
    check(len(rims) == 1, "polygon vertex lists")
    # Locate the data by their headers, even when the tables move or share a page.
    headers = re.split(r"Line\s+Vertices\s+Line\s+Vertices", source)
    check(len(headers) == 2, "line table header")
    a = re.split(r"\nTable\s+2\.", headers[1], maxsplit=1)[0].split("\f")[0]
    lines = [(key, value.replace(" ", ""), tuple(map(int, ids.split(","))))
             for key, value, ids in re.findall(
                 r"\b([UXZPMY])\s*=\s*(.*?)\s+(\d+(?:,\s*\d+)+)", a)]
    rows = pdf_text("-layout").splitlines()
    headers = [r for r in rows if r.split() == list("ABCD")]
    check(len(headers) == 1, "triangle table header")
    header = headers[0]
    faces = []
    for row in rows[rows.index(header)+1:]:
        if not row.strip() and faces:
            break
        for m in re.finditer(r"\((\d+),\s*(\d+),\s*(\d+)\)", row):
            mid = (m.start()+m.end())//2
            letter = min("ABCD", key=lambda c: abs(header.index(c)-mid))
            faces.append((letter, tuple(map(int, m.groups()))))
    check(len(lines) == 30 and len(faces) == 64, "cannot read the two tables")
    for name, rows in [("lines", [(k, v.upper(), *ids) for k, v, ids in lines]),
                       ("triangles", [(c, *tri) for c, tri in faces])]:
        text = (ROOT/"construction"/(name+".txt")).read_text()
        check(sorted(" ".join(map(str, r)) for r in rows) == sorted(text.splitlines()),
              "PDF disagrees with "+name+".txt")
    return lines, faces, translations, rims[0]


def product(a, b):
    p = [0]*7
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i+j] += x*y
    for i in (6, 5, 4):  # w^4 = 3 - 6 w^2
        p[i-4] += 3*p[i]
        p[i-2] -= 6*p[i]
    return tuple(p[:4])


class Number(tuple):
    def __new__(cls, a=0, b=0, c=0, d=0):
        return tuple.__new__(cls, (a, b, c, d))

    def __add__(self, other):
        return Number(*(x+y for x, y in zip(self, other)))

    def __sub__(self, other):
        return Number(*(x-y for x, y in zip(self, other)))

    def __mul__(self, other):
        return Number(*product(self, other))

    def __rmul__(self, k):
        return Number(*(k*x for x in self))

    def __truediv__(self, other):
        # Solve the multiplication matrix by exact row reduction.
        basis = [tuple(int(i == j) for i in range(4)) for j in range(4)]
        cols = [product(b, other) for b in basis]
        a = [list(map(Fraction, row)) for row in zip(*cols, self)]
        for i in range(4):
            k = next(k for k in range(i, 4) if a[k][i])
            a[i], a[k] = a[k], a[i]
            a[i] = [t/a[i][i] for t in a[i]]
            for j in range(4):
                if j != i:
                    a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
        return Number(*(r[-1] for r in a))


zero, one, w = Number(), Number(1), Number(0, 1)
s = (w*w + 3*one)/(2*one)
tau = 3*one - (13*w)/(3*one+w)
forms = dict(X=(4*one, zero, zero), Y=((-2)*w, 2*s, zero), U=(2*s, 2*w, (-1)*tau),
             Z=(zero, 4*s, zero), M=((-12)*one, 4*s, zero), P=(12*one, 4*s, zero))
# The row for Y has been multiplied by 3.


def rhs(expr):
    value = zero
    terms = re.findall(r"([+-]?)(\d*)(s?w?)", expr)
    check("".join("".join(t) for t in terms) == expr, "line equation")
    for op, n, b in terms:
        if n or b:
            k = (-1 if op == "-" else 1)*int(n or 1)
            value += k*{"": one, "s": s, "w": w, "sw": s*w}[b]
    return value


def vertex(equations):
    for (a, b, c), (u, v, z) in combinations(equations, 2):
        det = a*v-b*u
        if det != zero:
            x, y = (v*c-z*b)/det, (a*z-u*c)/det
            check(all(g*x+h*y == p for g, h, p in equations), "incorrect incidence")
            return x, y
    raise ValueError("undetermined vertex")


# Clear denominators once before the separating-line tests.
DEN = 1056


def scaled(a):
    coord = DEN*a
    check(all(x == int(x) for x in coord), "unexpected denominator")
    return tuple(map(int, coord))


def point(x, y):
    return scaled(x), scaled(y)


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def turn(a, b, c):
    return sub(product(sub(b[0], a[0]), sub(c[1], a[1])),
               product(sub(b[1], a[1]), sub(c[0], a[0])))


# Enclose the positive root between consecutive multiples of 10^(-25).
N = 10**25
L = isqrt(isqrt(12*N**4)-3*N**2)


def polynomial(x):
    return x**4+6*N*N*x*x-3*N**4


@cache
def sign(a):
    if not any(a):
        return 0
    lo = sum(x*N**(3-i)*(L+int(x < 0))**i for i, x in enumerate(a))
    if lo > 0:
        return 1
    hi = sum(x*N**(3-i)*(L+int(x > 0))**i for i, x in enumerate(a))
    check(hi < 0, "unresolved sign")
    return -1


def edges(t):
    return zip(t, t[1:]+t[:1])


def apart(t, u):
    return any(all(sign(turn(a, b, p)) <= 0 for p in u) for a, b in edges(t))


def verify(board, faces, count):
    """A supporting line separates open interiors. A missing point of
    the closed cover would leave positive area in the convex board.
    """
    areas = [turn(*t) for t in faces]
    check(all(sign(x) > 0 for x in areas), "orientation")
    fan = [turn(board[0], board[j-1], board[j]) for j in range(2, len(board))]
    total = tuple(map(sum, zip(*areas)))
    check(total == tuple(map(sum, zip(*fan))) == scaled((3*DEN)*s), "area")
    corners = set(p for t in faces for p in t)
    check(len(corners) == count, "vertex count")
    for p in corners:
        check(all(sign(turn(a, b, p)) >= 0 for a, b in edges(board)), "outside board")
    pairs = 0
    for t, u in combinations(faces, 2):
        check(apart(t, u) or apart(u, t), "no separating edge")
        pairs += 1
    print("OK:", count, "vertices,", pairs, "separated pairs, containment and area")


def main():
    check(polynomial(L) < 0 < polynomial(L+1), "root bracket")
    lines, faces, translations, (rim4, rim6) = tables()
    equations = defaultdict(list)
    for key, value, ids in lines:
        a, b, h = forms[key]
        for i in ids:
            equations[i].append((a, b, (3 if key == "Y" else 1)*rhs(value)-h))
    check(sorted(equations) == list(range(46)), "index range")
    pts = [vertex(equations[i]) for i in range(46)]
    cx, cy = tau/(4*one), tau*s*w/(12*one)
    p, q = (3*one-s*w)/(4*one), (3*one+s*w)/(4*one)
    square = [point(cx+p, cy+q), point(cx-q, cy+p), point(cx-p, cy-q), point(cx+q, cy-p)]
    hexagon = [point(x*one/(2*one), y*s/(2*one)) for x, y in
               [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]]
    vectors = {c: (int(a)*one/(12*one), s*(int(b)*w-int(d)*one)/(12*one))
               for c, a, b, d in translations}
    check(len(set(vectors.values())) == 4, "distinct vectors")

    def moved(name, i):
        u, v = vectors[name]
        return point(pts[i][0]+u, pts[i][1]+v)

    check([point(*pts[int(i)]) for i in rim4.split(",")] == square, "square rim")
    corners = [(t[0], int(t[1:])) for t in rim6.split(",")]
    check(set(corners) <= {(c, i) for c, ids in faces for i in ids}, "hexagon labels")
    check([moved(*corner) for corner in corners] == hexagon, "hexagon rim")
    print("OK: both counterclockwise vertex lists")
    verify(square, [[point(*pts[i]) for i in ids] for _, ids in faces], 46)
    verify(hexagon, [[moved(name, i) for i in ids] for name, ids in faces], 47)


if __name__ == "__main__":
    main()

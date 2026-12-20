#!/usr/bin/env python3
"""Exact checks for the printed square-to-hexagon construction.

Only the standard library is used. Parsing, intersections, endpoint
identification and triangle signs use rational operations throughout.
The Lean file generated below is data, never a trusted computation.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import argparse
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
COLORS = "ABCD"


def require(test, message):
    if not test:
        raise ValueError(message)


class K(tuple):
    """a + b*S + (c + d*S)*W, where S^2 = 3 and W^2 = 2*S - 3."""

    def __new__(cls, a=0, b=0, c=0, d=0):
        return tuple.__new__(cls, map(Fraction, (a, b, c, d)))

    def __add__(self, other):
        if not isinstance(other, K):
            other = K(other)
        return K(*(a+b for a, b in zip(self, other)))

    __radd__ = __add__

    def __neg__(self):
        return K(*(-x for x in self))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, K):
            return K(*(a*other for a in self))
        a, b, c, d = self
        e, f, g, h = other
        return K(a*e + 3*b*f - 3*c*g - 9*d*h + 6*(c*h+d*g),
                 a*f + b*e + 2*(c*g+3*d*h) - 3*(c*h+d*g),
                 a*g + c*e + 3*(b*h+d*f), a*h + b*g + c*f + d*e)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, K):
            return K(*(a/other for a in self))
        a, b, c, d = other
        t = K(a, b, -c, -d)
        u, v, _, _ = t*other
        return self * t * K(u, -v) / (u*u-3*v*v)

    def lower(self):
        """A rational lower bound on 10000 times this value."""
        return 10000*self[0] + sum(a*(p if a >= 0 else p+1)
                                    for a, p in zip(self[1:], (17320, 6812, 11799)))

    def positive(self):
        return self.lower() > 0


ZERO, ONE, S, W = K(), K(1), K(0, 1), K(0, 0, 1)
TAU = 3 - 13*W/(3+W)
FORMS = {  # a*x+b*y+h in Cartesian coordinates
    "X": (K(4), ZERO, ZERO), "Y": (-2*W/3, 2*S/3, ZERO),
    "U": (2*S, 2*W, -TAU), "Z": (ZERO, 4*S, ZERO),
    "P": (K(12), 4*S, ZERO), "M": (K(-12), 4*S, ZERO),
}
VECTORS = [(-3*ONE/4, S*(10*W-6)/12), (ZERO, S*(7*W-6)/12),
           (ZERO, S*(13*W-12)/12), (3*ONE/4, S*(16*W-6)/12)]
CENTER = (TAU/4, TAU*S*W/12)
RADIUS = ((3-S*W)/4, (3+S*W)/4)


def add(p, q):
    return p[0]+q[0], p[1]+q[1]


def sub(p, q):
    return p[0]-q[0], p[1]-q[1]


def det(p, q):
    return p[0]*q[1] - p[1]*q[0]


def turn(p, q, r):
    return det(sub(q, p), sub(r, p))


def hosts():
    p = RADIUS
    square = []
    for _ in range(4):
        square.append(add(CENTER, p))
        p = -p[1], p[0]
    hexagon = [(ONE, ZERO), (ONE/2, S/2), (-ONE/2, S/2),
               (-ONE, ZERO), (-ONE/2, -S/2), (ONE/2, -S/2)]
    return square, hexagon


def scalar(expression):
    terms = re.findall(r"([+-]?)(\d*)(SW|S|W|)", expression)
    t = ZERO
    require("".join("".join(e) for e in terms) == expression, "invalid scalar")
    for sign, n, basis in terms:
        if n or basis:
            unit = {"": ONE, "S": S, "W": W, "SW": S*W}[basis]
            t += (-1 if sign == "-" else 1)*int(n or "1")*unit
    return t


def lines():
    for row in (HERE/"lines.txt").read_text().splitlines():
        name, value, *vertices = row.split()
        yield name, value, list(map(int, vertices))


def vertices():
    rows = defaultdict(list)
    for form, value, ids in lines():
        a, b, h = FORMS[form]
        for i in ids:
            rows[i].append((a, b, scalar(value)-h))
    require(sorted(rows) == list(range(46)), "vertex indices")
    result = []
    for i in range(46):
        for l, m in combinations(rows[i], 2):
            d = det(l, m)
            if d != ZERO:
                a, b, e = l
                c, f, g = m
                x, y = (e*f-b*g)/d, (a*g-e*c)/d
                break
        else:
            raise ValueError(f"undetermined vertex {i}")
        require(all(a*x+b*y == z for a, b, z in rows[i]), f"inconsistent vertex {i}")
        result.append((x, y))
    require(len(set(result)) == len(result), "repeated vertex")
    return result


def triangles():
    data = {name: [] for name in COLORS}
    for row in (HERE/"triangles.txt").read_text().splitlines():
        name, i, j, k = row.split()
        data[name].append((int(i), int(j), int(k)))
    return list(data.values())


def edges(cycle):
    return list(zip(cycle, cycle[1:]+cycle[:1]))


def reduced(chain):
    e = Counter(chain)
    return list((e - Counter((j, i) for i, j in chain)).elements())


def balance(points, triangles, board):
    """Cancel identical edges, then check each remaining supporting line.

    A line is balanced if its start and end multisets agree. Insert
    flat triangles to express that identity in the Lean certificate.
    """
    rim = [points.index(z) for z in board]
    chain = [e for t in triangles for e in edges(t)] + edges(rim[::-1])
    left = reduced(chain)
    flats, cycles = [], []
    while left:
        i, j = left[0]
        require(i != j, "collapsed edge")
        on = {a for a, x in enumerate(points) if turn(points[i], points[j], x) == ZERO}
        line = [(a, b) for a, b in left if a in on and b in on]
        left = [(a, b) for a, b in left if a not in on or b not in on]
        require(Counter(a for a, _ in line) == Counter(b for _, b in line),
                f"unbalanced line through {i}, {j}")
        cycles.append(len(line))
        flats.extend((b, a, i) for a, b in line if i not in (a, b))
    require(not reduced(chain+[e for f in flats for e in edges(f)]), "edge reversal")
    return rim+[rim[0]], flats, sorted(cycles)


def build(points, groups, shifts):
    require(len(shifts) == len(set(shifts)) == len(groups) == 4, "four motions")
    target, moved = [], []
    total = ZERO
    for group, v in zip(groups, shifts):
        require(group, "empty label")
        for tri in group:
            require(all(0 <= i < len(points) for i in tri), "bad vertex")
            d = turn(*(points[i] for i in tri))
            require(d.positive(), f"nonpositive or unresolved triangle {tri}")
            total += d
            image = []
            for i in tri:
                q = add(points[i], v)
                if q not in target:
                    target.append(q)
                image.append(target.index(q))
            moved.append(tuple(image))
    require(total == 3*S, "incorrect total area")
    boards = hosts()
    results = [balance(points, sum(groups, []), boards[0]), balance(target, moved, boards[1])]
    return target, moved, results


def coords(z):
    ns = [a*264 for x in z for a in x]
    require(all(a.denominator == 1 for a in ns), "nonintegral coordinate coding")
    return [int(a) for a in ns]


def brackets(values):
    return "⟨" + ", ".join(map(str, values)) + "⟩"


def point(z):
    a = coords(z)
    return brackets([brackets(a[:4]), brackets(a[4:])])


def wrap(entries, width=94):
    lines = [""]
    for item in entries:
        if lines[-1] and len(lines[-1])+len(item) > width:
            lines.append("")
        lines[-1] += item+", "
    return "[\n    "+",\n    ".join(s[:-2] for s in lines)+"]"


def lean(points, groups, shifts, target, moved, results):
    text = ["""import FourTranslations.Mesh

/-! # Indexed data for the square and the regular hexagon

Generated by construction/certificate.py from the two tables in the paper.
Entries are pairs of coefficient vectors in the basis 1, S, W, SW
with common denominator 264. The rim repeats the starting vertex.
-/
namespace FourTranslations.Cert.Example
"""]
    for name, pts, (rim, flats, _) in zip(("square", "hexagon"), (points, target), results):
        text.append(f"""def {name} : Mesh where
  points := {wrap(map(point, pts))}
  rim := {rim}
  flats := {wrap(map(brackets, flats))}
""")
    images = iter(moved)
    for name, group, v in zip(COLORS, groups, shifts):
        pairs = [brackets([brackets(t), brackets(next(images))]) for t in group]
        text.append(f"""def batch{name} : Batch where
  v := {point(v)}
  pairs := {wrap(pairs)}
""")
    text.append("""/-- The six linear forms in the construction table. -/
inductive Key where
  | X | Y | U | Z | P | M
  deriving DecidableEq

structure Row where
  key : Key
  rhs : Scalar
  ids : List ℕ

def rows : List Row := [""")
    for name, val, ids in lines():
        t = scalar(val)
        require(all(a.denominator == 1 for a in t), "non-integral right hand side")
        text.append(f"  ⟨.{name}, {brackets(t)}, {ids}⟩,")
    text[-1] = text[-1][:-1] + "]\n"
    text.append("end FourTranslations.Cert.Example\n")
    return "\n".join(text)


def check_readout(pts, groups, target, moved, results):
    """Check the additional arithmetic details printed in the text."""
    for p, a, b in ((17320, 3, 0), (6812, -3, 2), (11799, -9, 6)):
        # p/10000 < sqrt(a + b*sqrt(3)) < (p+1)/10000.
        lo = p*p - a*10**8
        hi = (p+1)**2 - a*10**8
        t = 3*(b*10**8)**2
        require((lo < 0 or lo*lo < t) and hi > 0 and t < hi*hi, "radical interval")
    require(list(map(len, groups)) == [19, 15, 19, 11], "triangle counts")
    lower = min(turn(*(pts[i] for i in tri)).lower()*264**2 for g in groups for tri in g)
    require(lower == 3587760, "determinant bound")
    print("minimum scaled determinant lower bound", lower)
    for g in groups:
        for i, j in reduced([e for t in g for e in edges(t)]):
            require(any(i in ids and j in ids for _, _, ids in lines()), "unlisted cut line")
    a, b, c, d = VECTORS
    e, u, t = sub(d, a), sub(b, a), sub(b, c)
    require(e == (3*ONE/2, S*W/2), "square edge")
    require(add(e, add(u, u)) == (3*ONE, ZERO), "hexagon horizontal")
    require(add(sub(e, add(u, u)), add(t, t)) == (ZERO, S), "hexagon vertical")
    square, hexagon = hosts()
    require([pts[i] for i in (33, 0, 5, 45)] == square, "square rim")
    require([add(pts[i], v) for v, i in [(d, 26), (b, 32), (a, 27), (a, 9), (c, 4),
            (c, 28)]] == hexagon, "hexagon rim")
    for (points, faces, polygon, sizes), (_, _, groupsizes) in zip([
        (pts, sum(groups, []), square, [3, 3, 3, 3, 4, 4, 4, 5, 6, 7]),
        (target, moved, hexagon, [3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6]),
    ], results):
        require(groupsizes == sizes, "line group sizes")
        rim = [points.index(z) for z in polygon]
        remaining = reduced([e for tri in faces for e in edges(tri)]+edges(rim[::-1]))
        if points is pts:
            cycle = [0, 1, 2, 3, 5]
        else:
            require(len(points) == 47, "translated vertex count")
            require(add(pts[22], a) == add(pts[2], c), "shared endpoint")
            cycle = [points.index(add(pts[i], v)) for v, i in [(a, 9), (a, 22), (c, 4)]]
        require(all(edge in remaining for edge in edges(cycle)), "example chain")


def negatives(pts, groups):
    def reject(g, v, reason):
        try:
            build(pts, g, v)
        except ValueError as e:
            require(reason in str(e), f"unexpected rejection {e}")
            return
        raise AssertionError("invalid example accepted")

    g = [l[:] for l in groups]
    g[0][0] = g[0][0][::-1]
    reject(g, VECTORS, "nonpositive")
    g[0].pop(0)
    reject(g, VECTORS, "total area")
    v = VECTORS[:]
    v[1] = add(v[1], (ONE/264, ZERO))
    reject(groups, v, "unbalanced line")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the Lean data")
    args = parser.parse_args()
    pts, groups = vertices(), triangles()
    target, moved, results = build(pts, groups, VECTORS)
    for title, p, (_, flats, cycles) in zip(("square", "hexagon"), (pts, target), results):
        print(title, len(p), "vertices,", len(flats), "flat triples, line sizes", cycles)
    print("positive triangle counts", list(map(len, groups)), "total area 3 sqrt(3)/2")
    check_readout(pts, groups, target, moved, results)
    output = ROOT/"FourTranslations"/"Data.lean"
    source = lean(pts, groups, VECTORS, target, moved, results)
    if args.write:
        output.write_text(source)
    require(output.read_text() == source, "Lean data differ from construction")
    negatives(pts, groups)
    print("OK: both boundaries, data agreement, three negative controls")


if __name__ == "__main__":
    main()

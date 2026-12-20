#!/usr/bin/env python3
"""Build the paper twice, once from the submission archive, in clean directories."""
import argparse
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

PAPER = Path(__file__).resolve().parent
PDF = PAPER/"four-translations.pdf"
ARCHIVE = PAPER.parent/"submission"/"hexagon.zip"
NAMES = ("main.tex", "diagram.tex", "lines.tex", "triangles.tex")
ENV = dict(os.environ, TZ="UTC", SOURCE_DATE_EPOCH="1797724800", FORCE_SOURCE_DATE="1")


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def make_zip():
    data = io.BytesIO()
    with zipfile.ZipFile(data, "w") as z:
        for name in NAMES:
            entry = zipfile.ZipInfo(name, date_time=(2026, 12, 20, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, (PAPER/name).read_bytes())
    return data.getvalue()


def latex(directory):
    pdf = directory/"main.pdf"
    previous = None
    for _ in range(4):
        r = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                            "-file-line-error", "-interaction=nonstopmode", "main.tex"],
                           capture_output=True, env=ENV, cwd=directory)
        require(not r.returncode, (r.stdout+r.stderr).decode(errors="replace")[-2000:])
        if previous == pdf.read_bytes():
            break
        previous = pdf.read_bytes()
    else:
        raise RuntimeError("PDF did not stabilize in four passes")
    log = (directory/"main.log").read_text(errors="replace")
    bad = re.findall(r"(?m)^.*(?:Warning:|Overfull |Underfull |Missing character:).*$", log)
    require(not bad, "Unresolved TeX diagnostics\n"+"\n".join(bad))
    info = re.search(r"Output written on main\.pdf \((\d+) pages?,", log)
    require(info and int(info.group(1)) > 0, "no pages in the output")
    return pdf.read_bytes(), int(info.group(1))


def check(portable, write):
    packed = make_zip()
    if not write:
        require(packed == ARCHIVE.read_bytes(), "submission archive differs")
    with tempfile.TemporaryDirectory() as temp:
        a, b = Path(temp)/"source", Path(temp)/"zip"
        a.mkdir()
        b.mkdir()
        for name in NAMES:
            (a/name).write_bytes((PAPER/name).read_bytes())
        with zipfile.ZipFile(io.BytesIO(packed)) as z:
            require(tuple(z.namelist()) == NAMES and z.testzip() is None, "archive entries")
            for name in NAMES:
                require(z.read(name) == (a/name).read_bytes(), "archive mismatch "+name)
                (b/name).write_bytes(z.read(name))
        pdf, pages = latex(a)
        require((pdf, pages) == latex(b), "PDF built from the archive differs")
    if write:
        ARCHIVE.parent.mkdir(exist_ok=True)
        PDF.write_bytes(pdf)
        ARCHIVE.write_bytes(packed)
    if not portable:
        require(PDF.read_bytes() == pdf, "committed PDF differs, check the TeX distribution")
    print(f"OK: {pages} pages, no layout or reference warnings, source and ZIP builds identical")
    print("Rebuilt PDF SHA-256", hashlib.sha256(pdf).hexdigest())
    print("Submission ZIP SHA-256", hashlib.sha256(packed).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--portable", action="store_true",
                         help="allow the PDF to differ across TeX distributions")
    options.add_argument("--write", action="store_true", help="replace PDF and ZIP")
    args = parser.parse_args()
    check(args.portable, args.write)

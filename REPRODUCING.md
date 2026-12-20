# Reproducing the checks

Run commands at the repository root on 64-bit Linux. Use a fresh checkout,
Git, Bash, Python 3.10 or later, and [Elan](https://github.com/leanprover/elan).
The Python checks use only the standard library. The first build needs network
access for the toolchain, dependencies and Mathlib cache. All project sources,
construction data and reference outputs are in this repository.

## Lean proof and statement

~~~sh
sha256sum --strict --check SHA256SUMS
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake exe cache get
bash verification/verify.sh
~~~

The version is Lean 4.19.0. The [Lake manifest](lake-manifest.json) pins all
nine dependencies, including Mathlib v4.19.0. Keep the manifest in place. The
script runs the exact construction checks, checks for common proof shortcuts,
builds [the root module](FourTranslations.lean) with `lake build` and runs

~~~sh
lake env lean -s 65536 verification/Statement.lean
~~~

The last command checks a separately written, expanded statement, three
instances and the [axiom lists](verification/axioms.txt). For the proof
alone, run `lake build`. Set `LEAN_NUM_THREADS=2` to limit parallelism.

## Exact dissection and figures

~~~sh
python3 construction/certificate.py
python3 construction/illustrate.py
~~~

The first script reads [the lines](construction/lines.txt) and
[the triangles](construction/triangles.txt) in the notation of Section 4,
with capitals S and W for the two radicals. Each line entry gives a form,
its value and a list of indices required to lie on that line. The list
need not include every point on the line. Each triangle entry gives its letter
and a counterclockwise triple. The script solves the incidence equations,
compares oriented edges line by line, exercises three rejection cases
and compares the generated [Lean data](FourTranslations/Data.lean).
The second script checks the two TeX tables, the TikZ drawing and the SVG.

To regenerate those files intentionally, pass `--write` to the two scripts
in that order. Run the proof checks again after changing any mathematical
input. Only the plotting step rounds coordinates.

To check the construction directly from the committed PDF, install
Poppler's `pdftotext` (`poppler-utils` on Debian or Ubuntu) and run

~~~sh
python3 verification/readback.py
~~~

The script locates the four vectors in (6), Tables 1 and 2 and the two
counterclockwise vertex lists by their content, independently of page
numbering. It uses the polygon and line formulas transcribed in the
script, reconstructs the triangles and checks the outer vertices,
containment, pairwise separation and area in each position.
The [audit](AUDIT.md) explains why these tests suffice.

## Paper and submission ZIP

Use pdfLaTeX with the AMS classes, Latin Modern, Mathtools, Booktabs,
Microtype, TikZ, Geometry and Hyperref. On Ubuntu the workflow lists
the TeX Live packages. No shell escape, BibTeX, external fonts to install
by hand or graphics converter is needed.

~~~sh
python3 paper/build.py
~~~

The script builds the four sources in isolation, checks the exact ZIP
members and repeats the build from the archive in a second empty directory.
It requires the PDF to stabilize with no unresolved references or box
warnings and compares both PDFs with the committed PDF. It fixes the PDF
timestamp to 2026-12-20 00:00 UTC and normalizes ZIP metadata. The recorded
build used pdfTeX 1.40.26 (TeX Live 2025/dev, Debian). On another TeX
distribution use `python3 paper/build.py --portable` to compare the two local
builds while allowing differences from the reference PDF. To replace both
artifacts after editing, use `python3 paper/build.py --write`.

The submission archive is [submission/hexagon.zip](submission/hexagon.zip).
For a plain build, extract it, change into the extracted directory and run
`pdflatex -no-shell-escape -halt-on-error main.tex` until references
stabilize. The archive is self-contained for compilation. It links to the
formalization and contains no proof code.

## Optional kernel checks

After the Lake build, the following commands use a C/C++ build toolchain,
Rust and Cargo (tested with Rust 1.89.0). They build separate tools in a
temporary directory. The tool revisions match the [audit](AUDIT.md).

~~~sh
tools=$(mktemp -d)
git clone https://github.com/leanprover/lean4checker.git "$tools/lean4checker"
git -C "$tools/lean4checker" checkout --detach e11f65c651edd58d68ba260015d2bfde5102cd7f
(cd "$tools/lean4checker" && lake build lean4checker)
git clone https://github.com/leanprover/lean4export.git "$tools/lean4export"
git -C "$tools/lean4export" checkout --detach bae5a4a9c1cddec1fd97a82907cb5be9da884b2d
(cd "$tools/lean4export" && lake build lean4export)
git clone https://github.com/ammkrn/nanoda_lib.git "$tools/nanoda"
git -C "$tools/nanoda" checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
(cd "$tools/nanoda" && cargo build --release --locked --bin nanoda_bin)

checker="$tools/lean4checker/.lake/build/bin/lean4checker"
exporter="$tools/lean4export/.lake/build/bin/lean4export"
nanoda="$tools/nanoda/target/release/nanoda_bin"
LEAN_NUM_THREADS=2 lake env "$checker" -v FourTranslations
python3 verification/external.py "$exporter" "$nanoda"
~~~

The first replay uses Lean's own kernel on each module against its imports.
For a replay from a fresh environment including imported constants,
run `lake env "$checker" -v --fresh FourTranslations.Printed`. The root
file imports only this module. The fresh replay can take substantially
longer.

[external.py](verification/external.py) exports eight theorem roots,
runs the independent Rust type checker on their transitive dependencies,
and compares the reconstructed [types](verification/external-types.txt).
It also tests two deliberate failures. Pass a new directory name as a
third argument to keep the exports and logs (allow 500 MB). The expected
failures are checked by their diagnostics. These tools are optional for
normal use and are separate from the CI build.

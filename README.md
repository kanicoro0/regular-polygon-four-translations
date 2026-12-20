# Four translations between regular polygons

[Paper (PDF)](paper/four-translations.pdf) · [LaTeX](paper/main.tex) · [Lean statement](FourTranslations/Article.lean) · [Reproduction](REPRODUCING.md) · [Audit](AUDIT.md)

**Theorem.** Let two regular polygons have the same positive area and different
numbers of sides. There are placements admitting a dissection by at most four
translations exactly for the square and the regular hexagon. The minimum for
that pair is four.

A piece may be a disconnected finite union of closed polygonal regions, with
holes allowed. We count distinct translation vectors. Each placement is an
exact cover with pairwise disjoint interiors. Boundaries may be shared.

![The square and the regular hexagon at the same scale. All regions of one colour move by a single vector.](construction/dissection-centered.gif)

The [static diagram](construction/dissection.svg) marks corresponding points with letters. The [lines](construction/lines.txt)
and [triangles](construction/triangles.txt) specify the figure exactly.
The paper gives all data needed to check the construction.

## Check the result

With Lean 4.19.0 via Elan and Python 3 installed, run

~~~sh
lake exe cache get
bash verification/verify.sh
~~~

This runs the ordinary `lake build` and checks the statement, axioms, construction,
tables and figures. Mathlib is pinned to v4.19.0. The main theorems are
`FourTranslations.Article.classification` and `FourTranslations.Article.minimum`.
The [independent statement check](verification/Statement.lean) expands the
dissection condition using only standard mathematical definitions.

The [pdfLaTeX submission archive](submission/hexagon.zip) contains only
the four TeX files. The [reproduction guide](REPRODUCING.md) also covers the
external kernel check and building the PDF from the archive.

Version 1.0.0 · [Cite this work](CITATION.md) · [Licences](LICENSE.md) · [Research roles](ATTRIBUTION.md)

AI-assisted research under human direction. The manuscript has not been peer reviewed.

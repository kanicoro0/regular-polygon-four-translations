# Final audit of *Four translations between regular polygons*

Version 1.0.0, 20 December 2026. This is a technical audit of the manuscript,
the formal proof and the distribution. It does not constitute peer review.

## Statement and scope

For natural numbers `m,n ≥ 3` with `m ≠ n` and a real number `A > 0`,
fix any natural budget `k ≤ 4`. The proposition proved is

~~~text
possible m n A k  ↔  ((m = 4 ∧ n = 6) ∨ (m = 6 ∧ n = 4)) ∧ k = 4.
~~~

The classification uses existential placements, including independent
orientations. Necessity holds for every pair of placements. For both
orders of the square and hexagon, `Article.minimum` gives the least
element of the set of all sufficient budgets, with no bound on that set.

The [article statement](FourTranslations/Article.lean) has the following
interpretation. The [separate check](verification/Statement.lean) repeats
the proposition without using project-specific definitions and applies
the theorem by definitional equality.

| Condition | Formal content |
| --- | --- |
| Regular polygons | Each is the real convex hull of the vertices obtained by multiplying a nonzero complex radius by successive powers of the standard primitive root and adding the centre. |
| Equal positive area | The two planar Lebesgue measures, converted to real numbers, equal the specified positive `A`. Finiteness and the area formula follow from `regular_volume` and `Article.polygon_area`. |
| Pieces | Each is the union of a nonempty list of closed triangle hulls. Positive determinant fixes the order of the three vertices and excludes degeneracy. A polygonal region can be subdivided into convex cells and triangulated. No connectedness or simplicity condition is imposed on the union. |
| Motions | An injective map from `Fin q` into the plane, with `0 < q ≤ k`. The same index selects the source set, vector and translated image. |
| Boundary | Equality of unions and pairwise disjoint interiors hold separately in both positions. A boundary point may occur in more than one piece. No pointwise assignment of shared edges is asserted. |

`Article.possible_iff` proves the equivalence with the internal representation
for **every** budget. In particular, there is no assumed reduction to a
finite list of orientations, coordinates or cut patterns in the lower bound.
The paper and Lean both use the triangle-union definition of a piece.
The observation about triangulating a region given by its boundary explains
the usual geometric interpretation of this definition.
A count of connected components or an arbitrary measurable partition would
be a different problem.

## Proof correspondence

Names below are relative to `FourTranslations`. The article uses ordinary
boundary subdivision. Lean uses one-sided indicator values, sampled off all
the edge lines, to avoid choosing a common triangulation. The two arguments
give the same endpoint identity.

| Paper | Checked step | Sources |
| --- | --- | --- |
| Section 1 | `regular_eq_convexHull`, `triangle_eq_convexHull`, `regular_volume`, `piece_iff` and `tiles_iff` | [Hull](FourTranslations/Hull.lean), [Area](FourTranslations/Area.lean), [Article](FourTranslations/Article.lean) |
| Section 2, (1) | A quadratic perturbation avoids the finitely many lines. Jumps telescope along each line. The ray crossing formula gives `regular_weight`. | [Probe](FourTranslations/Probe.lean), [Corners](FourTranslations/Corners.lean), [Balance](FourTranslations/Balance.lean), [Boundary](FourTranslations/Boundary.lean), [Directional](FourTranslations/Directional.lean) |
| (2)–(3) | `difference_rank`, `linear_transport`, `product_transport`, `parity`, `moment_at`. Lean pulls forms on the quotient back to forms vanishing on the difference span. Product transport compares the source with the shifted target. For even side counts, opposite sides remove the dependence on the centre. | [Span](FourTranslations/Span.lean), [Transport](FourTranslations/Transport.lean), [Trace](FourTranslations/Trace.lean) |
| Lemma 2 | `Vanishes.signed`, `Vanishes.small`, `Vanishes.sixfold` and `Balanced.dichotomy`. The latter gives one inclusion at a time. | [Collapse](FourTranslations/Collapse.lean) |
| (4) and Lemma 3 | `degree_bound` proves the lower bound on dimension needed from (4). `disjoint_radii` compares the squared length ratio under two embeddings. For the square and dodecagon with parallel sides, a nonzero intersection would put the ratio and hence √2 in a fixed field that excludes √2. | [Span](FourTranslations/Span.lean), [Conductor](FourTranslations/Conductor.lean), [SignTransfer](FourTranslations/SignTransfer.lean), [Scale](FourTranslations/Scale.lean), [Separation](FourTranslations/Separation.lean) |
| End of Section 3 | With no parallel sides the square–dodecagon pair forces the dodecagon span into `V`. For the square and hexagon, `Balanced.square_hexagon` gives vanishing on the square and containment of the hexagon span in `V`. The paper uses `Vanishes.square_side` to exhibit a third independent vector. Lean's `special_rank` obtains the same bound from the dimension of the projected square span. `ordered_obstruction` applies `rank_obstruction` to actual dissections. | [Rank](FourTranslations/Rank.lean), [Lower](FourTranslations/Lower.lean) |
| Section 4, (6)–(7) and Tables 1–2 | `Cert.Example.table_unique` determines all 46 points. `Cert.Example.printed` checks the four specific unions and their images for any solution of the incidence equations. | [Data](FourTranslations/Data.lean), [Lines](FourTranslations/Lines.lean), [Boards](FourTranslations/Boards.lean), [Printed](FourTranslations/Printed.lean) |
| Boundary verification | `Batch.valid` checks signs and all translated corners. `Mesh.boundary` proves equality of oriented chains, and `tiles_of_boundary` proves exact coverage and pairwise disjoint interiors in each position. | [Coordinates](FourTranslations/Coordinates.lean), [Mesh](FourTranslations/Mesh.lean), [Checks](FourTranslations/Checks.lean), [Reassembly](FourTranslations/Reassembly.lean) |
| Theorem 1 | `Cert.Example.realization`, `Admits.rescale`, `Moves.symm`, `Article.classification` and `Article.minimum` | [Example](FourTranslations/Example.lean), [Similarity](FourTranslations/Similarity.lean), [Classification](FourTranslations/Classification.lean), [Article](FourTranslations/Article.lean) |

## Exact certificate

The [two input tables](construction/) generate both the printed tables and
the Lean data. The Python check uses rational arithmetic in the basis
`1,s,w,sw`. It reconstructs the coordinates by solving pairs of line
equations. Lean independently proves that the supplied points are exactly
their solutions. It checks the finite tests by kernel reduction. No external
computation or floating-point sign is an axiom of the proof.

The existence proof in `Article.classification` uses the coordinates
directly. The link to the shorter description in print is a separate
result. In `Cert.Example`, `table_sound` supplies a solution of Table 1,
`table_unique` identifies every solution on the 46 indices, and `printed`
proves both covers for any such solution with the vectors in (6).

Table 1 specifies enough incidences to determine the points. It includes
the four supporting lines of the square. Further incidences are possible,
for example vertex 28 also lies on `X = 2`. The cut directions can be
checked separately from the tilings. Cancel opposite edges within each
column of Table 2. For each remaining edge, Table 1 lists both endpoints
on one line. The [certificate check](construction/certificate.py) tests
this before comparing the Lean data. Auxiliary edges inside a single
piece need not have one of the six directions.

* The four columns have 19, 15, 19 and 11 positively oriented triangles.
  The sum of their doubled areas is `3s`. The smallest determinant lower
  bound after scaling by `10000 × 264²` is 3,587,760.
* The square and hexagon have 46 and 47 distinct mesh vertices.
  After opposite-edge cancellation the square has 42 directed edges
  in 10 balanced lines and the hexagon has 46 in 12 balanced lines.
* The formal check adds 22 collinear triples on each side to express
  subdivision. Their contributions vanish by collinearity. It checks
  permutation under edge reversal. The flat triples are never pieces.
* Reversing one triangle, omitting it, and shifting one letter by an
  extra `(1/264,0)` were rejected by the sign, area and boundary checks
  respectively. The diagram uses rounded coordinates only for display.

### Checking the typeset construction

The [PDF check](verification/readback.py) extracts the four vectors in
(6), both tables and the two counterclockwise vertex lists. It compares
the tables with the text files and solves for the vertices again. The
polygon and line formulas are transcribed from Section 4. The script
checks both vertex lists against the polygons, including the letters
attached to the translated vertices. It uses the power basis of the
positive root of `w⁴ + 6w² − 3 = 0` and rational intervals for signs.

On each board all 64 triangles lie in the polygon. For each of the 2,016
pairs, a supporting line of one triangle separates the two interiors.
The sum of the areas equals the area of the polygon computed by a fan.
The finite union is closed, so a missed point would leave a relatively
open subset of positive area. This verifies both covers without using
boundary cancellation.

Five deliberately corrupted PDFs were rejected. In separate copies we
swapped two square vertices, changed a hexagon label, changed one
translation coefficient, changed an index in Table 1 and reversed a
triangle in Table 2.

## Verification record

* Lean 4.19.0, Mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
  All nine dependency revisions matched the manifest. A separate checkout
  with the pinned dependencies and no project build outputs passed the
  ordinary `lake build` and [verification script](verification/verify.sh).
  The library has 37 modules plus its import root.
* The [axiom output](verification/axioms.txt) agreed exactly. The only
  dependencies on axioms are `propext`, `Classical.choice` and `Quot.sound`.
  The expanded theorem type and the cases `6 → 4` with four vectors,
  `4 → 6` with three, and `4 → 12` with four were checked.
* The revision preserves the Lean sources, statement check, manifest and
  toolchain. The ordinary build, statement and axiom checks, lean4checker
  replay of all 38 modules and nanoda check were repeated.
  An earlier replay with `--fresh FourTranslations.Printed` started with an
  empty environment and also passed, including the imports from Mathlib.
  This took 30 min 27 s on the audit machine. The checker skips unsafe and
  partial declarations as documented in its implementation.
* In a separate check, the Rust kernel nanoda 0.4.33 accepted all 38,228
  declarations in the transitive export of the eight listed
  [roots](verification/external-types.txt), including dependencies from
  Lean and Mathlib. This count describes the export only. Its SHA-256 was
  `74028e7c0bffee56895832d1c76f1bfdf9189e30c1557482a13dfe2fc5b008ae`.
  The checker rejected a missing axiom permission and a different proof
  substituted for the classification proof with its type left intact.
* Two isolated pdfLaTeX builds, one from the four source files and one
  from the ZIP, agreed byte for byte. All nine pages, the vector drawing,
  table indices, citations and cross-references were inspected. All 48
  internal links resolve, including links to all 11 references. The ZIP
  contains four TeX sources. It has no Lean files or external graphics
  dependency. A plain pdfLaTeX build of `main.tex` from the ZIP without
  a fixed timestamp gave the same text and identical page images at 144 dpi.
  All seven numbered formulas were compared with the earlier manuscript
  and agree apart from punctuation. The diagram, tables and README
  animation are unchanged.

## Scope of the references

The classification proof is self-contained. The references identify
related results and the origin of the sign argument.

* The Hadwiger–Glur criterion is stated and recovered in Kiss and
  Laczkovich, Theorem 1.5 and Remarks 1.6, item 3. The use of a rank-zero
  invariant follows Grepstad and Lev, Sections 5.1–5.2 and 5.5, and Lev and
  Liu, Section 1.4. The subgroup need not be a lattice. The paper uses
  additivity and invariance only.
* The reference to Busschop identifies the Wolfram demonstration by
  title and URL. Its publisher record establishes the subject of the
  illustration. No piece count, motion type or book page is attributed
  to it. The work of Kranakis, Krizanc and Urrutia and that of Gardner
  and Laczkovich are described at the level of their published abstracts.
* The connected-interior result is Theorem 1.1 of the cited version of
  *A four-piece lower bound*. Its Appendix A supplies the sign argument.
  The two-piece comparisons use the polygonal result in Kish and the
  measurable pentagon case in DannyExperiments. Saito's Theorems 1 and 3
  concern a regular polygon with at least five sides and a rectangle.
  The three-translation obstruction excludes the hexagon from its scope.
  Section 6 treats the collinear and lattice cases.

See [Reproducing the checks](REPRODUCING.md) for pinned checker revisions,
commands and the distinction between local and portable PDF comparisons.
[SHA256SUMS](SHA256SUMS) covers the tracked distribution except itself.
The checks do not certify a submission service or constitute a submission.

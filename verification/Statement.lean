import FourTranslations

/-!
# Independent statement check

No definitions from the library under test occur in the proposition below.
The last line of the proof checks agreement by definitional equality.
-/

open MeasureTheory Set
open scoped ComplexConjugate Real
namespace Statement

noncomputable def board (n : ℕ) (o r : ℂ) :=
  convexHull ℝ (Set.range fun j : Fin n =>
    o + r * Complex.exp (↑(2 / (n:ℝ) * π) * Complex.I) ^ (j:ℕ))

theorem check {m n k : ℕ} {A : ℝ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ne : m ≠ n) (ha : 0 < A) (hk : k ≤ 4) :
    (∃ (c r d s : ℂ) (q : ℕ) (v : Fin q → ℂ) (U : Fin q → Set ℂ),
      r ≠ 0 ∧ s ≠ 0 ∧ volume.real (board m c r) = A ∧ volume.real (board n d s) = A ∧
      0 < q ∧ q ≤ k ∧ Function.Injective v ∧
      (∀ i, ∃ l : List (ℂ × ℂ × ℂ), l ≠ [] ∧
        (∀ p ∈ l, 0 < (conj (p.2.1 - p.1) * (p.2.2 - p.1)).im) ∧
        U i = ⋃ p ∈ {p | p ∈ l}, convexHull ℝ ({p.1,p.2.1,p.2.2} : Set ℂ)) ∧
      ((⋃ i, U i) = board m c r ∧
        Pairwise (fun i j => Disjoint (interior (U i)) (interior (U j)))) ∧
      ((⋃ i, (fun z => z + v i) '' U i) = board n d s ∧
        Pairwise (fun i j => Disjoint (interior ((fun z => z + v i) '' U i))
          (interior ((fun z => z + v j) '' U j))))) ↔
    ((m = 4 ∧ n = 6) ∨ (m = 6 ∧ n = 4)) ∧ k = 4 :=
  FourTranslations.Article.classification hm hn ne ha hk

end Statement

open FourTranslations
open FourTranslations.Article

example (A : ℝ) (h : 0 < A) : possible 6 4 A 4 :=
  (Article.classification (by decide) (by decide) (by decide) h le_rfl).mpr (by decide)

example (A : ℝ) (h : 0 < A) : ¬ possible 4 6 A 3 := by
  rw [Article.classification (by decide) (by decide) (by decide) h (by decide)]
  decide

example (A : ℝ) (h : 0 < A) : ¬ possible 4 12 A 4 := by
  rw [Article.classification (by decide) (by decide) (by decide) h le_rfl]
  decide

#print axioms Statement.check
#print axioms FourTranslations.Article.classification
#print axioms FourTranslations.Article.minimum
#print axioms FourTranslations.Article.possible_iff
#print axioms FourTranslations.Vanishes.square_side
#print axioms FourTranslations.Cert.Example.table_unique
#print axioms FourTranslations.Cert.Example.printed
#print axioms FourTranslations.Cert.Example.square_to_hexagon

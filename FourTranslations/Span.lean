import FourTranslations.Regular
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.PowerBasis

/-! # The rational span of the radii and of the translation differences -/
namespace FourTranslations
open Module Conjugates Finset
open scoped Classical
noncomputable section

abbrev Space := Submodule ℚ ℂ

def radii (n : ℕ) (u : ℂ) : Space :=
  Submodule.span ℚ (Set.range fun i : Fin n => radial n u i)

instance (n : ℕ) (u : ℂ) : FiniteDimensional ℚ (radii n u) :=
  Module.Finite.span_of_finite ℚ (Set.finite_range _)

theorem radial_mem {n : ℕ} (hn : 3 ≤ n) (u : ℂ) (i : ℕ) : radial n u i ∈ radii n u := by
  apply Submodule.subset_span
  exact ⟨⟨i%n,Nat.mod_lt _ (by omega)⟩,congrArg (u * ·) (step_mod (by omega : 0 < n) i).symm⟩

theorem radii_le {n : ℕ} {u : ℂ} {V : Space}
    (h : ∀ i, i < n → radial n u i ∈ V) : radii n u ≤ V := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact h _ i.isLt

theorem degree_bound {n : ℕ} {u : ℂ} (hn : 3 ≤ n) (hu : u ≠ 0) :
    n.totient ≤ finrank ℚ (radii n u) := by
  have hp : 0 < n := by omega
  letI : NeZero (n : ℚ) := ⟨by positivity⟩
  have deg : (minpoly ℚ (step n)).natDegree = n.totient := by
    rw [← (step_primitive hp).minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hp),Polynomial.natDegree_cyclotomic]
  have h : LinearIndependent ℚ (fun i : Fin n.totient => step n ^ (i:ℕ)) := by
    rw [← deg]
    exact linearIndependent_pow _
  have inj : Function.Injective (LinearMap.mulLeft ℚ u) := fun _ _ => mul_left_cancel₀ hu
  have fi := finrank_span_eq_card (h.map' _ (LinearMap.ker_eq_bot.mpr inj))
  rw [Fintype.card_fin] at fi
  rw [← fi]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact radial_mem hn u i

theorem degree_two {n : ℕ} (h : 3 ≤ n) : 2 ≤ n.totient := by
  obtain ⟨k,e⟩ := Nat.totient_even (by omega : 2 < n)
  have := Nat.totient_pos.mpr (by omega : 0 < n)
  omega

/-- Besides ±1 there is a unit strictly between them. -/
theorem degree_four {n : ℕ} (hn : 8 ≤ n) (ev : Even n) : 4 ≤ n.totient := by
  obtain ⟨k,rfl⟩ := ev
  obtain ⟨u,lo,hi,co⟩ : ∃ u : ℕ, 1 < u ∧ u < k+k-1 ∧ (k+k).Coprime u := by
    rcases Nat.even_or_odd k with h|h
    · refine ⟨1+k,by omega,by omega,?_⟩
      rw [← two_mul,Nat.coprime_mul_iff_left,Nat.coprime_two_left]
      exact ⟨by rw [add_comm]; exact h.add_odd (by decide),
        (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left k)).symm⟩
    · refine ⟨2+k,by omega,by omega,?_⟩
      rw [← two_mul,Nat.coprime_mul_iff_left,Nat.coprime_two_left]
      exact ⟨Even.add_odd (by decide) h,
        (Nat.coprime_add_self_left.mpr (Nat.coprime_two_left.mpr h)).symm⟩
  have a : (k+k).Coprime (k+k-1) := by
    rw [Nat.coprime_self_sub_right (by omega)]
    exact Nat.coprime_one_right _
  have incl : ({1,u,k+k-1} : Finset ℕ) ⊆
      (range (k+k)).filter (Nat.Coprime (k+k)) := by
    intro i h
    simp only [mem_filter,mem_range]
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨by omega,Nat.coprime_one_right _⟩
    · exact ⟨by omega,co⟩
    exact ⟨by omega,a⟩
  have h := card_le_card incl
  rw [card_insert_of_not_mem (by simp; omega), card_insert_of_not_mem (by simp; omega),
    card_singleton, ← Nat.totient_eq_card_coprime] at h
  obtain ⟨_,_⟩ := Nat.totient_even (by omega : 2 < k+k)
  omega

variable {ι : Type} [Fintype ι]

/-- The common translation has been removed. -/
def differences (v : ι → ℂ) (j : ι) : Space :=
  Submodule.span ℚ (Set.range fun i : {i // i ≠ j} => v i - v j)

instance (v : ι → ℂ) (j : ι) : FiniteDimensional ℚ (differences v j) :=
  Module.Finite.span_of_finite ℚ (Set.finite_range _)

omit [Fintype ι] in
theorem difference_mem (v : ι → ℂ) (i j : ι) : v i - v j ∈ differences v j := by
  by_cases e : i = j
  · rw [e,sub_self]; exact zero_mem _
  exact Submodule.subset_span ⟨⟨i,e⟩,rfl⟩

theorem difference_rank (v : ι → ℂ) (j : ι) :
    finrank ℚ (differences v j) < Fintype.card ι := by
  have h : finrank ℚ (differences v j) ≤ Fintype.card {i // i ≠ j} :=
    finrank_range_le_card (R := ℚ) _
  exact lt_of_le_of_lt h (Fintype.card_subtype_lt (by simp : ¬ j ≠ j))

end
end FourTranslations

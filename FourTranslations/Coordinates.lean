import FourTranslations.Geometry
import Mathlib.Tactic.LinearCombination

/-! # Exact coordinates for the two boards

Use the basis 1, S, W, SW, with S² = 3 and W² = 2S - 3. We need
only a sound sufficient test for strict positivity. Lower bounds
with denominator 10000 suffice for all the determinants.
-/
namespace FourTranslations.Cert
open scoped Real
noncomputable section

def S : ℝ := √3
def W : ℝ := √(2*S-3)

theorem S_sq : S^2 = 3 := Real.sq_sqrt (by norm_num)

theorem S_bounds : 17320508/10000000 < S ∧ S < 17320509/10000000 := by
  have h : 0 ≤ S := Real.sqrt_nonneg _
  constructor <;> nlinarith [S_sq]

theorem W_sq : W^2 = 2*S-3 :=
  Real.sq_sqrt (by linarith [S_bounds.1])

theorem W_bounds : 68125/100000 < W ∧ W < 681251/1000000 := by
  obtain ⟨a,b⟩ := S_bounds
  have h : 0 ≤ W := Real.sqrt_nonneg _
  constructor <;> nlinarith [W_sq]

theorem SW_bounds : 11799 < 10000*(S*W) ∧ 10000*(S*W) < 11800 := by
  obtain ⟨a,b⟩ := S_bounds
  obtain ⟨c,d⟩ := W_bounds
  constructor
  · nlinarith only [a,c,mul_pos (sub_pos.mpr a) (sub_pos.mpr c)]
  nlinarith only [a,b,c,d,mul_pos (sub_pos.mpr b) (by linarith : 0 < W)]

end

structure Scalar where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Inhabited, BEq

namespace Scalar

noncomputable def val (v : Scalar) : ℝ := v.a + v.b*S + (v.c + v.d*S)*W

def plus (x y : Scalar) : Scalar := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def minus (x y : Scalar) : Scalar := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def times (x y : Scalar) : Scalar :=
  ⟨x.a*y.a + 3*x.b*y.b - 3*x.c*y.c - 9*x.d*y.d + 6*(x.c*y.d+x.d*y.c),
   x.a*y.b + x.b*y.a + 2*(x.c*y.c+3*x.d*y.d)-3*(x.c*y.d+x.d*y.c),
   x.a*y.c + x.c*y.a + 3*(x.b*y.d+x.d*y.b),
   x.a*y.d + x.b*y.c + x.c*y.b + x.d*y.a⟩

theorem val_plus (x y : Scalar) : (x.plus y).val = x.val + y.val := by
  simp [plus,val];ring

theorem val_minus (x y : Scalar) : (x.minus y).val = x.val - y.val := by
  simp [minus,val];ring

theorem val_times (x y : Scalar) : (x.times y).val = x.val * y.val := by
  unfold times val
  dsimp
  push_cast
  linear_combination
    - ((x.c : ℝ)+x.d*S)*(y.c+y.d*S) * W_sq -
    ((x.b : ℝ)*y.b + (x.b*y.d+x.d*y.b)*W +
      x.d*y.d*(2*S-3) + 2*(x.c*y.d+x.d*y.c)) * S_sq

def lower (i p : ℤ) := if 0 ≤ i then i*p else i*(p+1)

def positive (x : Scalar) : Bool := decide
  (0 < x.a*10000 + lower x.b 17320 + lower x.c 6812 + lower x.d 11799)

theorem lower_le (i p : ℤ) (x : ℝ) (h : p < 10000*x) (k : 10000*x < (p:ℝ)+1) :
    (lower i p : ℝ) ≤ (i:ℝ)*(10000*x) := by
  unfold lower
  split
  next hi => rw [Int.cast_mul];exact mul_le_mul_of_nonneg_left h.le (by exact_mod_cast hi)
  next hi =>
    push_cast
    exact mul_le_mul_of_nonpos_left k.le (by exact_mod_cast le_of_not_ge hi)

theorem positive_val (x : Scalar) (h : x.positive = true) : 0 < x.val := by
  have b := lower_le x.b 17320 S (by norm_num;linarith [S_bounds.1]) (by norm_num;linarith [S_bounds.2])
  have c := lower_le x.c 6812 W (by norm_num;linarith [W_bounds.1]) (by norm_num;linarith [W_bounds.2])
  have d := lower_le x.d 11799 (S*W) (by norm_num;exact SW_bounds.1) (by norm_num;exact SW_bounds.2)
  have v := (Int.cast_pos (R := ℝ)).mpr (of_decide_eq_true h)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat] at v
  unfold val
  linarith only [b,c,d,v]

def zero (x : Scalar) : Bool := decide (x = ⟨0,0,0,0⟩)

theorem zero_val (x : Scalar) (h : x.zero = true) : x.val = 0 := by
  rw [show x = ⟨0,0,0,0⟩ from of_decide_eq_true h]
  simp [val]

end Scalar

structure Point where
  x : Scalar
  y : Scalar
  deriving DecidableEq, Inhabited, BEq

namespace Point

noncomputable def loc (p : Point) : ℂ := ⟨p.x.val/264, p.y.val/264⟩

def plus (p q : Point) : Point := ⟨p.x.plus q.x, p.y.plus q.y⟩

theorem loc_plus (p q : Point) : (p.plus q).loc = p.loc + q.loc := by
  apply Complex.ext <;> simp [loc, plus, Scalar.val_plus,add_div]

def det (p q r : Point) : Scalar :=
  ((q.x.minus p.x).times (r.y.minus p.y)).minus ((q.y.minus p.y).times (r.x.minus p.x))

theorem turn_loc (p q r : Point) :
    turn p.loc q.loc r.loc = (det p q r).val / 264^2 := by
  simp [turn,cross_def,loc,det,Scalar.val_minus,Scalar.val_times];ring

theorem pos {p q r : Point} (h : (det p q r).positive = true) :
    0 < turn p.loc q.loc r.loc := by
  rw [turn_loc]
  exact div_pos (Scalar.positive_val _ h) (by norm_num)

theorem collinear {p q r : Point} (h : (det p q r).zero = true) :
    turn p.loc q.loc r.loc = 0 := by
  rw [turn_loc,Scalar.zero_val _ h,zero_div]

end Point
end FourTranslations.Cert

import FourTranslations.Coordinates
import FourTranslations.Reassembly
import Mathlib.Data.List.Sort

/-! # Checking an indexed mesh

To account for T-junctions we may add zero-area triples. After this
operation the multiset of directed edges, including the reversed rim,
must be unchanged by reversing every edge. The sorting order has no
bearing on soundness. Only permutation of the input is used.
-/

namespace FourTranslations.Cert

abbrev Edge := ℕ × ℕ

structure Tri where
  i : ℕ
  j : ℕ
  k : ℕ

def Tri.edges (t : Tri) : List Edge := [(t.i,t.j),(t.j,t.k),(t.k,t.i)]

structure Mesh where
  points : List Point
  rim : List ℕ
  flats : List Tri

namespace Mesh

def point (m : Mesh) (i : ℕ) := m.points.getD i default

def det (m : Mesh) (t : Tri) := Point.det (m.point t.i) (m.point t.j) (m.point t.k)

def atRim (m : Mesh) (i : ℕ) := m.rim.getD i 0

def border (m : Mesh) (n : ℕ) : List Edge :=
  (List.range n).map fun i => (m.atRim i,m.atRim (i+1))

def chain (m : Mesh) (n : ℕ) (tri : List Tri) : List Edge :=
  tri.flatMap Tri.edges ++ m.flats.flatMap Tri.edges ++ (m.border n).map Prod.swap

abbrev order (a b : Edge) := 100*a.1+a.2 ≤ 100*b.1+b.2

def paired (e : List Edge) := e.insertionSort order == (e.map Prod.swap).insertionSort order

def flat (m : Mesh) := m.flats.all fun t => (m.det t).zero

noncomputable section

def loc (m : Mesh) (i : ℕ) := (m.point i).loc

def value (m : Mesh) (w : ChainTest) (e : Edge) := w.edge (m.loc e.1) (m.loc e.2)

def eval (m : Mesh) (w : ChainTest) (t : Tri) :=
  w.edge (m.loc t.i) (m.loc t.j) + w.edge (m.loc t.j) (m.loc t.k) +
  w.edge (m.loc t.k) (m.loc t.i)

def IsRim (m : Mesh) (n : ℕ) (o r : ℂ) :=
  ∀ i ≤ n, m.loc (m.atRim i) = vertex n o r i

variable (m : Mesh) (w : ChainTest)

theorem reverse_sum (l : List Edge) :
    ((l.map Prod.swap).map (m.value w)).sum = -(l.map (m.value w)).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [show m.value w e.swap = -m.value w e from w.flip _ _];abel

theorem paired_zero {l : List Edge} (h : paired l = true) : (l.map (m.value w)).sum = 0 := by
  have e := eq_of_beq h
  have p := List.perm_insertionSort order l
  rw [e] at p
  have q := p.symm.trans (List.perm_insertionSort order _)
  have g := (q.map (m.value w)).sum_eq
  rw [m.reverse_sum w] at g
  omega

theorem flatMap_sum (tri : List Tri) :
    ((tri.flatMap Tri.edges).map (m.value w)).sum = (tri.map (m.eval w)).sum := by
  induction tri with
  | nil => rfl
  | cons a l h =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,h]
    simp [Tri.edges,value,eval,add_assoc]

theorem flat_sum (h : m.flat = true) : (m.flats.map (m.eval w)).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have p : turn (m.loc t.i) (m.loc t.j) (m.loc t.k) = 0 :=
    Point.collinear (List.all_eq_true.mp h _ ht)
  rw [eval,w.split _ _ _ p,w.flip,neg_add_cancel]

theorem border_sum {n : ℕ} {o r : ℂ} (h : m.IsRim n o r) :
    ((m.border n).map (m.value w)).sum = w.rim n o r := by
  have e : (List.range n).toFinset = Finset.range n := by ext;simp
  rw [border,List.map_map,← List.sum_toFinset _ List.nodup_range,e]
  apply Finset.sum_congr rfl
  intro i hi
  have l := Finset.mem_range.mp hi
  simp only [Function.comp_apply,value,h i l.le,h (i+1) l]

theorem boundary {n : ℕ} {o r : ℂ} {tri : List Tri} (h : m.IsRim n o r)
    (z : m.flat = true) (p : paired (m.chain n tri) = true) :
    (tri.map (m.eval w)).sum = w.rim n o r := by
  have a := m.paired_zero w p
  rw [chain,List.map_append,List.sum_append,List.map_append,List.sum_append,
    flatMap_sum,flatMap_sum,flat_sum _ _ z,reverse_sum,border_sum _ _ h] at a
  omega

end
end Mesh

/-- One positive triangle seen on both boards. -/
structure Match where
  src : Tri
  dst : Tri

structure Batch where
  v : Point
  pairs : List Match

namespace Batch

def valid (b : Batch) (m n : Mesh) :=
  b.pairs.all fun p => (m.det p.src).positive &&
    decide ((m.point p.src.i).plus b.v = n.point p.dst.i) &&
    decide ((m.point p.src.j).plus b.v = n.point p.dst.j) &&
    decide ((m.point p.src.k).plus b.v = n.point p.dst.k)

noncomputable section

variable {m n : Mesh} {b : Batch}

private theorem facts (h : b.valid m n = true) (a : {p // p ∈ b.pairs}) :
    0 < turn (m.loc a.val.src.i) (m.loc a.val.src.j) (m.loc a.val.src.k) ∧
    m.loc a.val.src.i + b.v.loc = n.loc a.val.dst.i ∧
    m.loc a.val.src.j + b.v.loc = n.loc a.val.dst.j ∧
    m.loc a.val.src.k + b.v.loc = n.loc a.val.dst.k := by
  have g := List.all_eq_true.mp h _ a.property
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g
  refine ⟨Point.pos g.1.1.1,?_⟩
  simp only [Mesh.loc,← Point.loc_plus,g.1.1.2,g.1.2,g.2,and_self]

attribute [local irreducible] valid Mesh.loc

def faces (h : b.valid m n = true) : List Face :=
  b.pairs.attach.map fun (a : {p // p ∈ b.pairs}) =>
    ⟨m.loc a.val.src.i,m.loc a.val.src.j,m.loc a.val.src.k,
      by exact (facts (m := m) (n := n) (b := b) h a).1⟩

theorem faces_ne (h : b.valid m n = true) (e : b.pairs ≠ []) : faces (m := m) (n := n) (b := b) h ≠ [] := by
  simp [faces,e]

theorem source_sum (h : b.valid m n = true) (w : ChainTest) :
    w.total (faces (m := m) (n := n) (b := b) h) = ((b.pairs.map Match.src).map (m.eval w)).sum := by
  rw [ChainTest.total,faces,List.map_map,List.map_map]
  exact congrArg List.sum (List.attach_map_val (f := m.eval w ∘ Match.src) (l := b.pairs))

theorem dest_sum (h : b.valid m n = true) (w : ChainTest) :
    w.total ((faces (m := m) (n := n) (b := b) h).map (Face.move b.v.loc)) =
    ((b.pairs.map Match.dst).map (n.eval w)).sum := by
  rw [ChainTest.total,faces,List.map_map,List.map_map,List.map_map,
    ← List.attach_map_val (f := n.eval w ∘ Match.dst)]
  congr 1
  apply List.map_congr_left
  intro a _
  obtain ⟨_,u,v,z⟩ := facts (m := m) (n := n) (b := b) h a
  simp only [Function.comp_apply,ChainTest.face,Face.move,u,v,z,Mesh.eval]

end
end Batch

end FourTranslations.Cert

import PSDHighGirth.Graph.PartialMatching
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace PSDHighGirth.Graph.PartialMatching

universe u
variable {V : Type u}

def toSimpleGraph (M : PartialMatching V) : SimpleGraph V where
  Adj v w := M.mate v = some w
  symm := ⟨fun _ _ h => M.reverse h⟩
  loopless := ⟨M.no_fixed⟩

@[simp] theorem toSimpleGraph_adj (M : PartialMatching V) (v w : V) :
    M.toSimpleGraph.Adj v w ↔ M.mate v = some w := Iff.rfl

variable [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

omit [DecidableEq V] in
theorem neighbors_of_mate (M : PartialMatching V) {v w : V}
    (h : M.mate v = some w) :
    M.toSimpleGraph.neighborFinset v = {w} := by
  ext x
  simp [h, eq_comm]

omit [DecidableEq V] in
theorem neighbors_of_uncovered (M : PartialMatching V) {v : V}
    (h : M.mate v = none) :
    M.toSimpleGraph.neighborFinset v = ∅ := by
  ext x
  simp [h]

omit [DecidableEq V] in
theorem degree_of_mate (M : PartialMatching V) {v w : V}
    (h : M.mate v = some w) : M.toSimpleGraph.degree v = 1 := by
  rw [SimpleGraph.degree, M.neighbors_of_mate h]
  simp

omit [DecidableEq V] in
theorem degree_of_uncovered (M : PartialMatching V) {v : V}
    (h : M.mate v = none) : M.toSimpleGraph.degree v = 0 := by
  rw [SimpleGraph.degree, M.neighbors_of_uncovered h]
  rfl

omit [DecidableEq V] in
theorem degree_le_one (M : PartialMatching V) (v : V) :
    M.toSimpleGraph.degree v ≤ 1 := by
  cases h : M.mate v with
  | none => rw [M.degree_of_uncovered h]; exact Nat.zero_le _
  | some w => rw [M.degree_of_mate h]

theorem protected_union_degree (M : PartialMatching V) (B : SimpleGraph V)
    (hdisj : Disjoint B M.toSimpleGraph) (v : V) :
    (B ⊔ M.toSimpleGraph).degree v =
      B.degree v + M.toSimpleGraph.degree v := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_sup,
    Finset.card_union_of_disjoint (SimpleGraph.disjoint_neighborFinset_of_disjoint B
      M.toSimpleGraph v hdisj)]
  rfl

theorem protected_union_degree_two_or_three (M : PartialMatching V) (B : SimpleGraph V)
    (hB : ∀ v, B.degree v = 2 ∨ B.degree v = 3)
    (hdisj : Disjoint B M.toSimpleGraph)
    (hsupport : ∀ v, M.Covered v → B.degree v = 2) (v : V) :
    (B ⊔ M.toSimpleGraph).degree v = 2 ∨
      (B ⊔ M.toSimpleGraph).degree v = 3 := by
  rw [M.protected_union_degree B hdisj]
  cases h : M.mate v with
  | none => simpa [M.degree_of_uncovered h] using hB v
  | some w =>
      rw [hsupport v ⟨w, h⟩, M.degree_of_mate h]
      exact Or.inr rfl

theorem protected_union_deficient_iff (M : PartialMatching V) (B : SimpleGraph V)
    (hdisj : Disjoint B M.toSimpleGraph)
    (hsupport : ∀ v, M.Covered v → B.degree v = 2) (v : V) :
    (B ⊔ M.toSimpleGraph).degree v = 2 ↔
      B.degree v = 2 ∧ M.mate v = none := by
  rw [M.protected_union_degree B hdisj]
  cases h : M.mate v with
  | none => simp [M.degree_of_uncovered h]
  | some w => simp [hsupport v ⟨w,h⟩, M.degree_of_mate h]

end PSDHighGirth.Graph.PartialMatching

#print axioms PSDHighGirth.Graph.PartialMatching.toSimpleGraph
#print axioms PSDHighGirth.Graph.PartialMatching.protected_union_deficient_iff

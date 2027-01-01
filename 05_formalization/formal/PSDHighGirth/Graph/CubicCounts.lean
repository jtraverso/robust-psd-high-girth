import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Sum
import Lean.Elab.Tactic.Omega

namespace PSDHighGirth.Graph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cubic_edge_count (hG : ∀ v, G.degree v = 3) :
    2 * Fintype.card G.edgeSet = 3 * Fintype.card V := by
  rw [SimpleGraph.card_edgeSet, ← G.sum_degrees_eq_twice_card_edges]
  simp [hG, Nat.mul_comm]

theorem cubic_degree_constraint_count (hG : ∀ v, G.degree v = 3) :
    2 * Fintype.card (G.edgeSet ⊕ V) = 5 * Fintype.card V := by
  rw [Fintype.card_sum]
  have h := cubic_edge_count G hG
  omega

#print axioms cubic_degree_constraint_count
end PSDHighGirth.Graph

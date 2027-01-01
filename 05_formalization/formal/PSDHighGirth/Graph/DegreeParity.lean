import PSDHighGirth.Graph.MatchingGraph
import PSDHighGirth.Graph.MatchingImage
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace PSDHighGirth.Graph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

noncomputable def degreeTwoFinset (B : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => B.degree v = 2)

omit [DecidableEq V] in
@[simp] theorem mem_degreeTwoFinset (B : SimpleGraph V) (v : V) :
    v ∈ degreeTwoFinset B ↔ B.degree v = 2 := by simp [degreeTwoFinset]

omit [DecidableEq V] in
/-- For an even-order graph with degrees two and three, the number of
degree-two vertices is even, by the handshaking lemma. -/
theorem degreeTwoFinset_card_even (B : SimpleGraph V)
    (hB : ∀ v, B.degree v = 2 ∨ B.degree v = 3) (hN : Even (Fintype.card V)) :
    Even (degreeTwoFinset B).card := by
  classical
  have heq : Finset.univ.filter (fun v => ¬Odd (B.degree v)) = degreeTwoFinset B := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_degreeTwoFinset]
    rcases hB v with h | h <;> simp [h, show Odd (3 : ℕ) from ⟨1, rfl⟩]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun v : V => Odd (B.degree v))
  rw [heq, Finset.card_univ] at hc
  obtain ⟨n, hn⟩ := hN
  obtain ⟨k, hk⟩ := B.even_card_odd_degree_vertices
  refine ⟨n - k, ?_⟩
  omega

namespace PartialMatching

def empty : PartialMatching V where
  mate := fun _ => none
  no_fixed := by intro v h; cases h
  reverse := by intro v w h; cases h

omit [Fintype V] [DecidableEq V] in
@[simp] theorem empty_mate (v : V) : (empty : PartialMatching V).mate v = none := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem empty_toSimpleGraph : (empty : PartialMatching V).toSimpleGraph = ⊥ := by
  ext v w
  simp [toSimpleGraph]

omit [DecidableEq V] in
@[simp] theorem empty_coveredFinset : (empty : PartialMatching V).coveredFinset = ∅ := by
  ext v
  simp [mem_coveredFinset, Covered]

omit [DecidableEq V] in
theorem coveredFinset_subset_degreeTwoFinset (M : PartialMatching V) (B : SimpleGraph V)
    (h : ∀ v, M.Covered v → B.degree v = 2) :
    M.coveredFinset ⊆ degreeTwoFinset B := by
  intro v hv
  exact (mem_degreeTwoFinset B v).mpr (h v ((M.mem_coveredFinset v).mp hv))

theorem exists_two_uncovered_of_card (M : PartialMatching V) (B : SimpleGraph V)
    (hsupport : ∀ v, M.Covered v → B.degree v = 2)
    (hcard : M.coveredFinset.card + 2 ≤ (degreeTwoFinset B).card) :
    ∃ a b : V, a ≠ b ∧ B.degree a = 2 ∧ B.degree b = 2 ∧
      M.mate a = none ∧ M.mate b = none := by
  classical
  have hsub := M.coveredFinset_subset_degreeTwoFinset B hsupport
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have htwo : 1 < (degreeTwoFinset B \ M.coveredFinset).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
  rcases Finset.mem_sdiff.mp ha with ⟨haB, haM⟩
  rcases Finset.mem_sdiff.mp hb with ⟨hbB, hbM⟩
  refine ⟨a, b, hab, (mem_degreeTwoFinset B a).mp haB,
    (mem_degreeTwoFinset B b).mp hbB, ?_, ?_⟩
  · exact (M.uncovered_iff a).mp (fun h => haM ((M.mem_coveredFinset a).mpr h))
  · exact (M.uncovered_iff b).mp (fun h => hbM ((M.mem_coveredFinset b).mpr h))

end PartialMatching
end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.degreeTwoFinset_card_even
#print axioms PSDHighGirth.Graph.PartialMatching.exists_two_uncovered_of_card

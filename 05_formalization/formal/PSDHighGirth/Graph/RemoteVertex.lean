import PSDHighGirth.Graph.FiniteBFS
import PSDHighGirth.Graph.MatchingImage

/-! Remote vertices from an actual graph, using proved rooted ball bounds. -/
namespace PSDHighGirth.Graph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

theorem exists_remote_vertex (G : SimpleGraph V) (M : PartialMatching V)
    (a b p q : V) (C : Finset V) (g : ℕ) (hg : 4 ≤ g)
    (hdeg : ∀ v, G.degree v ≤ 3) (ha : G.degree a ≤ 2) (hb : G.degree b ≤ 2)
    (hmb : M.mate b = none) (hC : C.card = 2 ^ g) :
    ∃ w ∈ C,
      (∀ walk : G.Walk w a, g - 1 ≤ walk.length) ∧
      (∀ y, M.mate w = some y → ∀ walk : G.Walk y b, g - 1 ≤ walk.length) ∧
      w ≠ p ∧ w ≠ q := by
  classical
  let A := (bfs G a (g - 2)).seen
  let B := (bfs G b (g - 2)).seen
  let X := 2 ^ (g - 1)
  have hA : A.card + 1 ≤ X := by
    have h := bfs_seen_card_add_one_le G a ha hdeg (g - 2)
    have heq : g - 2 + 1 = g - 1 := by omega
    simpa [A, X, heq] using h
  have hB : B.card + 1 ≤ X := by
    have h := bfs_seen_card_add_one_le G b hb hdeg (g - 2)
    have heq : g - 2 + 1 = g - 1 := by omega
    simpa [B, X, heq] using h
  have hbB : b ∈ B := center_mem_seen G b (g - 2)
  have hX : 2 ≤ X := by
    have hpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨b, hbB⟩
    omega
  have hXC : 2 * X ≤ C.card := by
    have heq : g = (g - 1) + 1 := by omega
    rw [hC, heq, pow_succ]
    simp [X, Nat.mul_comm]
  obtain ⟨w, hwC, hwA, hwB, hwp, hwq⟩ :=
    M.exists_remote A B C b p q hbB hmb X hX hA hB hXC
  refine ⟨w, hwC, ?_, ?_, hwp, hwq⟩
  · intro walk
    by_contra hn
    have hlen : walk.length ≤ g - 2 := by omega
    exact hwA (mem_seen_of_walk G a walk hlen)
  · intro y hwy walk
    by_contra hn
    have hlen : walk.length ≤ g - 2 := by omega
    apply hwB
    exact (M.mem_imageFinset B w).mpr
      ⟨y, mem_seen_of_walk G b walk hlen, M.reverse hwy⟩

omit [Fintype V] [DecidableEq V] in
theorem cross_walk_bound (G : SimpleGraph V) {a w y : V} {g : ℕ}
    (hg : 2 ≤ g) (hwy : G.Adj w y)
    (haw : ∀ walk : G.Walk w a, g - 1 ≤ walk.length) :
    ∀ walk : G.Walk y a, g - 2 ≤ walk.length := by
  intro walk
  have h := haw (.cons hwy walk)
  simp only [SimpleGraph.Walk.length_cons] at h
  omega

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.exists_remote_vertex
#print axioms PSDHighGirth.Graph.cross_walk_bound

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! A concrete finite breadth-first search and the rooted degree-two ball bound. -/

namespace PSDHighGirth.Graph

open Finset

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

structure BFSState (V : Type u) where
  seen : Finset V
  frontier : Finset V

namespace BFSState

noncomputable def next (G : SimpleGraph V) (S : BFSState V) : Finset V := by
  classical
  exact S.frontier.biUnion (fun v => G.neighborFinset v \ S.seen)

noncomputable def advance (G : SimpleGraph V) (S : BFSState V) : BFSState V :=
  ⟨S.seen ∪ S.next G, S.next G⟩

theorem mem_next (G : SimpleGraph V) (S : BFSState V) (x : V) :
    x ∈ S.next G ↔ ∃ v ∈ S.frontier, G.Adj v x ∧ x ∉ S.seen := by
  classical
  simp [next]

theorem next_not_seen (G : SimpleGraph V) (S : BFSState V) {x : V}
    (hx : x ∈ S.next G) : x ∉ S.seen := by
  obtain ⟨_, _, _, hn⟩ := (mem_next G S x).mp hx
  exact hn

end BFSState

noncomputable def bfs (G : SimpleGraph V) (a : V) : ℕ → BFSState V
  | 0 => ⟨{a}, {a}⟩
  | r + 1 => (bfs G a r).advance G

theorem bfs_frontier_subset_seen (G : SimpleGraph V) (a : V) (r : ℕ) :
    (bfs G a r).frontier ⊆ (bfs G a r).seen := by
  cases r with
  | zero => exact Subset.rfl
  | succ r => exact Finset.subset_union_right

theorem bfs_seen_subset_succ (G : SimpleGraph V) (a : V) (r : ℕ) :
    (bfs G a r).seen ⊆ (bfs G a (r + 1)).seen :=
  Finset.subset_union_left

theorem bfs_seen_mono (G : SimpleGraph V) (a : V) {r s : ℕ} (hrs : r ≤ s) :
    (bfs G a r).seen ⊆ (bfs G a s).seen := by
  induction hrs with
  | refl => exact Subset.rfl
  | @step s hrs ih => exact ih.trans (bfs_seen_subset_succ G a s)

/-- Every previously processed vertex has all neighbors in the visited set. -/
theorem bfs_interior_closed (G : SimpleGraph V) (a : V) (r : ℕ) :
    ∀ v ∈ (bfs G a r).seen, v ∉ (bfs G a r).frontier →
      G.neighborFinset v ⊆ (bfs G a r).seen := by
  classical
  induction r with
  | zero =>
      intro v hv hn
      exact False.elim (hn hv)
  | succ r ih =>
      intro v hv hn x hx
      change v ∈ (bfs G a r).seen ∪ (bfs G a r).next G at hv
      change v ∉ (bfs G a r).next G at hn
      have hvold : v ∈ (bfs G a r).seen := by
        rcases Finset.mem_union.mp hv with h | h
        · exact h
        · exact False.elim (hn h)
      by_cases hvf : v ∈ (bfs G a r).frontier
      · by_cases hxs : x ∈ (bfs G a r).seen
        · exact Finset.mem_union_left _ hxs
        · apply Finset.mem_union_right
          exact (BFSState.mem_next G (bfs G a r) x).mpr
            ⟨v, hvf, (G.mem_neighborFinset v x).mp hx, hxs⟩
      · exact Finset.mem_union_left _ (ih v hvold hvf hx)

theorem neighbor_mem_seen_succ (G : SimpleGraph V) (a : V) (r : ℕ)
    {v x : V} (hv : v ∈ (bfs G a r).seen) (hx : G.Adj v x) :
    x ∈ (bfs G a (r + 1)).seen := by
  classical
  by_cases hvf : v ∈ (bfs G a r).frontier
  · by_cases hxs : x ∈ (bfs G a r).seen
    · exact Finset.mem_union_left _ hxs
    · apply Finset.mem_union_right
      exact (BFSState.mem_next G (bfs G a r) x).mpr ⟨v, hvf, hx, hxs⟩
  · exact bfs_seen_subset_succ G a r
      (bfs_interior_closed G a r v hv hvf ((G.mem_neighborFinset v x).mpr hx))

theorem walk_start_mem_seen (G : SimpleGraph V) (a : V) :
    ∀ {v : V} (p : G.Walk v a), v ∈ (bfs G a p.length).seen
  | _, .nil => by simp [bfs]
  | _, .cons h p => by
      exact neighbor_mem_seen_succ G a p.length (walk_start_mem_seen G a p) h.symm

theorem mem_seen_of_walk (G : SimpleGraph V) (a : V) {v : V} {r : ℕ}
    (p : G.Walk v a) (hp : p.length ≤ r) : v ∈ (bfs G a r).seen :=
  bfs_seen_mono G a hp (walk_start_mem_seen G a p)

theorem exists_walk_of_mem_seen (G : SimpleGraph V) (a : V) (r : ℕ) :
    ∀ v ∈ (bfs G a r).seen, ∃ p : G.Walk v a, p.length ≤ r := by
  classical
  induction r with
  | zero =>
      intro v hv
      have hv' : v = a := by simpa [bfs] using hv
      subst v
      exact ⟨.nil, by simp⟩
  | succ r ih =>
      intro v hv
      change v ∈ (bfs G a r).seen ∪ (bfs G a r).next G at hv
      rcases Finset.mem_union.mp hv with hold | hnew
      · obtain ⟨p, hp⟩ := ih v hold
        exact ⟨p, by omega⟩
      · obtain ⟨w, hw, hvw, _⟩ := (BFSState.mem_next G (bfs G a r) v).mp hnew
        obtain ⟨p, hp⟩ := ih w (bfs_frontier_subset_seen G a r hw)
        exact ⟨.cons hvw.symm p, by simpa using Nat.add_le_add_right hp 1⟩

/-- The constructed visited set is precisely the radius-r closed graph ball. -/
theorem mem_seen_iff_walk (G : SimpleGraph V) (a : V) (r : ℕ) (v : V) :
    v ∈ (bfs G a r).seen ↔ ∃ p : G.Walk v a, p.length ≤ r :=
  ⟨exists_walk_of_mem_seen G a r v, fun ⟨p, hp⟩ => mem_seen_of_walk G a p hp⟩

theorem center_mem_seen (G : SimpleGraph V) (a : V) (r : ℕ) :
    a ∈ (bfs G a r).seen :=
  mem_seen_of_walk G a (.nil : G.Walk a a) (Nat.zero_le r)

/-- A neighbor already visited saves one of the at most three incident edges. -/
theorem outside_neighbors_card_le_two (G : SimpleGraph V) (S : Finset V)
    {v w : V} (hdeg : G.degree v ≤ 3) (hw : w ∈ S) (hvw : G.Adj v w) :
    (G.neighborFinset v \ S).card ≤ 2 := by
  classical
  have hsub : G.neighborFinset v \ S ⊆ (G.neighborFinset v).erase w := by
    intro x hx
    obtain ⟨hxg, hxs⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_erase.mpr ⟨?_, hxg⟩
    intro hxw
    subst x
    exact hxs hw
  have hc := Finset.card_le_card hsub
  have he := Finset.card_erase_add_one ((G.mem_neighborFinset v w).mpr hvw)
  have hd : (G.neighborFinset v).card ≤ 3 := hdeg
  omega

theorem frontier_outside_card_le_two (G : SimpleGraph V) (a : V)
    (ha : G.degree a ≤ 2) (hdeg : ∀ v, G.degree v ≤ 3) (r : ℕ)
    {v : V} (hv : v ∈ (bfs G a r).frontier) :
    (G.neighborFinset v \ (bfs G a r).seen).card ≤ 2 := by
  classical
  cases r with
  | zero =>
      have h : v = a := by simpa [bfs] using hv
      subst v
      exact (Finset.card_le_card Finset.sdiff_subset).trans ha
  | succ r =>
      obtain ⟨w, hw, hwv, _⟩ := (BFSState.mem_next G (bfs G a r) v).mp hv
      have hwseen := bfs_frontier_subset_seen G a r hw
      exact outside_neighbors_card_le_two G _ (hdeg v)
        (bfs_seen_subset_succ G a r hwseen) hwv.symm

theorem bfs_frontier_card_le (G : SimpleGraph V) (a : V)
    (ha : G.degree a ≤ 2) (hdeg : ∀ v, G.degree v ≤ 3) (r : ℕ) :
    (bfs G a r).frontier.card ≤ 2 ^ r := by
  classical
  induction r with
  | zero => simp [bfs]
  | succ r ih =>
      change ((bfs G a r).next G).card ≤ 2 ^ (r + 1)
      calc
        ((bfs G a r).next G).card
          ≤ ∑ v ∈ (bfs G a r).frontier,
              (G.neighborFinset v \ (bfs G a r).seen).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ (bfs G a r).frontier, 2 := by
          exact Finset.sum_le_sum (fun v hv => frontier_outside_card_le_two G a ha hdeg r hv)
        _ = (bfs G a r).frontier.card * 2 := by simp
        _ ≤ (2 ^ r) * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 ^ (r + 1) := (pow_succ 2 r).symm

/-- Exact exponential ball bound, proved from the actual degrees and graph walks. -/
theorem bfs_seen_card_add_one_le (G : SimpleGraph V) (a : V)
    (ha : G.degree a ≤ 2) (hdeg : ∀ v, G.degree v ≤ 3) (r : ℕ) :
    (bfs G a r).seen.card + 1 ≤ 2 ^ (r + 1) := by
  classical
  induction r with
  | zero => simp [bfs]
  | succ r ih =>
      have hf := bfs_frontier_card_le G a ha hdeg (r + 1)
      have hu := Finset.card_union_le (bfs G a r).seen ((bfs G a r).next G)
      change ((bfs G a r).seen ∪ (bfs G a r).next G).card + 1 ≤ 2 ^ (r + 1 + 1)
      change ((bfs G a r).next G).card ≤ 2 ^ (r + 1) at hf
      calc
        ((bfs G a r).seen ∪ (bfs G a r).next G).card + 1
          ≤ 2 ^ (r + 1) + 2 ^ (r + 1) := by omega
        _ = 2 ^ (r + 1 + 1) :=
          (Nat.mul_two (2 ^ (r + 1))).symm.trans (pow_succ 2 (r + 1)).symm

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.mem_seen_iff_walk
#print axioms PSDHighGirth.Graph.bfs_seen_card_add_one_le

import PSDHighGirth.Graph.SumGirth
import PSDHighGirth.Graph.CycleDistance
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace PSDHighGirth.Graph

open SimpleGraph

universe u v
variable {V : Type u} {W : Type v}

def twoBridgeGraph (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (p q : W) : SimpleGraph (V ⊕ W) :=
  ((G.sum H) ⊔ SimpleGraph.edge (Sum.inl a) (Sum.inr p)) ⊔
    SimpleGraph.edge (Sum.inl b) (Sum.inr q)

theorem twoBridgeGraph_first_adj (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (p q : W) : (twoBridgeGraph G H a b p q).Adj (Sum.inl a) (Sum.inr p) := by
  exact Or.inl (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr
    ⟨Or.inl ⟨rfl,rfl⟩, Sum.inl_ne_inr⟩))

theorem twoBridgeGraph_second_adj (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (p q : W) : (twoBridgeGraph G H a b p q).Adj (Sum.inl b) (Sum.inr q) := by
  exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr
    ⟨Or.inl ⟨rfl,rfl⟩, Sum.inl_ne_inr⟩)

theorem girthAtLeast_twoBridgeGraph (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (p q : W) (g : ℕ) (hg : 3 ≤ g)
    (hG : GirthAtLeast G g) (hH : GirthAtLeast H g)
    (f : W → ℕ) (hf : ∀ x y, H.Adj x y → f x ≤ f y + 1)
    (hp : f p = 0) (hq : g - 1 ≤ f q) :
    GirthAtLeast (twoBridgeGraph G H a b p q) g := by
  have hs := girthAtLeast_sum G H hG hH
  have hf0 : ∀ walk : (G.sum H).Walk (Sum.inr p) (Sum.inl a), g - 1 ≤ walk.length := by
    intro walk
    exact False.elim (SimpleGraph.not_reachable_sum_inl_inr a p ⟨walk.reverse⟩)
  have h1 := girthAtLeast_add_edge hs (SimpleGraph.not_adj_sum_inl_inr a p) hf0
  let φ : V ⊕ W → ℕ := Sum.elim (fun _ => 0) f
  have hφ : ∀ x y, (G.sum H ⊔ SimpleGraph.edge (Sum.inl a) (Sum.inr p)).Adj x y →
      φ x ≤ φ y + 1 := by
    intro x y hxy
    rcases hxy with h | h
    · cases x <;> cases y <;> simp only [SimpleGraph.sum_adj] at h
      · exact Nat.zero_le _
      · exact hf _ _ h
    · rcases (SimpleGraph.edge_adj _ _ _ _).mp h with ⟨hdir, _⟩
      rcases hdir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [φ, hp]
  have hf1 : ∀ walk : (G.sum H ⊔ SimpleGraph.edge (Sum.inl a) (Sum.inr p)).Walk
      (Sum.inr q) (Sum.inl b), g - 1 ≤ walk.length := by
    intro walk
    have hh := potential_le_add_walk_length _ φ hφ walk
    simp only [φ, Sum.elim_inl, Sum.elim_inr, zero_add] at hh
    exact hq.trans hh
  exact girthAtLeast_add_edge h1 (not_adj_of_walk_bound hg hf1) hf1

section Degree
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
attribute [local instance] Classical.propDecidable

theorem sum_degree_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V) :
    (G.sum H).degree (Sum.inl a) = G.degree a := by
  simp only [← SimpleGraph.ncard_neighborSet, SimpleGraph.neighborSet_sum_inl]
  exact Set.InjOn.ncard_image Sum.inl_injective.injOn

theorem sum_degree_inr (G : SimpleGraph V) (H : SimpleGraph W) (p : W) :
    (G.sum H).degree (Sum.inr p) = H.degree p := by
  simp only [← SimpleGraph.ncard_neighborSet, SimpleGraph.neighborSet_sum_inr]
  exact Set.InjOn.ncard_image Sum.inr_injective.injOn

theorem degree_add_edge_left (G : SimpleGraph V) {a b : V} (hab : a ≠ b) (hn : ¬G.Adj a b) :
    (G ⊔ SimpleGraph.edge a b).degree a = G.degree a + 1 := by
  have hs : (G ⊔ SimpleGraph.edge a b).neighborSet a = Set.insert b (G.neighborSet a) := by
    ext v
    change (G.Adj a v ∨ (SimpleGraph.edge a b).Adj a v) ↔ v = b ∨ G.Adj a v
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · rcases (SimpleGraph.edge_adj a b a v).mp h with ⟨hdir, _⟩
        rcases hdir with ⟨_, rfl⟩ | ⟨h, _⟩
        · exact Or.inl rfl
        · exact False.elim (hab h)
    · rintro (hvb | h)
      · subst v
        exact Or.inr ((SimpleGraph.edge_adj a b a b).mpr ⟨Or.inl ⟨rfl,rfl⟩, hab⟩)
      · exact Or.inl h
  simp only [← SimpleGraph.ncard_neighborSet, hs]
  exact Set.ncard_insert_of_notMem hn

theorem degree_add_edge_right (G : SimpleGraph V) {a b : V} (hab : a ≠ b) (hn : ¬G.Adj a b) :
    (G ⊔ SimpleGraph.edge a b).degree b = G.degree b + 1 := by
  have h := degree_add_edge_left G hab.symm (fun h => hn h.symm)
  simpa only [SimpleGraph.edge_comm, ← SimpleGraph.ncard_neighborSet] using h

theorem degree_add_edge_other (G : SimpleGraph V) {a b x : V} (hxa : x ≠ a) (hxb : x ≠ b) :
    (G ⊔ SimpleGraph.edge a b).degree x = G.degree x := by
  have hs : (G ⊔ SimpleGraph.edge a b).neighborSet x = G.neighborSet x := by
    ext v
    simp [SimpleGraph.mem_neighborSet, SimpleGraph.edge_adj, hxa, hxb]
  simp only [← SimpleGraph.ncard_neighborSet, hs]

end Degree
end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.girthAtLeast_twoBridgeGraph

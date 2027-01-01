import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Operations
import Lean.Elab.Tactic.Omega

namespace PSDHighGirth.Graph

open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V} {a w x z : V}

/-- Every edge of a walk avoiding the newly added edge already belongs to the base graph. -/
theorem edges_mem_base_of_avoids
    (p : (G ⊔ SimpleGraph.edge a w).Walk x z) (hp : s(a, w) ∉ p.edges) :
    ∀ e, e ∈ p.edges → e ∈ G.edgeSet := by
  intro e he
  have he' := p.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_sup] at he'
  rcases he' with h | h
  · exact h
  · have heq : e = s(a, w) := SimpleGraph.edgeSet_edge_subset h
    exact False.elim (hp (heq ▸ he))

/-- A trail in a graph with one added edge either avoids that edge, or splits into
two old walks with exactly one traversal of the added edge. -/
theorem trail_add_edge_decomposition
    (hn : ¬G.Adj a w) (p : (G ⊔ SimpleGraph.edge a w).Walk x z) (hp : p.IsTrail) :
    s(a, w) ∉ p.edges ∨
      (∃ q : G.Walk x a, ∃ r : G.Walk w z, q.length + 1 + r.length = p.length) ∨
      (∃ q : G.Walk x w, ∃ r : G.Walk a z, q.length + 1 + r.length = p.length) := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons x v z h p ih =>
      have hpt := (Walk.isTrail_cons h p).mp hp
      rcases h with hG | he
      · rcases ih hpt.1 with hnone | ⟨q, r, hlen⟩ | ⟨q, r, hlen⟩
        · left
          have hne : s(a, w) ≠ s(x, v) := by
            intro heq
            apply hn
            change s(a, w) ∈ G.edgeSet
            rw [heq]
            exact hG
          simp only [Walk.edges_cons, List.mem_cons, not_or]
          exact ⟨hne, hnone⟩
        · right; left
          refine ⟨Walk.cons hG q, r, ?_⟩
          simp only [Walk.length_cons]
          omega
        · right; right
          refine ⟨Walk.cons hG q, r, ?_⟩
          simp only [Walk.length_cons]
          omega
      · rcases (SimpleGraph.edge_adj a w x v).mp he with ⟨hdir, _⟩
        rcases hdir with ⟨hxa, hvw⟩ | ⟨hxw, hva⟩
        · subst x; subst v
          right; left
          exact ⟨Walk.nil, p.transfer G (edges_mem_base_of_avoids p hpt.2), by simp [Nat.add_comm]⟩
        · subst x; subst v
          right; right
          have hnone : s(a, w) ∉ p.edges := by simpa only [Sym2.eq_swap] using hpt.2
          exact ⟨Walk.nil, p.transfer G (edges_mem_base_of_avoids p hnone), by simp [Nat.add_comm]⟩

/-- The graph has no cycle shorter than the given threshold. This includes forests. -/
def GirthAtLeast (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → g ≤ p.length

theorem girthAtLeast_mono {H : SimpleGraph V} {g : ℕ}
    (hHG : H ≤ G) (hG : GirthAtLeast G g) : GirthAtLeast H g := by
  intro v p hp
  simpa only [Walk.length_mapLe] using hG v (p.mapLe hHG) (hp.mapLe hHG)

/-- Adding one edge preserves the girth threshold when its endpoints are far apart. -/
theorem girthAtLeast_add_edge {g : ℕ}
    (hG : GirthAtLeast G g) (hn : ¬G.Adj a w)
    (hfar : ∀ p : G.Walk w a, g - 1 ≤ p.length) :
    GirthAtLeast (G ⊔ SimpleGraph.edge a w) g := by
  intro v p hp
  rcases trail_add_edge_decomposition hn p hp.isTrail with hnone | ⟨q, r, hlen⟩ |
      ⟨q, r, hlen⟩
  · simpa only [Walk.length_transfer] using
      hG v (p.transfer G (edges_mem_base_of_avoids p hnone)) (hp.transfer _)
  · have hf := hfar (r.append q)
    simp only [Walk.length_append] at hf
    omega
  · have hf := hfar (q.reverse.append r.reverse)
    simp only [Walk.length_append, Walk.length_reverse] at hf
    omega

/-- The endpoints of a deleted edge are far apart in the remaining graph. -/
theorem deleted_edge_walk_bound {g : ℕ} {w y : V}
    (hG : GirthAtLeast G g) (hwy : G.Adj w y)
    (p : (G.deleteEdges {s(w, y)}).Walk w y) : g - 1 ≤ p.length := by
  classical
  let q := p.bypass
  let qG : G.Walk w y := q.mapLe (G.deleteEdges_le {s(w, y)})
  have hpath : qG.IsPath := p.bypass_isPath.mapLe _
  have hnot : s(y, w) ∉ qG.edges := by
    intro hmem
    have hm : s(y, w) ∈ q.edges := by simpa only [qG, Walk.edges_mapLe_eq_edges] using hmem
    have he := q.edges_subset_edgeSet hm
    change (G.deleteEdges {s(w, y)}).Adj y w at he
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_swap,
      not_true_eq_false, and_false] at he
  have hc := (show G.Path w y from ⟨qG, hpath⟩).cons_isCycle hwy.symm hnot
  have hg := hG y _ hc
  have hlen := p.length_bypass_le_length
  simp only [Walk.length_cons, qG, Walk.length_mapLe, q] at hg
  omega

theorem not_adj_of_walk_bound {g : ℕ} (hg : 3 ≤ g)
    (hfar : ∀ p : G.Walk w a, g - 1 ≤ p.length) : ¬G.Adj a w := by
  intro h
  have hf := hfar (Walk.cons h.symm Walk.nil)
  simp only [Walk.length_cons, Walk.length_nil] at hf
  omega

theorem ne_of_walk_bound {g : ℕ} (hg : 2 ≤ g)
    (hfar : ∀ p : G.Walk w a, g - 1 ≤ p.length) : a ≠ w := by
  intro h
  subst w
  have hf := hfar Walk.nil
  simp only [Walk.length_nil] at hf
  omega

/-- The two-edge switching operation is safe for girth. The two separation
hypotheses are distances in the current graph, before the old edge is removed. -/
theorem girthAtLeast_switch_edges {g : ℕ} {a b w y : V}
    (hg : 4 ≤ g) (hG : GirthAtLeast G g) (hwy : G.Adj w y)
    (haw : ∀ p : G.Walk w a, g - 1 ≤ p.length)
    (hby : ∀ p : G.Walk y b, g - 1 ≤ p.length) :
    GirthAtLeast ((G.deleteEdges {s(w, y)} ⊔ SimpleGraph.edge a w) ⊔
      SimpleGraph.edge b y) g := by
  classical
  let G0 := G.deleteEdges {s(w, y)}
  have h0G : G0 ≤ G := G.deleteEdges_le _
  have h0 : GirthAtLeast G0 g := girthAtLeast_mono h0G hG
  have hnaw : ¬G0.Adj a w := fun h => not_adj_of_walk_bound (by omega) haw (h0G h)
  have haw0 : ∀ p : G0.Walk w a, g - 1 ≤ p.length := by
    intro p
    simpa only [Walk.length_mapLe] using haw (p.mapLe h0G)
  have h1 : GirthAtLeast (G0 ⊔ SimpleGraph.edge a w) g :=
    girthAtLeast_add_edge h0 hnaw haw0
  have hby1 : ∀ p : (G0 ⊔ SimpleGraph.edge a w).Walk y b, g - 1 ≤ p.length := by
    intro p
    have hlen := p.length_bypass_le_length
    rcases trail_add_edge_decomposition hnaw p.bypass p.bypass_isPath.isTrail with
      hnone | ⟨q, r, heq⟩ | ⟨q, r, heq⟩
    · have hb := hby ((p.bypass.transfer G0
        (edges_mem_base_of_avoids p.bypass hnone)).mapLe h0G)
      simp only [Walk.length_mapLe, Walk.length_transfer] at hb
      omega
    · have hq := haw (Walk.cons hwy (q.mapLe h0G))
      have hr := hby (Walk.cons hwy.symm (r.mapLe h0G))
      simp only [Walk.length_cons, Walk.length_mapLe] at hq hr
      omega
    · have hq := deleted_edge_walk_bound hG hwy q.reverse
      simp only [Walk.length_reverse] at hq
      omega
  exact girthAtLeast_add_edge h1 (not_adj_of_walk_bound (by omega) hby1) hby1

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.trail_add_edge_decomposition
#print axioms PSDHighGirth.Graph.girthAtLeast_add_edge
#print axioms PSDHighGirth.Graph.deleted_edge_walk_bound
#print axioms PSDHighGirth.Graph.girthAtLeast_switch_edges

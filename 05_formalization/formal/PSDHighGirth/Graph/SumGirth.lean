import PSDHighGirth.Graph.EdgeGirth
import Mathlib.Combinatorics.SimpleGraph.Sum

namespace PSDHighGirth.Graph

open SimpleGraph

universe u v
variable {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)

set_option backward.isDefEq.respectTransparency false in
theorem girthAtLeast_sum {g : ℕ} (hG : GirthAtLeast G g) (hH : GirthAtLeast H g) :
    GirthAtLeast (G.sum H) g := by
  classical
  intro x p hp
  cases x with
  | inl x =>
      have hs : ∀ z ∈ p.support, z ∈ Set.range (Sum.inl : V → V ⊕ W) := by
        intro z hz
        cases z with
        | inl z => exact ⟨z,rfl⟩
        | inr z =>
            exfalso
            exact SimpleGraph.not_reachable_sum_inl_inr x z ⟨p.takeUntil _ hz⟩
      let q := p.induce (Set.range (Sum.inl : V → V ⊕ W)) hs
      have hq : q.IsCycle := by
        apply Walk.IsCycle.of_map (f := (Embedding.induce (G := G.sum H) _).toHom)
        simpa only [q, Walk.map_induce, Embedding.induce, Embedding.comap_apply] using hp
      let e : G ≃g (G.sum H).induce (Set.range (Sum.inl : V → V ⊕ W)) :=
        Embedding.isoInduceRange Embedding.sumInl
      have hh := hG _ (q.map e.symm.toHom) (hq.map e.symm.injective)
      have hlen : q.length = p.length := by
        have hm := p.map_induce hs
        have := congrArg Walk.length hm
        simpa only [q, Walk.length_map, Embedding.induce, Embedding.comap_apply] using this
      simpa only [Walk.length_map, hlen] using hh
  | inr x =>
      have hs : ∀ z ∈ p.support, z ∈ Set.range (Sum.inr : W → V ⊕ W) := by
        intro z hz
        cases z with
        | inl z =>
            exfalso
            exact SimpleGraph.not_reachable_sum_inl_inr z x ⟨(p.takeUntil _ hz).reverse⟩
        | inr z => exact ⟨z,rfl⟩
      let q := p.induce (Set.range (Sum.inr : W → V ⊕ W)) hs
      have hq : q.IsCycle := by
        apply Walk.IsCycle.of_map (f := (Embedding.induce (G := G.sum H) _).toHom)
        simpa only [q, Walk.map_induce, Embedding.induce, Embedding.comap_apply] using hp
      let e : H ≃g (G.sum H).induce (Set.range (Sum.inr : W → V ⊕ W)) :=
        Embedding.isoInduceRange Embedding.sumInr
      have hh := hH _ (q.map e.symm.toHom) (hq.map e.symm.injective)
      have hlen : q.length = p.length := by
        have hm := p.map_induce hs
        have := congrArg Walk.length hm
        simpa only [q, Walk.length_map, Embedding.induce, Embedding.comap_apply] using this
      simpa only [Walk.length_map, hlen] using hh

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.girthAtLeast_sum

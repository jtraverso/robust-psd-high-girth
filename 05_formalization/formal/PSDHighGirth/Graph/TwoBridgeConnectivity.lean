import PSDHighGirth.Graph.TwoBridges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace PSDHighGirth.Graph

open SimpleGraph

universe u v w
variable {V : Type u} {W : Type v} {X : Type w}

theorem connected_of_two_images {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}
    (f : G →g K) (h : H →g K) (hG : G.Connected) (hH : H.Connected)
    (hcover : ∀ z, (∃ x, f x = z) ∨ ∃ y, h y = z)
    (a : V) (p : W) (hap : K.Adj (f a) (h p)) : K.Connected := by
  apply (K.connected_iff_exists_forall_reachable).mpr
  refine ⟨f a, ?_⟩
  intro z
  rcases hcover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact (hG.preconnected a x).map f
  · exact hap.reachable.trans ((hH.preconnected p y).map h)

theorem twoBridgeGraph_vertex_deleted_connected (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (p q : W) (hab : a ≠ b) (hpq : p ≠ q)
    (hG : G.Connected) (hH : H.Connected)
    (hGdel : ∀ x, (G.induce {z | z ≠ x}).Connected)
    (hHdel : ∀ x, (H.induce {z | z ≠ x}).Connected) :
    ∀ r, ((twoBridgeGraph G H a b p q).induce {z | z ≠ r}).Connected := by
  classical
  intro r
  cases r with
  | inl r =>
      let K := (twoBridgeGraph G H a b p q).induce {z | z ≠ Sum.inl r}
      let f : (G.induce {z | z ≠ r}) →g K := {
        toFun := fun z => ⟨Sum.inl z.val, fun he => z.property (Sum.inl.inj he)⟩
        map_rel' := fun hz => Or.inl (Or.inl hz) }
      let h : H →g K := {
        toFun := fun z => ⟨Sum.inr z, Sum.inr_ne_inl⟩
        map_rel' := fun hz => Or.inl (Or.inl hz) }
      have hcover : ∀ z, (∃ x, f x = z) ∨ ∃ y, h y = z := by
        rintro ⟨z, hz⟩
        cases z with
        | inl z =>
            left
            exact ⟨⟨z, fun he => hz (congrArg Sum.inl he)⟩, rfl⟩
        | inr z => exact Or.inr ⟨z, rfl⟩
      by_cases har : a = r
      · have hbr : b ≠ r := by intro he; exact hab (har.trans he.symm)
        exact connected_of_two_images f h (hGdel r) hH hcover ⟨b, hbr⟩ q
          (twoBridgeGraph_second_adj G H a b p q)
      · exact connected_of_two_images f h (hGdel r) hH hcover ⟨a, har⟩ p
          (twoBridgeGraph_first_adj G H a b p q)
  | inr r =>
      let K := (twoBridgeGraph G H a b p q).induce {z | z ≠ Sum.inr r}
      let f : G →g K := {
        toFun := fun z => ⟨Sum.inl z, Sum.inl_ne_inr⟩
        map_rel' := fun hz => Or.inl (Or.inl hz) }
      let h : (H.induce {z | z ≠ r}) →g K := {
        toFun := fun z => ⟨Sum.inr z.val, fun he => z.property (Sum.inr.inj he)⟩
        map_rel' := fun hz => Or.inl (Or.inl hz) }
      have hcover : ∀ z, (∃ x, f x = z) ∨ ∃ y, h y = z := by
        rintro ⟨z, hz⟩
        cases z with
        | inl z => exact Or.inl ⟨z, rfl⟩
        | inr z =>
            right
            exact ⟨⟨z, fun he => hz (congrArg Sum.inr he)⟩, rfl⟩
      by_cases hpr : p = r
      · have hqr : q ≠ r := by intro he; exact hpq (hpr.trans he.symm)
        exact connected_of_two_images f h hG (hHdel r) hcover b ⟨q, hqr⟩
          (twoBridgeGraph_second_adj G H a b p q)
      · exact connected_of_two_images f h hG (hHdel r) hcover a ⟨p, hpr⟩
          (twoBridgeGraph_first_adj G H a b p q)

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.twoBridgeGraph_vertex_deleted_connected

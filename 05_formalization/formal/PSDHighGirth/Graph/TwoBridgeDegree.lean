import PSDHighGirth.Graph.TwoBridges

namespace PSDHighGirth.Graph

open SimpleGraph

universe u v
variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
attribute [local instance] Classical.propDecidable

omit [DecidableEq W] in
theorem twoBridgeGraph_degree_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (p q : W) (hab : a ≠ b) (x : V) :
    (twoBridgeGraph G H a b p q).degree (Sum.inl x) =
      G.degree x + if x = a ∨ x = b then 1 else 0 := by
  classical
  by_cases hxa : x = a
  · subst x
    have hs : (twoBridgeGraph G H a b p q).neighborSet (Sum.inl a) =
        Insert.insert (Sum.inr p) (Sum.inl '' G.neighborSet a) := by
      ext z
      cases z <;> simp [twoBridgeGraph, SimpleGraph.edge_adj, hab]
    simp only [← SimpleGraph.ncard_neighborSet, hs]
    rw [Set.ncard_insert_of_notMem (by simp), Set.InjOn.ncard_image Sum.inl_injective.injOn]
    simp
  · by_cases hxb : x = b
    · subst x
      have hs : (twoBridgeGraph G H a b p q).neighborSet (Sum.inl b) =
          Insert.insert (Sum.inr q) (Sum.inl '' G.neighborSet b) := by
        ext z
        cases z <;> simp [twoBridgeGraph, SimpleGraph.edge_adj, hab.symm]
      simp only [← SimpleGraph.ncard_neighborSet, hs]
      rw [Set.ncard_insert_of_notMem (by simp), Set.InjOn.ncard_image Sum.inl_injective.injOn]
      simp
    · have hs : (twoBridgeGraph G H a b p q).neighborSet (Sum.inl x) =
          Sum.inl '' G.neighborSet x := by
        ext z
        cases z <;> simp [twoBridgeGraph, SimpleGraph.edge_adj, hxa, hxb]
      simp only [← SimpleGraph.ncard_neighborSet, hs]
      rw [Set.InjOn.ncard_image Sum.inl_injective.injOn]
      simp [hxa, hxb]

omit [DecidableEq V] in
theorem twoBridgeGraph_degree_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (p q : W) (hpq : p ≠ q) (x : W) :
    (twoBridgeGraph G H a b p q).degree (Sum.inr x) =
      H.degree x + if x = p ∨ x = q then 1 else 0 := by
  classical
  by_cases hxp : x = p
  · subst x
    have hs : (twoBridgeGraph G H a b p q).neighborSet (Sum.inr p) =
        Insert.insert (Sum.inl a) (Sum.inr '' H.neighborSet p) := by
      ext z
      cases z <;> simp [twoBridgeGraph, SimpleGraph.edge_adj, hpq]
    simp only [← SimpleGraph.ncard_neighborSet, hs]
    rw [Set.ncard_insert_of_notMem (by simp), Set.InjOn.ncard_image Sum.inr_injective.injOn]
    simp
  · by_cases hxq : x = q
    · subst x
      have hs : (twoBridgeGraph G H a b p q).neighborSet (Sum.inr q) =
          Insert.insert (Sum.inl b) (Sum.inr '' H.neighborSet q) := by
        ext z
        cases z <;> simp [twoBridgeGraph, SimpleGraph.edge_adj, hpq.symm]
      simp only [← SimpleGraph.ncard_neighborSet, hs]
      rw [Set.ncard_insert_of_notMem (by simp), Set.InjOn.ncard_image Sum.inr_injective.injOn]
      simp
    · have hs : (twoBridgeGraph G H a b p q).neighborSet (Sum.inr x) =
          Sum.inr '' H.neighborSet x := by
        ext z
        cases z <;> simp [twoBridgeGraph, SimpleGraph.edge_adj, hxp, hxq]
      simp only [← SimpleGraph.ncard_neighborSet, hs]
      rw [Set.InjOn.ncard_image Sum.inr_injective.injOn]
      simp [hxp, hxq]

theorem twoBridgeGraph_degree_two_or_three (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (p q : W) (hab : a ≠ b) (hpq : p ≠ q)
    (hG : ∀ x, G.degree x = 2 ∨ G.degree x = 3) (hH : ∀ x, H.degree x = 2)
    (ha : G.degree a = 2) (hb : G.degree b = 2) :
    ∀ x, (twoBridgeGraph G H a b p q).degree x = 2 ∨
      (twoBridgeGraph G H a b p q).degree x = 3 := by
  intro x
  cases x with
  | inl x =>
      rw [twoBridgeGraph_degree_inl G H a b p q hab x]
      by_cases hx : x = a ∨ x = b
      · rcases hx with rfl | rfl <;> simp [ha, hb]
      · simpa [hx] using hG x
  | inr x =>
      rw [twoBridgeGraph_degree_inr G H a b p q hpq x, hH x]
      split_ifs <;> simp

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.twoBridgeGraph_degree_two_or_three

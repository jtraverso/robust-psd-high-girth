import PSDHighGirth.Selectors.OddPathMatching

/-!
# Global matching transfer through an odd-path port system

This module uses an arbitrary simple base relation, injective even port positions,
the local path-cover equations, and agreement of the two indicators of every
external edge. It proves projection to a base perfect matching and constructs
the unique path completion from any base perfect matching.

It does not formalize the girth bound or semidefinite lifts.
-/

namespace OddPathMatching

structure PortSystem (V : Type) (q : Nat) where
  Adj : V → V → Prop
  symmetric : ∀ u v, Adj u v → Adj v u
  loopless : ∀ u, ¬ Adj u u
  port : V → V → Nat
  port_bound : ∀ u v, Adj u v → port u v ≤ q
  port_injective : ∀ u v w, Adj u v → Adj u w → port u v = port u w → v = w

structure ExpandedCover {V : Type} {q : Nat} (P : PortSystem V q) where
  path : V → Cover q
  supported : ∀ u j, j ≤ q → (path u).external (2*j) = 1 →
    ∃ v, P.Adj u v ∧ P.port u v = j
  agreement : ∀ u v, P.Adj u v →
    (path u).external (2 * P.port u v) = (path v).external (2 * P.port v u)

def ExpandedCover.Selected {V : Type} {q : Nat} {P : PortSystem V q}
    (C : ExpandedCover P) (u v : V) : Prop :=
  P.Adj u v ∧ (C.path u).external (2 * P.port u v) = 1

theorem selected_symmetric {V : Type} {q : Nat} {P : PortSystem V q}
    (C : ExpandedCover P) (u v : V) (h : C.Selected u v) : C.Selected v u := by
  refine ⟨P.symmetric u v h.1, ?_⟩
  rw [← C.agreement u v h.1]
  exact h.2

theorem selected_loopless {V : Type} {q : Nat} {P : PortSystem V q}
    (C : ExpandedCover P) (u : V) : ¬ C.Selected u u := by
  intro h
  exact P.loopless u h.1

/-- Projection has exactly one neighbor at every base vertex. -/
theorem projection_unique_neighbor {V : Type} {q : Nat} {P : PortSystem V q}
    (C : ExpandedCover P) (u : V) :
    ∃ v, C.Selected u v ∧ ∀ w, C.Selected u w → w = v := by
  obtain ⟨k, hk, he, _⟩ := unique_external_port (C.path u)
  obtain ⟨v, hv, hport⟩ := C.supported u k hk he
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · simpa [hport] using he
  · intro w hw
    apply P.port_injective u w v hw.1 hv
    apply selected_port_unique (C.path u) (P.port u w) (P.port u v)
      (P.port_bound u w hw.1) (P.port_bound u v hv) hw.2
    simpa [hport] using he

structure BaseMatching {V : Type} {q : Nat} (P : PortSystem V q) where
  mate : V → V
  adjacent : ∀ u, P.Adj u (mate u)
  involutive : ∀ u, mate (mate u) = u

noncomputable def projection {V : Type} {q : Nat} {P : PortSystem V q}
    (C : ExpandedCover P) : BaseMatching P := by
  classical
  let f : V → V := fun u => Classical.choose (projection_unique_neighbor C u)
  have hf : ∀ u, C.Selected u (f u) ∧ ∀ w, C.Selected u w → w = f u := by
    intro u
    exact Classical.choose_spec (projection_unique_neighbor C u)
  refine ⟨f, fun u => (hf u).1.1, ?_⟩
  intro u
  exact ((hf (f u)).2 u (selected_symmetric C u (f u) (hf u).1)).symm

theorem completion_at_port {V : Type} [DecidableEq V] {q : Nat} {P : PortSystem V q}
    (M : BaseMatching P) (u v : V) (huv : P.Adj u v) :
    (completion q (P.port u (M.mate u)) (P.port_bound u (M.mate u) (M.adjacent u))).external
        (2 * P.port u v) =
      if v = M.mate u then 1 else 0 := by
  classical
  simp only [completion, completionExternal]
  by_cases h : v = M.mate u
  · simp [h]
  · have hp : P.port u v ≠ P.port u (M.mate u) := by
      intro he
      exact h (P.port_injective u v (M.mate u) huv (M.adjacent u) he)
    have he : 2 * P.port u v ≠ 2 * P.port u (M.mate u) := by omega
    simp [h, he]

noncomputable def lift {V : Type} {q : Nat} {P : PortSystem V q}
    (M : BaseMatching P) : ExpandedCover P := by
  classical
  refine {
    path := fun u => completion q (P.port u (M.mate u)) (P.port_bound u (M.mate u) (M.adjacent u))
    supported := ?_
    agreement := ?_ }
  · intro u j hj he
    change completionExternal (P.port u (M.mate u)) (2*j) = 1 at he
    have hp : P.port u (M.mate u) = j := by
      unfold completionExternal at he
      split at he <;> omega
    exact ⟨M.mate u, M.adjacent u, hp⟩
  · intro u v huv
    rw [completion_at_port M u v huv,
      completion_at_port M v u (P.symmetric u v huv)]
    by_cases h : v = M.mate u
    · have he : u = M.mate v := by rw [h, M.involutive u]
      rw [if_pos h, if_pos he]
    · have he : u ≠ M.mate v := by
        intro hv
        have hv' := M.involutive v
        rw [← hv] at hv'
        exact h hv'.symm
      rw [if_neg h, if_neg he]

theorem lift_selected_iff {V : Type} {q : Nat} {P : PortSystem V q}
    (M : BaseMatching P) (u v : V) : (lift M).Selected u v ↔ v = M.mate u := by
  classical
  constructor
  · intro h
    have he : (completion q (P.port u (M.mate u))
        (P.port_bound u (M.mate u) (M.adjacent u))).external (2 * P.port u v) = 1 := h.2
    rw [completion_at_port M u v h.1] at he
    split at he
    · assumption
    · contradiction
  · intro h
    subst v
    refine ⟨M.adjacent u, ?_⟩
    exact completion_selects q (P.port u (M.mate u))
      (P.port_bound u (M.mate u) (M.adjacent u))

/-- The lift is an inverse to projection at the level of the base mate function. -/
theorem projection_lift {V : Type} {q : Nat} {P : PortSystem V q}
    (M : BaseMatching P) (u : V) : (projection (lift M)).mate u = M.mate u := by
  classical
  have h := (Classical.choose_spec (projection_unique_neighbor (lift M) u)).1
  exact (lift_selected_iff M u _).mp h

/-- The reverse round trip recovers every physical external and internal coordinate.
Coordinates outside the finite paths are intentionally irrelevant. -/
theorem lift_projection {V : Type} {q : Nat} {P : PortSystem V q}
    (C : ExpandedCover P) (u : V) :
    (∀ i, i ≤ 2*q → ((lift (projection C)).path u).external i = (C.path u).external i) ∧
    (∀ i, i ≤ 2*q+1 → ((lift (projection C)).path u).edge i = (C.path u).edge i) := by
  classical
  obtain ⟨k, hk, hext, hedge⟩ := classification (C.path u)
  have hchosen : (C.path u).external (2*k) = 1 := by
    rw [hext (2*k) (by omega)]
    exact completion_selects q k hk
  have hselected : C.Selected u ((projection C).mate u) :=
    (Classical.choose_spec (projection_unique_neighbor C u)).1
  have hp : P.port u ((projection C).mate u) = k :=
    selected_port_unique (C.path u) _ k
      (P.port_bound u _ hselected.1) hk hselected.2 hchosen
  constructor
  · intro i hi
    change completionExternal (P.port u ((projection C).mate u)) i = (C.path u).external i
    rw [hp]
    exact (hext i hi).symm
  · intro i hi
    change completionEdge (P.port u ((projection C).mate u)) i = (C.path u).edge i
    rw [hp]
    exact (hedge i hi).symm

end OddPathMatching

#print axioms OddPathMatching.selected_symmetric
#print axioms OddPathMatching.selected_loopless
#print axioms OddPathMatching.projection_unique_neighbor
#print axioms OddPathMatching.projection
#print axioms OddPathMatching.completion_at_port
#print axioms OddPathMatching.lift
#print axioms OddPathMatching.lift_selected_iff
#print axioms OddPathMatching.projection_lift
#print axioms OddPathMatching.lift_projection


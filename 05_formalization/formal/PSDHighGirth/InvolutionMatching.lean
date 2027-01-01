import PSDHighGirth.ShiftedMatchingModel
import Mathlib.Data.Fintype.Prod

/-! Concrete conversion from a fixed-point-free involution to a finite edge matching.
The ordered-edge proof adapts MatchingConversion.lean from OpenAI Math,
commit a2bbc6fd79ca59f967fa6599169d1e688ca75185, without its analytic imports. -/
namespace PSDHighGirth.InvolutionMatching
open OAI.PerfectMatchingPSD

structure Pairing (V : Type*) where
  partner : V → V
  involutive : Function.Involutive partner
  no_fixed : ∀ v, partner v ≠ v

namespace Pairing
variable {V W : Type*}

@[simp] lemma partner_partner (P : Pairing V) (v : V) :
    P.partner (P.partner v) = v := P.involutive v

noncomputable def transport (e : V ≃ W) (P : Pairing V) : Pairing W where
  partner w := e (P.partner (e.symm w))
  involutive w := by simp
  no_fixed w h := P.no_fixed (e.symm w) (by simpa using congrArg e.symm h)

def standard (k : ℕ) : Pairing (Fin k × Bool) where
  partner v := (v.1, !v.2)
  involutive v := by simp
  no_fixed v h := by
    have h' := congrArg Prod.snd h
    cases v.2 <;> simp_all

noncomputable def edge {n : ℕ} (P : Pairing (Fin n)) (v : Fin n) : Edge n :=
  if h : v < P.partner v then ⟨(v, P.partner v), h⟩ else
    ⟨(P.partner v, v), lt_of_le_of_ne (le_of_not_gt h) (P.no_fixed v)⟩

lemma edge_partner {n : ℕ} (P : Pairing (Fin n)) (v : Fin n) :
    P.edge (P.partner v) = P.edge v := by
  by_cases h : v < P.partner v
  · simp [edge, h, not_lt.mpr h.le]
  · have h' : P.partner v < v := lt_of_le_of_ne (le_of_not_gt h) (P.no_fixed v)
    simp [edge, h, h']

lemma edge_incident {n : ℕ} (P : Pairing (Fin n)) (v : Fin n) :
    (P.edge v).1.1 = v ∨ (P.edge v).1.2 = v := by
  unfold edge
  split_ifs <;> simp

lemma edge_mem {n : ℕ} (P : Pairing (Fin n)) (v : Fin n) :
    P.partner (P.edge v).1.1 = (P.edge v).1.2 := by
  unfold edge
  split_ifs <;> simp

lemma eq_edge {n : ℕ} (P : Pairing (Fin n)) (e : Edge n)
    (he : P.partner e.1.1 = e.1.2) (v : Fin n)
    (hv : e.1.1 = v ∨ e.1.2 = v) : e = P.edge v := by
  have h : e = P.edge e.1.1 := by simp only [edge, he, e.2, dite_true]
  rcases hv with rfl | rfl
  · exact h
  · rw [← he, edge_partner]
    exact h

noncomputable def toPerfectMatching {n : ℕ} (P : Pairing (Fin n)) : PerfectMatching n := by
  classical
  refine ⟨Finset.univ.filter (fun e : Edge n => P.partner e.1.1 = e.1.2), ?_⟩
  intro v
  apply Finset.card_eq_one.mpr
  refine ⟨P.edge v, ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hv⟩
    exact P.eq_edge e he v hv
  · rintro rfl
    exact ⟨P.edge_mem v, P.edge_incident v⟩

@[simp] lemma mem_toPerfectMatching {n : ℕ} (P : Pairing (Fin n)) (e : Edge n) :
    e ∈ P.toPerfectMatching.1 ↔ P.partner e.1.1 = e.1.2 := by
  classical
  simp [toPerfectMatching]

end Pairing

namespace Pairing

lemma edge_cross {n : ℕ} (P : Pairing (Fin n)) (U : Finset (Fin n))
    (v : Fin n) (hv : v ∈ U) (hp : P.partner v ∉ U) : Crosses U (P.edge v) := by
  unfold edge
  split_ifs <;> simp [Crosses, hv, hp]

lemma cross_edge_inside {n : ℕ} (P : Pairing (Fin n)) (U : Finset (Fin n))
    (e : Edge n) (he : e ∈ P.toPerfectMatching.1) (hc : Crosses U e) :
    ∃ v : Fin n, (v ∈ U ∧ P.partner v ∉ U) ∧ P.edge v = e := by
  have hm := (P.mem_toPerfectMatching e).mp he
  rcases hc with hc | hc
  · refine ⟨e.1.1, ⟨hc.1, ?_⟩, (P.eq_edge e hm _ (Or.inl rfl)).symm⟩
    simpa only [hm] using hc.2
  · refine ⟨e.1.2, ⟨hc.2, ?_⟩, (P.eq_edge e hm _ (Or.inr rfl)).symm⟩
    simpa only [← hm, partner_partner] using hc.1

lemma edge_inside_injective {n : ℕ} (P : Pairing (Fin n)) (U : Finset (Fin n)) :
    Function.Injective (fun v : {v : Fin n // v ∈ U ∧ P.partner v ∉ U} => P.edge v.1) := by
  intro v w h
  apply Subtype.ext
  have hv := P.edge_incident v.1
  have hw := P.edge_incident w.1
  change P.edge v.1 = P.edge w.1 at h
  rw [← h] at hw
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact hv.symm.trans hw
  · have hm := P.edge_mem v.1
    rw [hv, hw] at hm
    exact False.elim (v.2.2 (hm ▸ w.2.1))
  · have hm := P.edge_mem v.1
    rw [hw, hv] at hm
    exact False.elim (w.2.2 (hm ▸ v.2.1))
  · exact hv.symm.trans hw

theorem crossingCount_eq {n : ℕ} (P : Pairing (Fin n)) (U : Finset (Fin n)) :
    crossingCount U P.toPerfectMatching =
      Fintype.card {v : Fin n // v ∈ U ∧ P.partner v ∉ U} := by
  classical
  rw [crossingCount, ← Fintype.card_coe]
  symm
  apply Fintype.card_of_bijective (f := fun v : {v : Fin n // v ∈ U ∧ P.partner v ∉ U} =>
    (⟨P.edge v.1, by simp [P.edge_mem, P.edge_cross U v.1 v.2.1 v.2.2]⟩ :
      {e // e ∈ P.toPerfectMatching.1.filter (Crosses U)}))
  constructor
  · intro v w h
    exact P.edge_inside_injective U (congrArg Subtype.val h)
  · intro e
    obtain ⟨v, hv, he⟩ := P.cross_edge_inside U e.1
      (Finset.mem_filter.mp e.2).1 (Finset.mem_filter.mp e.2).2
    exact ⟨⟨v, hv⟩, Subtype.ext he⟩

end Pairing

theorem perfectMatching_nonempty {n : ℕ} (hn : Even n) : Nonempty (PerfectMatching n) := by
  classical
  obtain ⟨k, hk⟩ := hn
  let e : (Fin k × Bool) ≃ Fin n := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega)
  exact ⟨(Pairing.transport e (Pairing.standard k)).toPerfectMatching⟩

noncomputable def incidentEdge {n : ℕ} (M : PerfectMatching n) (v : Fin n) : Edge n :=
  Classical.choose (Finset.card_eq_one.mp (M.2 v))

lemma incidentEdge_filter {n : ℕ} (M : PerfectMatching n) (v : Fin n) :
    M.1.filter (fun e => e.1.1 = v ∨ e.1.2 = v) = {incidentEdge M v} :=
  Classical.choose_spec (Finset.card_eq_one.mp (M.2 v))

lemma incidentEdge_mem {n : ℕ} (M : PerfectMatching n) (v : Fin n) : incidentEdge M v ∈ M.1 := by
  have h : incidentEdge M v ∈ M.1.filter (fun e => e.1.1 = v ∨ e.1.2 = v) := by
    rw [incidentEdge_filter]
    exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp h).1

lemma incidentEdge_incident {n : ℕ} (M : PerfectMatching n) (v : Fin n) :
    (incidentEdge M v).1.1 = v ∨ (incidentEdge M v).1.2 = v := by
  have h : incidentEdge M v ∈ M.1.filter (fun e => e.1.1 = v ∨ e.1.2 = v) := by
    rw [incidentEdge_filter]
    exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp h).2

lemma incidentEdge_eq {n : ℕ} (M : PerfectMatching n) (v : Fin n) (e : Edge n)
    (he : e ∈ M.1) (hv : e.1.1 = v ∨ e.1.2 = v) : incidentEdge M v = e := by
  have h : e ∈ M.1.filter (fun e => e.1.1 = v ∨ e.1.2 = v) :=
    Finset.mem_filter.mpr ⟨he, hv⟩
  rw [incidentEdge_filter] at h
  exact (Finset.mem_singleton.mp h).symm

noncomputable def partner {n : ℕ} (M : PerfectMatching n) (v : Fin n) : Fin n :=
  if (incidentEdge M v).1.1 = v then (incidentEdge M v).1.2 else (incidentEdge M v).1.1

lemma partner_ne {n : ℕ} (M : PerfectMatching n) (v : Fin n) : partner M v ≠ v := by
  have hv := incidentEdge_incident M v
  have hne := ne_of_lt (incidentEdge M v).2
  dsimp [partner]
  split_ifs <;> aesop

lemma partner_involutive {n : ℕ} (M : PerfectMatching n) :
    Function.Involutive (partner M) := by
  intro v
  have hv := incidentEdge_incident M v
  have hne := ne_of_lt (incidentEdge M v).2
  have he : incidentEdge M (partner M v) = incidentEdge M v := by
    apply incidentEdge_eq M _ _ (incidentEdge_mem M v)
    unfold partner
    split_ifs <;> simp
  change (if (incidentEdge M (partner M v)).1.1 = partner M v then
    (incidentEdge M (partner M v)).1.2 else (incidentEdge M (partner M v)).1.1) = v
  rw [he]
  unfold partner
  split_ifs <;> aesop

noncomputable def toPairing {n : ℕ} (M : PerfectMatching n) : Pairing (Fin n) where
  partner := partner M
  involutive := partner_involutive M
  no_fixed := partner_ne M

lemma partner_of_mem {n : ℕ} (M : PerfectMatching n) (e : Edge n) (he : e ∈ M.1) :
    partner M e.1.1 = e.1.2 := by
  unfold partner
  rw [incidentEdge_eq M e.1.1 e he (Or.inl rfl)]
  simp

lemma toPairing_edge {n : ℕ} (M : PerfectMatching n) (v : Fin n) :
    (toPairing M).edge v = incidentEdge M v := by
  apply Eq.symm
  apply Pairing.eq_edge (toPairing M) (incidentEdge M v)
  · exact partner_of_mem M _ (incidentEdge_mem M v)
  · exact incidentEdge_incident M v

theorem toPerfectMatching_toPairing {n : ℕ} (M : PerfectMatching n) :
    (toPairing M).toPerfectMatching = M := by
  apply Subtype.ext
  ext e
  constructor
  · intro he
    have hp := (Pairing.mem_toPerfectMatching (toPairing M) e).mp he
    have h := Pairing.eq_edge (toPairing M) e hp e.1.1 (Or.inl rfl)
    rw [toPairing_edge] at h
    rw [h]
    exact incidentEdge_mem M e.1.1
  · intro he
    apply (Pairing.mem_toPerfectMatching (toPairing M) e).mpr
    exact partner_of_mem M e he

end PSDHighGirth.InvolutionMatching

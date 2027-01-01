import PSDHighGirth.Selectors.CoreMatching
import PSDHighGirth.Selectors.CoreGirth
import Mathlib.Tactic

/-! Extraction of the path-cover equations from an actual perfect pairing of
the selector graph, and the inverse to the concrete matching expansion. -/

namespace PSDHighGirth.Selectors
open OddPathMatching InvolutionMatching

def corePosition {n t : ℕ} (u : Fin n) (i : ℕ) (hi : i ≤ lastIndex n t) :
    CoreVertex n t := (u, ⟨i, Nat.lt_succ_of_le hi⟩)

def corePathEdge {n t : ℕ} (P : Pairing (CoreVertex n t)) (u : Fin n) (i : ℕ) : ℕ :=
  if hi : i ≤ lastIndex n t then
    if (P.partner (corePosition u i hi)).1 = u ∧
      (P.partner (corePosition u i hi)).2.val + 1 = i then 1 else 0
  else 0

def corePathExternal {n t : ℕ} (P : Pairing (CoreVertex n t)) (u : Fin n) (i : ℕ) : ℕ :=
  if hi : i ≤ lastIndex n t then
    if (P.partner (corePosition u i hi)).1 ≠ u then 1 else 0
  else 0

theorem corePathEdge_at {n t : ℕ} (P : Pairing (CoreVertex n t)) (u : Fin n)
    (i : ℕ) (hi : i ≤ lastIndex n t) :
    corePathEdge P u i = if (P.partner (corePosition u i hi)).1 = u ∧
      (P.partner (corePosition u i hi)).2.val + 1 = i then 1 else 0 := by
  simp only [corePathEdge, dite_eq_left hi]

theorem corePathExternal_at {n t : ℕ} (P : Pairing (CoreVertex n t)) (u : Fin n)
    (i : ℕ) (hi : i ≤ lastIndex n t) :
    corePathExternal P u i =
      if (P.partner (corePosition u i hi)).1 ≠ u then 1 else 0 := by
  simp only [corePathExternal, dite_eq_left hi]

theorem corePathEdge_succ {n t : ℕ} (P : Pairing (CoreVertex n t)) (u : Fin n)
    (i : ℕ) (hi : i ≤ lastIndex n t) :
    corePathEdge P u (i+1) = if (P.partner (corePosition u i hi)).1 = u ∧
      (P.partner (corePosition u i hi)).2.val = i+1 then 1 else 0 := by
  by_cases hs : i+1 ≤ lastIndex n t
  · rw [corePathEdge_at P u (i+1) hs]
    have he : ((P.partner (corePosition u (i+1) hs)).1 = u ∧
        (P.partner (corePosition u (i+1) hs)).2.val + 1 = i+1) ↔
        ((P.partner (corePosition u i hi)).1 = u ∧
        (P.partner (corePosition u i hi)).2.val = i+1) := by
      constructor
      · rintro ⟨hf, hv⟩
        have hp : P.partner (corePosition u (i+1) hs) = corePosition u i hi := by
          apply Prod.ext hf
          apply Fin.ext
          change (P.partner (corePosition u (i+1) hs)).2.val = i
          omega
        have hq := congrArg P.partner hp
        rw [P.partner_partner] at hq
        exact ⟨congrArg Prod.fst hq.symm, congrArg (fun x : CoreVertex n t => x.2.val) hq.symm⟩
      · rintro ⟨hf, hv⟩
        have hp : P.partner (corePosition u i hi) = corePosition u (i+1) hs :=
          Prod.ext hf (Fin.ext hv)
        have hq := congrArg P.partner hp
        rw [P.partner_partner] at hq
        refine ⟨congrArg Prod.fst hq.symm, ?_⟩
        have hv := congrArg (fun x : CoreVertex n t => x.2.val) hq.symm
        change (P.partner (corePosition u (i+1) hs)).2.val = i at hv
        omega
    simp only [he]
  · have hb := (P.partner (corePosition u i hi)).2.isLt
    have he : ¬ ((P.partner (corePosition u i hi)).1 = u ∧
        (P.partner (corePosition u i hi)).2.val = i+1) := by
      rintro ⟨_, hv⟩
      omega
    simp only [corePathEdge, dite_eq_right hs, ite_eq_right he]

def corePathCover {n t : ℕ} (P : Pairing (CoreVertex n t))
    (hP : ∀ x, (coreGraph n t).Adj x (P.partner x)) (u : Fin n) :
    Cover (t*(n-2)) where
  edge := corePathEdge P u
  external := corePathExternal P u
  left_boundary := by simp [corePathEdge]
  right_boundary := by simp [corePathEdge, lastIndex]
  cover_vertex i hi := by
    rw [corePathEdge_at P u i hi, corePathEdge_succ P u i hi,
      corePathExternal_at P u i hi]
    have hp := hP (corePosition u i hi)
    change ((u = (P.partner (corePosition u i hi)).1 ∧
      (i+1 = (P.partner (corePosition u i hi)).2.val ∨
       (P.partner (corePosition u i hi)).2.val+1 = i)) ∨
      (u ≠ (P.partner (corePosition u i hi)).1 ∧ _)) at hp
    rcases hp with ⟨hf, hv⟩ | ⟨hf, _⟩
    · rw [ite_eq_right (not_ne_iff.mpr hf.symm)]
      rcases hv with hv | hv
      · have hprev : ¬ ((P.partner (corePosition u i hi)).1 = u ∧
            (P.partner (corePosition u i hi)).2.val + 1 = i) := by
          rintro ⟨_, hh⟩; omega
        rw [ite_eq_right hprev, ite_eq_left ⟨hf.symm, hv.symm⟩]
      · have hnext : ¬ ((P.partner (corePosition u i hi)).1 = u ∧
            (P.partner (corePosition u i hi)).2.val = i+1) := by
          rintro ⟨_, hh⟩; omega
        rw [ite_eq_left ⟨hf.symm, hv⟩, ite_eq_right hnext]
    · have hf' : (P.partner (corePosition u i hi)).1 ≠ u := Ne.symm hf
      rw [ite_eq_right (fun h => hf' h.1), ite_eq_right (fun h => hf' h.1),
        ite_eq_left hf']
  no_odd_external j hj := by
    have hi : 2*j+1 ≤ lastIndex n t := by unfold lastIndex; omega
    rw [corePathExternal_at P u (2*j+1) hi]
    have hp := hP (corePosition u (2*j+1) hi)
    change ((u = (P.partner (corePosition u (2*j+1) hi)).1 ∧ _) ∨
      (u ≠ (P.partner (corePosition u (2*j+1) hi)).1 ∧
      2*j+1 = 2 * (t * otherRank u (P.partner (corePosition u (2*j+1) hi)).1) ∧ _)) at hp
    rcases hp with ⟨hf, _⟩ | ⟨_, he, _⟩
    · exact ite_eq_right (not_ne_iff.mpr hf.symm)
    · omega

theorem corePathExternal_binary {n t : ℕ} (P : Pairing (CoreVertex n t))
    (u : Fin n) (i : ℕ) : corePathExternal P u i = 0 ∨ corePathExternal P u i = 1 := by
  unfold corePathExternal
  split_ifs <;> simp

theorem corePathExternal_port_iff {n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t)
    (P : Pairing (CoreVertex n t)) (hP : ∀ x, (coreGraph n t).Adj x (P.partner x))
    (u v : Fin n) (huv : u ≠ v) :
    corePathExternal P u (2*(t*otherRank u v)) = 1 ↔
      P.partner (portVertex hn u v huv) = portVertex hn v u (Ne.symm huv) := by
  have hb := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t (otherRank_bound hn u v huv))
  rw [corePathExternal_at P u _ hb]
  change (if (P.partner (portVertex hn u v huv)).1 ≠ u then 1 else 0) = 1 ↔ _
  constructor
  · intro he
    split_ifs at he with hf
    · have hp := hP (portVertex hn u v huv)
      rcases hp with hp | hp
      · exact False.elim (hf hp.1.symm)
      · exact external_neighbor_unique ht hp ⟨huv, rfl, rfl⟩
  · intro hp
    rw [hp]
    exact ite_eq_left (Ne.symm huv)

def coreExpandedCover {n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t)
    (P : Pairing (CoreVertex n t)) (hP : ∀ x, (coreGraph n t).Adj x (P.partner x)) :
    ExpandedCover (completeGraphPorts n t hn ht) where
  path := corePathCover P hP
  supported u j hj he := by
    have hi := Nat.mul_le_mul_left 2 hj
    change corePathExternal P u (2*j) = 1 at he
    rw [corePathExternal_at P u _ hi] at he
    split_ifs at he with hf
    · have hp := hP (corePosition u (2*j) hi)
      rcases hp with hp | hp
      · exact False.elim (hf hp.1.symm)
      · refine ⟨(P.partner (corePosition u (2*j) hi)).1, hp.1, ?_⟩
        change t*otherRank u (P.partner (corePosition u (2*j) hi)).1 = j
        have he := hp.2.1
        change 2*j = 2*(t*otherRank u (P.partner (corePosition u (2*j) hi)).1) at he
        omega
  agreement u v huv := by
    change corePathExternal P u (2*(t*otherRank u v)) =
      corePathExternal P v (2*(t*otherRank v u))
    have he : corePathExternal P u (2*(t*otherRank u v)) = 1 ↔
        corePathExternal P v (2*(t*otherRank v u)) = 1 := by
      rw [corePathExternal_port_iff hn ht P hP u v huv,
        corePathExternal_port_iff hn ht P hP v u (Ne.symm huv)]
      constructor <;> intro h
      · have h' := congrArg P.partner h
        simpa only [P.partner_partner] using h'.symm
      · have h' := congrArg P.partner h
        simpa only [P.partner_partner] using h'.symm
    have hu := corePathExternal_binary P u (2*(t*otherRank u v))
    have hv := corePathExternal_binary P v (2*(t*otherRank v u))
    omega

noncomputable def projectCorePairing {n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t)
    (P : Pairing (CoreVertex n t)) (hP : ∀ x, (coreGraph n t).Adj x (P.partner x)) :
    Pairing (Fin n) where
  partner := (projection (coreExpandedCover hn ht P hP)).mate
  involutive := (projection (coreExpandedCover hn ht P hP)).involutive
  no_fixed u := Ne.symm ((projection (coreExpandedCover hn ht P hP)).adjacent u)

theorem corePairing_determined_by_external {n t : ℕ} (ht : 0 < t)
    (P Q : Pairing (CoreVertex n t))
    (hP : ∀ x, (coreGraph n t).Adj x (P.partner x))
    (hQ : ∀ x, (coreGraph n t).Adj x (Q.partner x))
    (hext : ∀ u i, i ≤ lastIndex n t → corePathExternal P u i = corePathExternal Q u i) :
    P = Q := by
  have hedge : ∀ u i, i ≤ lastIndex n t+1 → corePathEdge P u i = corePathEdge Q u i := by
    intro u
    exact internal_unique (corePathCover P hP u) (corePathCover Q hQ u) (hext u)
  have hfun : P.partner = Q.partner := by
    funext x
    have hi : x.2.val ≤ lastIndex n t := Nat.le_of_lt_succ x.2.isLt
    have hx : corePosition x.1 x.2.val hi = x := rfl
    rcases hP x with hp | hp
    · rcases hp.2 with hs | hp'
      · have he := hedge x.1 (x.2.val+1) (by omega)
        rw [corePathEdge_succ P x.1 _ hi, corePathEdge_succ Q x.1 _ hi, hx] at he
        rw [ite_eq_left ⟨hp.1.symm, hs.symm⟩] at he
        split_ifs at he with hq
        exact Prod.ext (hp.1.symm.trans hq.1.symm) (Fin.ext (hs.symm.trans hq.2.symm))
      · have he := hedge x.1 x.2.val (by omega)
        rw [corePathEdge_at P x.1 _ hi, corePathEdge_at Q x.1 _ hi, hx] at he
        rw [ite_eq_left ⟨hp.1.symm, hp'⟩] at he
        split_ifs at he with hq
        apply Prod.ext (hp.1.symm.trans hq.1.symm)
        apply Fin.ext
        omega
    · have he := hext x.1 x.2.val hi
      rw [corePathExternal_at P x.1 _ hi, corePathExternal_at Q x.1 _ hi, hx] at he
      rw [ite_eq_left (Ne.symm hp.1)] at he
      split_ifs at he with hq
      rcases hQ x with hqi | hqe
      · exact False.elim (hq hqi.1.symm)
      · exact external_neighbor_unique ht hp hqe
  cases P
  cases Q
  cases hfun
  rfl

theorem corePairing_external {n t : ℕ} (hn : 2 ≤ n) (Q : Pairing (Fin n))
    (u : Fin n) (i : ℕ) (hi : i ≤ lastIndex n t) :
    corePathExternal (corePairing (t:=t) hn Q) u i = completionExternal (selectedPort (t:=t) Q u) i := by
  rw [corePathExternal_at _ u i hi, corePairing_first]
  change (if (if i = 2*selectedPort (t:=t) Q u then Q.partner u else u) ≠ u
    then 1 else 0) = _
  by_cases he : i = 2*selectedPort (t:=t) Q u
  · simp only [he, ite_true, completionExternal]
    exact ite_eq_left (Q.no_fixed u)
  · simp only [ite_eq_right he, ne_eq, not_true_eq_false, ite_false, completionExternal,
      ite_eq_right he]

theorem corePairing_projectCorePairing {n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t)
    (P : Pairing (CoreVertex n t)) (hP : ∀ x, (coreGraph n t).Adj x (P.partner x)) :
    corePairing hn (projectCorePairing hn ht P hP) = P := by
  apply corePairing_determined_by_external ht _ _
    (corePairing_adjacent hn _) hP
  intro u i hi
  rw [corePairing_external hn _ u i hi]
  exact (lift_projection (coreExpandedCover hn ht P hP) u).1 i hi

theorem exists_basePairing_of_core {n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t)
    (P : Pairing (CoreVertex n t)) (hP : ∀ x, (coreGraph n t).Adj x (P.partner x)) :
    ∃ Q : Pairing (Fin n), P = corePairing hn Q :=
  ⟨projectCorePairing hn ht P hP, (corePairing_projectCorePairing hn ht P hP).symm⟩

#print axioms coreExpandedCover
#print axioms projectCorePairing
#print axioms corePairing_determined_by_external
#print axioms corePairing_projectCorePairing
#print axioms exists_basePairing_of_core

end PSDHighGirth.Selectors

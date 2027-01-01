import PSDHighGirth.Selectors.CoreConnectivity
import PSDHighGirth.InvolutionMatching

namespace PSDHighGirth.Selectors
open OddPathMatching InvolutionMatching

/-- Mate on the odd path when the even position `2*k` is reserved externally. -/
def localMate (k i : ℕ) : ℕ :=
  if i = 2*k then i else
  if i < 2*k then if i % 2 = 0 then i+1 else i-1
  else if i % 2 = 0 then i-1 else i+1

 theorem localMate_selected (k : ℕ) : localMate k (2*k) = 2*k := by simp [localMate]

 theorem localMate_bound {q k i : ℕ} (hk : k ≤ q) (hi : i ≤ 2*q) : localMate k i ≤ 2*q := by
  unfold localMate
  split_ifs <;> omega

 theorem localMate_involutive (k : ℕ) : Function.Involutive (localMate k) := by
  intro i
  unfold localMate
  split_ifs <;> omega

 theorem localMate_not_selected {k i : ℕ} (hi : i ≠ 2*k) : localMate k i ≠ 2*k := by
  intro he
  have hh := congrArg (localMate k) he
  rw [localMate_involutive, localMate_selected] at hh
  exact hi hh

 theorem localMate_adjacent {k i : ℕ} (hi : i ≠ 2*k) :
    i+1 = localMate k i ∨ localMate k i+1 = i := by
  unfold localMate
  split_ifs <;> omega

/-- Half-position of the port selected by the base pairing. -/
def selectedPort {n t : ℕ} (P : Pairing (Fin n)) (u : Fin n) : ℕ :=
  t * otherRank u (P.partner u)

 theorem selectedPort_bound {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) (u : Fin n) :
    selectedPort (t:=t) P u ≤ t*(n-2) := by
  exact Nat.mul_le_mul_left t (otherRank_bound hn u (P.partner u) (Ne.symm (P.no_fixed u)))

def selectedVertex {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) (u : Fin n) : CoreVertex n t :=
  (u, ⟨2 * selectedPort (t:=t) P u, Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (selectedPort_bound (t:=t) hn P u))⟩)

def corePartner {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) (x : CoreVertex n t) : CoreVertex n t :=
  if x.2.val = 2 * selectedPort (t:=t) P x.1 then selectedVertex hn P (P.partner x.1)
  else (x.1, ⟨localMate (selectedPort (t:=t) P x.1) x.2.val,
    Nat.lt_succ_of_le (localMate_bound (selectedPort_bound (t:=t) hn P x.1) (by change x.2.val ≤ lastIndex n t; have := x.2.isLt; omega))⟩)

@[simp] theorem corePartner_selected {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) (u : Fin n) :
    corePartner hn P (selectedVertex (t:=t) hn P u) = selectedVertex hn P (P.partner u) := by
  simp [corePartner, selectedVertex]

 theorem corePartner_internal {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n))
    (x : CoreVertex n t) (hx : x.2.val ≠ 2 * selectedPort (t:=t) P x.1) :
    (corePartner hn P x).1 = x.1 ∧ (corePartner hn P x).2.val = localMate (selectedPort (t:=t) P x.1) x.2.val := by
  simp [corePartner, hx]

 theorem corePartner_involutive {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) :
    Function.Involutive (corePartner (t:=t) hn P) := by
  intro x
  by_cases hx : x.2.val = 2 * selectedPort (t:=t) P x.1
  · have he : x = selectedVertex hn P x.1 := by
      apply Prod.ext
      · rfl
      · exact Fin.ext hx
    rw [he, corePartner_selected, corePartner_selected, P.partner_partner]
  · have hi := corePartner_internal hn P x hx
    have hnot : (corePartner hn P x).2.val ≠ 2 * selectedPort (t:=t) P (corePartner hn P x).1 := by
      rw [hi.1, hi.2]
      exact localMate_not_selected hx
    have hj := corePartner_internal hn P (corePartner hn P x) hnot
    apply Prod.ext
    · exact hj.1.trans hi.1
    · apply Fin.ext
      rw [hj.2, hi.1, hi.2, localMate_involutive]

 theorem corePartner_adjacent {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) (x : CoreVertex n t) :
    (coreGraph n t).Adj x (corePartner hn P x) := by
  by_cases hx : x.2.val = 2 * selectedPort (t:=t) P x.1
  · rw [corePartner, ite_eq_left hx]
    right
    refine ⟨Ne.symm (P.no_fixed x.1), hx, ?_⟩
    change 2 * (t * otherRank (P.partner x.1) (P.partner (P.partner x.1))) =
      2 * (t * otherRank (P.partner x.1) x.1)
    rw [P.partner_partner]
  · have hi := corePartner_internal hn P x hx
    left
    refine ⟨hi.1.symm, ?_⟩
    rw [hi.2]
    exact localMate_adjacent hx

/-- An actual fixed-point-free involution on all core vertices. -/
def corePairing {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) : Pairing (CoreVertex n t) where
  partner := corePartner hn P
  involutive := corePartner_involutive hn P
  no_fixed x := (corePartner_adjacent hn P x).ne.symm

 theorem corePairing_adjacent {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) (x : CoreVertex n t) :
    (coreGraph n t).Adj x ((corePairing hn P).partner x) := corePartner_adjacent hn P x

 theorem corePairing_first {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) (x : CoreVertex n t) :
    ((corePairing hn P).partner x).1 =
      if x.2.val = 2 * selectedPort (t:=t) P x.1 then P.partner x.1 else x.1 := by
  by_cases hx : x.2.val = 2 * selectedPort (t:=t) P x.1 <;> simp [corePairing, corePartner, hx, selectedVertex]

#print axioms localMate_involutive
#print axioms corePairing
#print axioms corePairing_adjacent
#print axioms corePairing_first

end PSDHighGirth.Selectors

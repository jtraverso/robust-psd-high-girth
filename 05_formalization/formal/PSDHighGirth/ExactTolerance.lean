import PSDHighGirth.HostEmbedding
import Mathlib.Data.Fintype.Fin

/-! The exact largest retained odd row and a concrete matching attaining its
test coefficient.  The threshold applies to these particular affine tests. -/
namespace PSDHighGirth.ExactTolerance
open OAI.PerfectMatchingPSD InvolutionMatching Graph Parameters
  ShiftedMatching MatchingPolytope HostEmbedding
attribute [local instance] Classical.propDecidable
noncomputable section

def maxOddRow (n : ℕ) : ℕ := n / 2 - if 4 ∣ n then 1 else 0

def rowCoefficient (n g : ℕ) : ℝ :=
  (selectorLength n g : ℝ) * (maxOddRow n : ℝ) - 1

theorem maxOddRow_properties {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    Odd (maxOddRow n) ∧ 2 * maxOddRow n ≤ n ∧ 0 < maxOddRow n := by
  rw [Nat.even_iff] at heven
  by_cases h4 : 4 ∣ n
  · have hmod := Nat.dvd_iff_mod_eq_zero.mp h4
    simp only [maxOddRow,h4,ite_true]
    rw [Nat.odd_iff]
    omega
  · have hmod : n % 4 ≠ 0 := fun h => h4 (Nat.dvd_iff_mod_eq_zero.mpr h)
    simp only [maxOddRow,h4,ite_false,Nat.sub_zero]
    rw [Nat.odd_iff]
    omega

theorem maxOddRow_maximum {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {s : ℕ} (hs : Odd s) (hsmall : 2 * s ≤ n) : s ≤ maxOddRow n := by
  rw [Nat.even_iff] at heven
  rw [Nat.odd_iff] at hs
  by_cases h4 : 4 ∣ n
  · have hmod := Nat.dvd_iff_mod_eq_zero.mp h4
    simp only [maxOddRow,h4,ite_true]
    omega
  · simp only [maxOddRow,h4,ite_false,Nat.sub_zero]
    omega

theorem maxOddRow_quarter {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    n ≤ 4 * maxOddRow n := by
  rw [Nat.even_iff] at heven
  by_cases h4 : 4 ∣ n
  · have hmod := Nat.dvd_iff_mod_eq_zero.mp h4
    simp only [maxOddRow,h4,ite_true]
    omega
  · simp only [maxOddRow,h4,ite_false,Nat.sub_zero]
    omega

def initialSegment (n s : ℕ) : Finset (Fin n) := Finset.univ.filter (fun v => v.val < s)

theorem initialSegment_card {n s : ℕ} (hs : s ≤ n) : (initialSegment n s).card = s := by
  simpa only [initialSegment,Fin.card_filter_val_lt,min_eq_right hs]

def initialSegmentOddCut {n s : ℕ} (hs : s ≤ n) (hodd : Odd s) : OddCut n :=
  ⟨initialSegment n s, by rw [initialSegment_card hs]; exact hodd⟩

theorem initialSegment_crossing_one {n s : ℕ} (heven : Even n) (hs : s < n)
    (hodd : Odd s) :
    crossingCount (initialSegment n s) (cyclePairing heven).toPerfectMatching = 1 := by
  have hmod : s % 2 = 1 := Nat.odd_iff.mp hodd
  let v0 : Fin n := ⟨s-1, by omega⟩
  have hboundary (v : Fin n) :
      (v ∈ initialSegment n s ∧ (cyclePairing heven).partner v ∉ initialSegment n s) ↔ v = v0 := by
    simp only [initialSegment,Finset.mem_filter,Finset.mem_univ,true_and,cyclePairing,not_lt]
    by_cases hv : v.val % 2 = 0
    · rw [cycleMate_val_even heven v hv]
      constructor
      · intro h
        apply Fin.ext
        change v.val = s-1
        omega
      · intro h
        have heq : v.val = s-1 := congrArg Fin.val h
        omega
    · rw [cycleMate_val_odd heven v hv]
      constructor
      · intro h
        omega
      · intro h
        have heq : v.val = s-1 := congrArg Fin.val h
        omega
  rw [Pairing.crossingCount_eq]
  simp_rw [hboundary]
  simp

def maximalSmallRow {n : ℕ} (hn : 4 ≤ n) (heven : Even n) : SmallOddCut n :=
  ⟨initialSegmentOddCut (by have h := (maxOddRow_properties hn heven).2.1; omega)
      (maxOddRow_properties hn heven).1,
    by
      change 2 * (initialSegment n (maxOddRow n)).card ≤ n
      rw [initialSegment_card (show maxOddRow n ≤ n by
        have h := (maxOddRow_properties hn heven).2.1
        omega)]
      exact (maxOddRow_properties hn heven).2.1⟩

theorem maximalSmallRow_card {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (maximalSmallRow hn heven).1.1.card = maxOddRow n := by
  exact initialSegment_card (by have h := (maxOddRow_properties hn heven).2.1; omega)

theorem maximalSmallRow_crossing {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    crossingCount (maximalSmallRow hn heven).1.1
      (cyclePairing heven).toPerfectMatching = 1 := by
  apply initialSegment_crossing_one heven
  · have h := maxOddRow_properties hn heven
    omega
  · exact (maxOddRow_properties hn heven).1

theorem host_row_coefficient_le {n g : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (S : SmallOddCut n) :
    ((hostCut n g S.1).1.card : ℝ) - 1 ≤ rowCoefficient n g := by
  have h := maxOddRow_maximum hn heven S.1.2 S.2
  rw [hostCut_card]
  unfold rowCoefficient
  push_cast
  have hh : (S.1.1.card : ℝ) ≤ maxOddRow n := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ selectorLength n g by positivity)]

theorem maximal_host_row_coefficient {n g : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((hostCut n g (maximalSmallRow hn heven).1).1.card : ℝ) - 1 =
      rowCoefficient n g := by
  rw [hostCut_card,maximalSmallRow_card]
  unfold rowCoefficient
  push_cast
  ring

theorem shiftedTest_scaled_tight {N : ℕ} (ρ ε : ℝ) (U : OddCut N)
    (M : PerfectMatching N) (hcross : crossingCount U.1 M = 1) :
    shiftedTest ρ U ((1 + ε) • incidence M.1) =
      ρ - ε * ((U.1.card : ℝ) - 1) := by
  have h := cut_degree_identity U.1 M
  rw [hcross] at h
  have hr : (U.1.card : ℝ) =
      2 * ((M.1.filter (fun e => e.1.1 ∈ U.1 ∧ e.1.2 ∈ U.1)).card : ℝ) + 1 :=
    by exact_mod_cast h
  simp only [shiftedTest_apply,map_smul,smul_eq_mul,internalWeight_incidence]
  rw [hr]
  ring

theorem test_validity_iff {n g : ℕ} (hn : 4 ≤ n) (heven : Even n) (hg : 1 ≤ g)
    (a b : Selectors.CoreVertex n (selectorSpacing g))
    (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (Selectors.coreGraph n (selectorSpacing g)) a b g hg ≤ H)
    {ε ρ : ℝ} (hε : 0 ≤ ε) :
    (∀ S : SmallOddCut n, ∀ x ∈ (fun y => (1+ε) • y) '' polytope (finiteHost H),
      0 ≤ shiftedTest ρ (hostCut n g S.1) x) ↔ ε * rowCoefficient n g ≤ ρ := by
  constructor
  · intro hvalid
    let S := maximalSmallRow hn heven
    let M := (cyclePairing heven).toPerfectMatching
    let PM := hostMatching n g (by omega) hg M
    have hPM : incidence PM.1 ∈ polytope (finiteHost H) :=
      incidence_mem_polytope _ PM.1
        ⟨fun v => (PM.2 v).le,hostMatching_edges n g (by omega) hg a b H hH M⟩
    have hcross : crossingCount (hostCut n g S.1).1 PM = 1 :=
      (host_crossingCount n g (by omega) hg S.1 M).trans (maximalSmallRow_crossing hn heven)
    have ht := hvalid S ((1+ε) • incidence PM.1) ⟨incidence PM.1,hPM,rfl⟩
    rw [shiftedTest_scaled_tight ρ ε _ PM hcross,maximal_host_row_coefficient hn heven] at ht
    linarith
  · intro hbudget S x hx
    apply shiftedTest_nonneg_on_outer (finiteHost H) (hostCut n g S.1) (by linarith) _ hx
    exact (mul_le_mul_of_nonneg_left (host_row_coefficient_le hn heven S) hε).trans hbudget

theorem rank_transfer_exact {n g q : ℕ} (hn : 4 ≤ n) (heven : Even n) (hg : 1 ≤ g)
    (a b : Selectors.CoreVertex n (selectorSpacing g))
    (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (Selectors.coreGraph n (selectorSpacing g)) a b g hg ≤ H)
    {ε ρ : ℝ} (hε : 0 ≤ ε) (hbudget : ε * rowCoefficient n g ≤ ρ)
    {K : Set (Edge (hostSize n g) → ℝ)} (hlift : HasAffinePSDLift K q)
    (hinner : polytope (finiteHost H) ⊆ K)
    (houter : K ⊆ (fun y => (1+ε) • y) '' polytope (finiteHost H)) :
    shiftedPsdRank n ρ ≤ q+1 := by
  apply RobustTransfer.shifted_rank_le_lift_add_one heven (finiteHost H) hlift
    hinner houter (by linarith) (fun S => hostCut n g S.1)
    (hostMatching n g (by omega) hg)
    (hostMatching_edges n g (by omega) hg a b H hH)
  · intro S
    exact (mul_le_mul_of_nonneg_left (host_row_coefficient_le hn heven S) hε).trans hbudget
  · intro S M
    exact host_crossingCount n g (by omega) hg S.1 M

#print axioms test_validity_iff
#print axioms rank_transfer_exact
end
end PSDHighGirth.ExactTolerance

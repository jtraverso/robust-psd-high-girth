import PSDHighGirth.MainTheoremA
import PSDHighGirth.CompleteMatchingCoordinates

/-! The direct exact perfect-matching consequence of the internally proved
half-shift source. This is stated in one ordinary real coordinate per edge. -/
namespace PSDHighGirth.ExactPerfectMatching
open OAI.PerfectMatchingPSD MatchingPolytope CompleteMatchingCoordinates
  ShiftedMatching ShiftedRankSource ShiftedRankParameters
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

lemma perfect_subset_full (n : ℕ) :
    perfectMatchingPolytope n ⊆ polytope (⊤ : SimpleGraph (Fin n)) := by
  apply convexHull_min ?_ (convex_convexHull ℝ _)
  rintro x ⟨M,rfl⟩
  apply incidence_mem_polytope
  refine ⟨fun v => (M.2 v).le, ?_⟩
  intro e _
  simpa using ne_of_lt e.2

lemma shifted_factors_of_perfect_lift {n q : ℕ} (hn : Even n)
    (hK : HasAffinePSDLift (perfectMatchingPolytope n) q) :
    HasPSDFactors (shiftedSlack (n := n) (1/2 : ℝ)) (q+1) := by
  classical
  let : Fintype (PerfectMatching n) := Fintype.ofFinite _
  let : Nonempty (PerfectMatching n) := InvolutionMatching.perfectMatching_nonempty hn
  have hpoint (M : PerfectMatching n) :
      incidence M.1 ∈ perfectMatchingPolytope n :=
    subset_convexHull ℝ _ ⟨M,rfl⟩
  have htest (U : OddCut n) (x : Edge n → ℝ)
      (hx : x ∈ perfectMatchingPolytope n) :
      0 ≤ shiftedTest (1/2 : ℝ) U x := by
    have h := odd_set_inequality (⊤ : SimpleGraph (Fin n)) U
      (perfect_subset_full n hx)
    rw [shiftedTest_apply]
    linarith
  obtain ⟨A,B,hA,hB,hpair⟩ := affine_lift_finite_test_factorization hK
    (fun M : PerfectMatching n => incidence M.1) hpoint
    (fun U : OddCut n => shiftedTest (1/2 : ℝ) U) htest
  refine ⟨A,B,hA,hB,?_⟩
  intro U M
  exact (shiftedTest_at_perfect_matching (1/2 : ℝ) U M).symm.trans
    (hpair U M).symm

/-- Exponential lower bound for every unrestricted real affine PSD lift of
the ordinary complete-graph perfect-matching polytope. -/
theorem exact_perfect_matching_exponential :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → Even n → ∀ q : ℕ,
        HasAffinePSDLift (perfectMatchingPolytope n) q →
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (q : ℝ) := by
  refine ⟨sourceExponent,sourceExponent_pos,vertexThreshold sourceCellSize,?_⟩
  intro n hlarge hn q hlift
  have hf := shifted_factors_of_perfect_lift hn hlift
  have hq : 2 ^ (cellCount sourceCellSize n) ≤ q := by
    by_contra! h
    have hs : q+1 ≤ 2 ^ (cellCount sourceCellSize n) := by omega
    exact no_small_factors hn hlarge hs hf
  apply (exponential_count_bound n hlarge).trans
  exact_mod_cast hq

#print axioms exact_perfect_matching_exponential
end PSDHighGirth.ExactPerfectMatching

import PSDHighGirth.MatchingPolytope
import PSDHighGirth.InvolutionMatching

/-! Robust affine transfer for actual matching polytopes.
All combinatorial hypotheses below concern explicit sets and perfect matchings;
no PSD-rank lower bound is an input. -/
namespace PSDHighGirth.RobustTransfer
open OAI.PerfectMatchingPSD
open ShiftedMatching MatchingPolytope

theorem host_test_factorization
    {N q : ℕ} (H : SimpleGraph (Fin N)) {K : Set (Edge N → ℝ)}
    (hK : HasAffinePSDLift K q) {ε ρ : ℝ}
    (hinner : polytope H ⊆ K)
    (houter : K ⊆ (fun y => (1 + ε) • y) '' polytope H)
    (hscale : 0 ≤ 1 + ε)
    {I J : Type*} [Fintype J] [Nonempty J]
    (U : I → OddCut N) (M : J → PerfectMatching N)
    (hM : ∀ j e, e ∈ (M j).1 → H.Adj e.1.1 e.1.2)
    (hbudget : ∀ i, ε * (((U i).1.card : ℝ) - 1) ≤ ρ) :
    HasPSDFactors (fun i j => shiftedSlack ρ (U i) (M j)) (q + 1) := by
  have hpoint (j : J) : incidence (M j).1 ∈ K := by
    apply hinner
    apply incidence_mem_polytope
    exact ⟨fun v => le_of_eq ((M j).2 v), hM j⟩
  have htest (i : I) (x : Edge N → ℝ) (hx : x ∈ K) :
      0 ≤ shiftedTest ρ (U i) x :=
    shiftedTest_nonneg_on_outer H (U i) hscale (hbudget i) (houter hx)
  obtain ⟨A, B, hA, hB, hp⟩ := affine_lift_finite_test_factorization hK
    (fun j => incidence (M j).1) hpoint (fun i => shiftedTest ρ (U i)) htest
  refine ⟨A, B, hA, hB, fun i j => ?_⟩
  exact (shiftedTest_at_perfect_matching ρ (U i) (M j)).symm.trans (hp i j).symm

/-- The explicit interface for the selector embedding: equality of crossing
counts transfers the actual shifted complete-graph matrix. -/
theorem shifted_matrix_factorization
    {n N q : ℕ} (hn : Even n) (H : SimpleGraph (Fin N))
    {K : Set (Edge N → ℝ)} (hK : HasAffinePSDLift K q) {ε ρ : ℝ}
    (hinner : polytope H ⊆ K)
    (houter : K ⊆ (fun y => (1 + ε) • y) '' polytope H)
    (hscale : 0 ≤ 1 + ε)
    (U : SmallOddCut n → OddCut N) (M : PerfectMatching n → PerfectMatching N)
    (hM : ∀ m e, e ∈ (M m).1 → H.Adj e.1.1 e.1.2)
    (hbudget : ∀ S, ε * (((U S).1.card : ℝ) - 1) ≤ ρ)
    (hcross : ∀ S m, crossingCount (U S).1 (M m) = crossingCount S.1.1 m) :
    HasPSDFactors (shiftedSlack (n := n) ρ) (q + 1) := by
  classical
  letI : Fintype (PerfectMatching n) := Fintype.ofFinite _
  letI : Nonempty (PerfectMatching n) := InvolutionMatching.perfectMatching_nonempty hn
  apply (factors_iff_smallRows hn ρ (q + 1)).mpr
  have h := host_test_factorization H hK hinner houter hscale U M hM hbudget
  have heq : (fun S m => shiftedSlack ρ (U S) (M m)) =
      (fun (S : SmallOddCut n) m => shiftedSlack ρ S.1 m) := by
    funext S m
    simp only [shiftedSlack, hcross]
  exact heq ▸ h

theorem shifted_rank_le_lift_add_one
    {n N q : ℕ} (hn : Even n) (H : SimpleGraph (Fin N))
    {K : Set (Edge N → ℝ)} (hK : HasAffinePSDLift K q) {ε ρ : ℝ}
    (hinner : polytope H ⊆ K)
    (houter : K ⊆ (fun y => (1 + ε) • y) '' polytope H)
    (hscale : 0 ≤ 1 + ε)
    (U : SmallOddCut n → OddCut N) (M : PerfectMatching n → PerfectMatching N)
    (hM : ∀ m e, e ∈ (M m).1 → H.Adj e.1.1 e.1.2)
    (hbudget : ∀ S, ε * (((U S).1.card : ℝ) - 1) ≤ ρ)
    (hcross : ∀ S m, crossingCount (U S).1 (M m) = crossingCount S.1.1 m) :
    shiftedPsdRank n ρ ≤ q + 1 :=
  shiftedPsdRank_le ρ (by omega)
    (shifted_matrix_factorization hn H hK hinner houter hscale U M hM hbudget hcross)

/-- Core-size budget used in the proposed family. -/
lemma half_shift_budget {C ε s : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hsize : 2 * s ≤ C) (herror : ε * C ≤ 1) :
    ε * (s - 1) ≤ (1 / 2 : ℝ) := by
  have h := mul_le_mul_of_nonneg_left hsize hε
  nlinarith

end PSDHighGirth.RobustTransfer

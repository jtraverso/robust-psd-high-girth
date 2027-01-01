import PSDHighGirth.MainTheoremA

/-! A family at every sufficiently large even source order.  The selected graph
depends on b, and the same graph works for every accuracy exponent a ≥ b. -/
namespace PSDHighGirth
set_option backward.isDefEq.respectTransparency false
open HostEmbedding Graph Parameters ShiftedMatching MatchingPolytope
  ShiftedRankParameters ShiftedRankSource OAI.PerfectMatchingPSD
attribute [local instance] Classical.propDecidable

theorem balanced_family_on_source (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (n : ℕ) (hn : 4 ≤ n) (heven : Even n)
    (hlarge : vertexThreshold sourceCellSize ≤ n) :
    ∃ g : ℕ, ∃ H : SimpleGraph (Fin (hostSize n g)),
      4 ≤ g ∧ n ≤ hostSize n g ∧ (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
      (∀ v, (H.induce {x | x ≠ v}).Connected) ∧
      Real.log (hostSize n g : ℝ) / Real.log 2 - 1 ≤ (g : ℝ) ∧
      ∀ a : ℝ, b ≤ a →
      ∀ (K : Set (Edge (hostSize n g) → ℝ)) (q : ℕ),
        HasAffinePSDLift K q → polytope H ⊆ K →
        K ⊆ (fun y => (1 + (hostSize n g : ℝ)^(-a)) • y) '' polytope H →
        (2 : ℝ)^(robustExponentConstant * (hostSize n g : ℝ)^(b / 2) /
          Real.sqrt (Real.log (hostSize n g : ℝ))) ≤ (q : ℝ) := by
  obtain ⟨g,hg,hbal,hbal'⟩ := exists_balancing_girth hn hb hb1
  obtain ⟨H,hdegree,hgirth,hconn,htransfer⟩ :=
    exists_cubic_host_exponential_transfer n g hn heven hg hlarge
  refine ⟨g,H,hg,completedOrder_ge_source n g,hdegree,hgirth,hconn,
    (completedOrder_log_bounds hg hb hb1 hbal).2.2,?_⟩
  intro a hba K q hlift hinner houter
  have hbudget := approximation_budget hb hb1 hba hbal
  have hq := htransfer ((hostSize n g : ℝ)^(-a)) (by positivity) hbudget
    K q hlift hinner houter
  apply le_trans _ hq
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have he := mul_le_mul_of_nonneg_left
    (source_exponent_bound hn hg hb hb1 hbal hbal') sourceExponent_pos.le
  simpa only [robustExponentConstant, mul_div_assoc, mul_assoc, completedOrder, hostSize] using he

#print axioms balanced_family_on_source
end PSDHighGirth

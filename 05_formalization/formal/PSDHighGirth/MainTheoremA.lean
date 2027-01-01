import PSDHighGirth.MainBridge
import PSDHighGirth.AsymptoticParameters
import PSDHighGirth.ShiftedRankSource

/-! Main quantitative theorem with the exponential source proved internally. -/
namespace PSDHighGirth
set_option backward.isDefEq.respectTransparency false
open HostEmbedding Graph Parameters ShiftedMatching MatchingPolytope
  ShiftedRankParameters ShiftedRankSource OAI.PerfectMatchingPSD
attribute [local instance] Classical.propDecidable

noncomputable def robustExponentConstant : ℝ :=
  sourceExponent * Real.sqrt (Real.log 2 / 2)

theorem robustExponentConstant_pos : 0 < robustExponentConstant := by
  unfold robustExponentConstant
  exact mul_pos sourceExponent_pos (Real.sqrt_pos.mpr (by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
    linarith))

theorem exists_cubic_host_exponential_transfer (n g : ℕ)
    (hn : 4 ≤ n) (heven : Even n) (hg : 4 ≤ g)
    (hlarge : vertexThreshold sourceCellSize ≤ n) :
    ∃ H : SimpleGraph (Fin (hostSize n g)),
      (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
      (∀ v, (H.induce {x | x ≠ v}).Connected) ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε * (coreOrder n g : ℝ) ≤ 1 →
      ∀ (K : Set (Edge (hostSize n g) → ℝ)) (q : ℕ),
        HasAffinePSDLift K q → polytope H ⊆ K →
        K ⊆ (fun y => (1 + ε) • y) '' polytope H →
        (2 : ℝ)^(sourceExponent*(n:ℝ)) ≤ (q:ℝ) := by
  obtain ⟨H,hdeg,hgirth,hconn,htransfer⟩ := exists_cubic_host_robust_transfer n g hn heven hg
  refine ⟨H,hdeg,hgirth,hconn,?_⟩
  intro ε hε hbudget K q hlift hinner houter
  have hu := htransfer ε hε hbudget K q hlift hinner houter
  have hl := shifted_rank_gt_power heven hlarge
  have hq : 2^(cellCount sourceCellSize n) ≤ q := by omega
  exact (exponential_count_bound n hlarge).trans (by exact_mod_cast hq)

/-- For every accuracy exponent and every lower size threshold, a genuine
cubic, 2-connected, high-girth graph has the stated robust PSD-lift lower bound.
The positive constant is universal; the graph family depends on a. -/
theorem main_theorem_A (a : ℝ) (ha : 0 < a) (M : ℕ) :
    ∃ N g : ℕ, ∃ H : SimpleGraph (Fin N),
      M ≤ N ∧ 4 ≤ N ∧ 4 ≤ g ∧ (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
      (∀ v, (H.induce {x | x ≠ v}).Connected) ∧
      Real.log (N:ℝ)/Real.log 2 - 1 ≤ (g:ℝ) ∧
      ∀ (K : Set (Edge N → ℝ)) (q : ℕ),
        HasAffinePSDLift K q → polytope H ⊆ K →
        K ⊆ (fun y => (1 + (N:ℝ)^(-a)) • y) '' polytope H →
        (2:ℝ)^(robustExponentConstant*(N:ℝ)^(min a 1 / 2) /
          Real.sqrt (Real.log (N:ℝ))) ≤ (q:ℝ) := by
  obtain ⟨n,g,heven,hnM,hn,hg,_hbal,_hbal',_hlo,_hhi,hbudget,hlog,hexponent⟩ :=
    exists_family_A_parameters ha (max M (vertexThreshold sourceCellSize))
  have hlarge : vertexThreshold sourceCellSize ≤ n := (le_max_right _ _).trans hnM
  obtain ⟨H,hdegree,hgirth,hconn,htransfer⟩ :=
    exists_cubic_host_exponential_transfer n g hn heven hg hlarge
  refine ⟨hostSize n g,g,H,?_,hn.trans (completedOrder_ge_source n g),
    hg,hdegree,hgirth,hconn,hlog,?_⟩
  · exact (le_max_left _ _).trans (hnM.trans (completedOrder_ge_source n g))
  · intro K q hlift hinner houter
    have hq := htransfer (((hostSize n g:ℕ):ℝ)^(-a)) (by positivity) hbudget
      K q hlift hinner houter
    apply le_trans _ hq
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have he := mul_le_mul_of_nonneg_left hexponent sourceExponent_pos.le
    simpa only [robustExponentConstant, mul_div_assoc, mul_assoc, completedOrder, hostSize] using he

#print axioms exists_cubic_host_exponential_transfer
#print axioms main_theorem_A
end PSDHighGirth

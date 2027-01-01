import PSDHighGirth.ParameterProfile
import PSDHighGirth.ExactTolerance

/-! Restricted optimality for the actual maximal complementary-row coefficient.
The conclusion bounds the source size accessible to this specific transfer.
It does not assert an upper bound on PSD extension complexity. -/
namespace PSDHighGirth.ExactTolerance
open Parameters Graph HostEmbedding ShiftedMatching MatchingPolytope
  OAI.PerfectMatchingPSD

theorem core_le_five_exact_coefficient {n g : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hg : 4 ≤ g) :
    (coreOrder n g : ℝ) ≤ 5 * rowCoefficient n g :=
  core_le_five_row_coefficient hn hg (maxOddRow_quarter hn heven)
    (maxOddRow_properties hn heven).2.2

theorem exact_budget_core_bound {n g : ℕ} {a : ℝ}
    (hn : 4 ≤ n) (heven : Even n) (hg : 4 ≤ g)
    (hbudget : (completedOrder n g : ℝ) ^ (-a) * rowCoefficient n g ≤ 1 / 2) :
    (coreOrder n g : ℝ) ≤ (5 / 2 : ℝ) * (completedOrder n g : ℝ) ^ (min a 1) :=
  row_budget_core_bound hn hg (maxOddRow_quarter hn heven)
    (maxOddRow_properties hn heven).2.2 hbudget

theorem exact_budget_source_upper {n g : ℕ} {a : ℝ}
    (hn : 4 ≤ n) (heven : Even n) (hg : 4 ≤ g)
    (hbudget : (completedOrder n g : ℝ) ^ (-a) * rowCoefficient n g ≤ 1 / 2)
    (hlogscale : Real.log (completedOrder n g : ℝ) / Real.log 2 - 1 ≤ (g : ℝ)) :
    (n : ℝ) ≤ Real.sqrt (45 * Real.log 2) *
      (completedOrder n g : ℝ) ^ (min a 1 / 2) /
        Real.sqrt (Real.log (completedOrder n g : ℝ)) :=
  row_budget_source_upper hn hg (maxOddRow_quarter hn heven)
    (maxOddRow_properties hn heven).2.2 hbudget hlogscale

/-- The finite optimality ceiling follows from validity of the actual affine tests
on the whole outer body. No coefficient budget is assumed in this statement. -/
theorem valid_tests_parameter_bounds {n g : ℕ} {α : ℝ}
    (hn : 4 ≤ n) (heven : Even n) (hg : 4 ≤ g)
    (a b : Selectors.CoreVertex n (selectorSpacing g))
    (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (Selectors.coreGraph n (selectorSpacing g)) a b g
      (by omega) ≤ H)
    (hvalid : ∀ S : SmallOddCut n,
      ∀ x ∈ (fun y : Edge (hostSize n g) → ℝ =>
        (1 + (hostSize n g : ℝ) ^ (-α)) • y) '' polytope (finiteHost H),
        0 ≤ shiftedTest (1 / 2) (hostCut n g S.1) x)
    (hlogscale : Real.log (hostSize n g : ℝ) / Real.log 2 - 1 ≤ (g : ℝ)) :
    (coreOrder n g : ℝ) ≤ (5 / 2 : ℝ) * (hostSize n g : ℝ) ^ (min α 1) ∧
    (n : ℝ) ≤ Real.sqrt (45 * Real.log 2) *
      (hostSize n g : ℝ) ^ (min α 1 / 2) /
        Real.sqrt (Real.log (hostSize n g : ℝ)) := by
  have hbudget := (test_validity_iff hn heven (by omega) a b H hH
    (ε := (hostSize n g : ℝ) ^ (-α)) (ρ := 1 / 2) (by positivity)).mp hvalid
  exact ⟨exact_budget_core_bound hn heven hg hbudget,
    exact_budget_source_upper hn heven hg hbudget hlogscale⟩

#print axioms core_le_five_exact_coefficient
#print axioms exact_budget_source_upper
#print axioms valid_tests_parameter_bounds
end PSDHighGirth.ExactTolerance

import PSDHighGirth.MainTheoremB

/-! The common-family lower bound eventually exceeds every fixed power of its
actual number of vertices.  This records the quantifier meaning of superpolynomial. -/
namespace PSDHighGirth.MainTheoremB
open Parameters ShiftedRankParameters MatchingPolytope OAI.PerfectMatchingPSD
open scoped Topology
attribute [local instance] Classical.propDecidable

lemma quadratic_eventually_le_source (d : ℝ) (hd : 0 ≤ d) :
    ∃ K : ℕ, 4 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      d * ((k : ℝ)^2 + 1) ≤ (sourceExponent / 2) * (2 : ℝ)^k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  have hlim : Filter.Tendsto (fun k : ℕ => (2*d) * ((k : ℝ)^2 / (2 : ℝ)^k))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using ht.const_mul (2*d)
  have hc : (0 : ℝ) < sourceExponent/2 := div_pos sourceExponent_pos (by norm_num)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const hc)
  refine ⟨max 4 K,le_max_left _ _,?_⟩
  intro k hk
  have hk4 : 4 ≤ k := (le_max_left _ _).trans hk
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hh := hK k ((le_max_right _ _).trans hk)
  have hh' : (2*d) * (k : ℝ)^2 < (sourceExponent/2)*(2 : ℝ)^k := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^k)).mp
    simpa only [mul_div_assoc] using hh
  have hsq : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq hd
  nlinarith

theorem displayed_rate_superpolynomial (d : ℝ) (hd : 0 ≤ d) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (familyOrder k : ℝ)^d ≤
        (2 : ℝ)^((sourceExponent/2) *
          (2 : ℝ)^(Real.sqrt (Real.log (familyOrder k)/Real.log 2))) := by
  obtain ⟨K,hK4,hK⟩ := quadratic_eventually_le_source d hd
  refine ⟨K,?_⟩
  intro k hk
  have hk4 : 4 ≤ k+4 := by omega
  have horder : (familyOrder k : ℝ) ≤ (2 : ℝ)^((k+4)^2+1) := by
    exact_mod_cast (family_order_bounds k).2
  have hN : (0 : ℝ) ≤ familyOrder k := Nat.cast_nonneg _
  have hlog := (familyB_log_bounds hk4).2.1
  have hkR : (0 : ℝ) ≤ ((k+4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hx : 0 ≤ Real.log (familyOrder k)/Real.log 2 := by
    change 0 ≤ Real.log (familyBOrder (k+4))/Real.log 2
    nlinarith
  have hs : ((k+4 : ℕ) : ℝ) ≤ Real.sqrt (Real.log (familyOrder k)/Real.log 2) := by
    have hh := Real.sq_sqrt hx
    have hp := Real.sqrt_nonneg (Real.log (familyOrder k)/Real.log 2)
    change ((k+4 : ℕ) : ℝ)^2 ≤ Real.log (familyOrder k)/Real.log 2 at hlog
    nlinarith
  have hpow : (2 : ℝ)^(k+4) ≤
      (2 : ℝ)^(Real.sqrt (Real.log (familyOrder k)/Real.log 2)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  have hquad := hK (k+4) (by omega)
  calc
    (familyOrder k : ℝ)^d ≤ ((2 : ℝ)^((k+4)^2+1))^d :=
      Real.rpow_le_rpow hN horder hd
    _ = (2 : ℝ)^(d*((((k+4 : ℕ) : ℝ))^2+1)) := by
      rw [← Real.rpow_natCast (2 : ℝ) ((k+4)^2+1),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    _ ≤ (2 : ℝ)^((sourceExponent/2)*(2 : ℝ)^(k+4)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hquad
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hpow (by have h := sourceExponent_pos; positivity))

theorem every_polynomial_lower_bound (a d : ℝ) (ha : 0 < a) (hd : 0 ≤ d) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
    ∀ (K : Set (Edge (familyOrder k) → ℝ)) (q : ℕ),
      HasAffinePSDLift K q → polytope (commonHost k) ⊆ K →
      K ⊆ (fun y => (1+(familyOrder k : ℝ)^(-a)) • y) '' polytope (commonHost k) →
      (familyOrder k : ℝ)^d ≤ (q : ℝ) := by
  obtain ⟨Ka,hKa⟩ := every_precision ha
  obtain ⟨Kd,hKd⟩ := displayed_rate_superpolynomial d hd
  refine ⟨max Ka Kd,?_⟩
  intro k hk K q hlift hinner houter
  exact (hKd k ((le_max_right _ _).trans hk)).trans
    (hKa k ((le_max_left _ _).trans hk) K q hlift hinner houter)

#print axioms every_polynomial_lower_bound
end PSDHighGirth.MainTheoremB

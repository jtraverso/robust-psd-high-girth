import PSDHighGirth.FastCommonFamily
import PSDHighGirth.SuperpolynomialFamily

/-! Explicit growth and superpolynomial quantifiers for the faster common family. -/
namespace PSDHighGirth.FastCommonFamily
open Parameters ShiftedRankParameters MatchingPolytope OAI.PerfectMatchingPSD
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

lemma family_order_ge_index (k : ℕ) : k ≤ familyOrder k := by
  have hp := (k+8).lt_two_pow_self
  have hc := completedOrder_ge_source (2^(k+8)) (familyGirth k)
  change k ≤ completedOrder (2^(k+8)) (familyGirth k)
  omega

/-- Every sufficiently late host has order at least any prescribed value. -/
theorem eventual_order_ge (M : ℕ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → M ≤ familyOrder k :=
  ⟨M,fun k hk => hk.trans (family_order_ge_index k)⟩

theorem family_order_tends_to_infinity :
    Filter.Tendsto familyOrder Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  exact Filter.eventually_atTop.2 (eventual_order_ge M)

lemma polynomial_le_source_eventually (d : ℝ) (hd : 0 ≤ d) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      (familyOrder k : ℝ)^d ≤
        (2 : ℝ)^(sourceExponent*(familySource k : ℝ)) := by
  obtain ⟨K₀,hK₀4,hK₀⟩ := MainTheoremB.quadratic_eventually_le_source d hd
  refine ⟨K₀,?_⟩
  intro k hk
  have hg : familyGirth k ≤ (k+8)^2 := FastCommonParameters.girth_le_square (k+8)
  have horderNat : familyOrder k ≤ 2^((k+8)^2+1) :=
    (family_order_bounds k).2.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hg 1))
  have horder : (familyOrder k : ℝ) ≤ (2 : ℝ)^((k+8)^2+1) := by
    exact_mod_cast horderNat
  have hquad := hK₀ (k+8) (by omega)
  have hcomparison : d*((((k+8 : ℕ) : ℝ))^2+1) ≤
      sourceExponent*(familySource k : ℝ) := by
    change d*((((k+8 : ℕ) : ℝ))^2+1) ≤ sourceExponent*((2^(k+8) : ℕ) : ℝ)
    push_cast
    have hs : 0 ≤ sourceExponent*(2 : ℝ)^(k+8) :=
      mul_nonneg sourceExponent_pos.le (by positivity)
    push_cast at hquad
    nlinarith
  calc
    (familyOrder k : ℝ)^d ≤ ((2 : ℝ)^((k+8)^2+1))^d :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) horder hd
    _ = (2 : ℝ)^(d*((((k+8 : ℕ) : ℝ))^2+1)) := by
      rw [← Real.rpow_natCast (2 : ℝ) ((k+8)^2+1),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcomparison

/-- At each fixed inverse-polynomial precision, every fixed power of the
host order is eventually a lower bound for every admissible affine PSD lift. -/
theorem every_polynomial (a d : ℝ) (ha : 0 < a) (hd : 0 ≤ d) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
    ∀ (K : Set (Edge (familyOrder k) → ℝ)) (q : ℕ),
      HasAffinePSDLift K q → polytope (commonHost k) ⊆ K →
      K ⊆ (fun y => (1+(familyOrder k : ℝ)^(-a)) • y) '' polytope (commonHost k) →
      (familyOrder k : ℝ)^d ≤ (q : ℝ) := by
  obtain ⟨Ka,hKa⟩ := every_precision_source ha
  obtain ⟨Kd,hKd⟩ := polynomial_le_source_eventually d hd
  refine ⟨max Ka Kd,?_⟩
  intro k hk K q hlift hinner houter
  exact (hKd k ((le_max_right _ _).trans hk)).trans
    (hKa k ((le_max_left _ _).trans hk) K q hlift hinner houter)

#print axioms family_order_tends_to_infinity
#print axioms every_polynomial
end PSDHighGirth.FastCommonFamily

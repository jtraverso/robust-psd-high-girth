import PSDHighGirth.UniversalParameters

/-! Explicit limits for the universal family n=2^k, g=k². These close the
vanishing-error and logarithmic o(1) assertions with actual Tendsto statements. -/
noncomputable section
namespace PSDHighGirth.Parameters
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

lemma familyB_core_reservoir_geometric {k : ℕ} (hk : 4≤k) :
    (coreOrder (2^k) (k^2) : ℝ)/(2 : ℝ)^(k^2)≤(1/2 : ℝ)^k := by
  have hnat : coreOrder (2^k) (k^2)*2^k≤2^(k^2) := by
    calc
      _ ≤ 2^(3*k)*2^k := Nat.mul_le_mul_right _ (familyB_core_bound hk)
      _ = 2^(3*k+k) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hr : (coreOrder (2^k) (k^2) : ℝ)*(2 : ℝ)^k≤(2 : ℝ)^(k^2) := by
    exact_mod_cast hnat
  have hd : (0 : ℝ)<(2 : ℝ)^(k^2) := by positivity
  have hp : (0 : ℝ)<(2 : ℝ)^k := by positivity
  have hdiv : (coreOrder (2^k) (k^2) : ℝ)/(2 : ℝ)^(k^2)≤1/(2 : ℝ)^k :=
    (div_le_div_iff₀ hd hp).mpr (by simpa only [one_mul] using hr)
  simpa only [one_div,inv_pow] using hdiv

theorem familyB_core_reservoir_tendsto_zero :
    Tendsto (fun k : ℕ => (coreOrder (2^k) (k^2) : ℝ)/(2 : ℝ)^(k^2)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun k => by positivity))
    (eventually_atTop.mpr ⟨4,fun k hk => familyB_core_reservoir_geometric hk⟩)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ)≤1/2) (by norm_num)

lemma familyB_log_remainder_identity (k : ℕ) :
    Real.log (familyBOrder k)/Real.log 2-(k : ℝ)^2=
      Real.log (1+(coreOrder (2^k) (k^2) : ℝ)/(2 : ℝ)^(k^2))/Real.log 2 := by
  have hp : (0 : ℝ)<(2 : ℝ)^(k^2) := by positivity
  have hfactor : (familyBOrder k : ℝ)=(2 : ℝ)^(k^2)*
      (1+(coreOrder (2^k) (k^2) : ℝ)/(2 : ℝ)^(k^2)) := by
    simp only [familyBOrder,completedOrder,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring
  have hpos : (0 : ℝ)<1+(coreOrder (2^k) (k^2) : ℝ)/(2 : ℝ)^(k^2) := by positivity
  have hlog : Real.log 2≠0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [hfactor,Real.log_mul hp.ne' hpos.ne',Real.log_pow]
  push_cast
  field_simp
  ring

theorem familyB_log_remainder_tendsto_zero :
    Tendsto (fun k : ℕ => Real.log (familyBOrder k)/Real.log 2-(k : ℝ)^2) atTop (𝓝 0) := by
  have hbase : Tendsto (fun k : ℕ => 1+(coreOrder (2^k) (k^2) : ℝ)/(2 : ℝ)^(k^2))
      atTop (𝓝 1) := by simpa using familyB_core_reservoir_tendsto_zero.const_add 1
  have hlog : Tendsto (fun k : ℕ => Real.log (1+(coreOrder (2^k) (k^2) : ℝ)/
      (2 : ℝ)^(k^2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ)≠0)).tendsto.comp hbase
  simpa only [zero_div,← familyB_log_remainder_identity] using hlog.div_const (Real.log 2)

lemma familyB_precision_geometric {a : ℝ} (ha : 0<a) {k : ℕ} (hk : 4≤k)
    (hak : 4≤a*(k : ℝ)) :
    (familyBOrder k : ℝ)^(-a)*(coreOrder (2^k) (k^2) : ℝ)≤(1/2 : ℝ)^k := by
  have hN : (0 : ℝ)<familyBOrder k := by exact_mod_cast completedOrder_pos (2^k) (k^2)
  have hp : (0 : ℝ)<(familyBOrder k : ℝ)^a := by positivity
  have htwo : (0 : ℝ)<(2 : ℝ)^k := by positivity
  have hpoly : 4*(k : ℝ)≤a*(k : ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right hak (Nat.cast_nonneg k : (0 : ℝ)≤k)
    nlinarith
  have hC : (coreOrder (2^k) (k^2) : ℝ)*(2 : ℝ)^k≤(familyBOrder k : ℝ)^a := by
    calc
      _ ≤ (2 : ℝ)^(3*k)*(2 : ℝ)^k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast familyB_core_bound hk) htwo.le
      _ = (2 : ℝ)^((4 : ℝ)*(k : ℝ)) := by
        rw [← pow_add,show 3*k+k=4*k by omega,← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ (2 : ℝ)^(a*(k : ℝ)^2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpoly
      _ = ((2 : ℝ)^(k^2))^a := by
        rw [← Real.rpow_natCast (2 : ℝ) (k^2),← Real.rpow_mul (by norm_num : (0 : ℝ)≤2)]
        congr 1
        push_cast
        ring
      _ ≤ (familyBOrder k : ℝ)^a := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (familyB_order_bounds hk).1) ha.le
  rw [Real.rpow_neg hN.le,mul_comm,← div_eq_mul_inv]
  have hdiv : (coreOrder (2^k) (k^2) : ℝ)/(familyBOrder k : ℝ)^a≤1/(2 : ℝ)^k :=
    (div_le_div_iff₀ hp htwo).mpr (by simpa only [one_mul] using hC)
  simpa only [one_div,inv_pow] using hdiv

theorem familyB_precision_tendsto_zero {a : ℝ} (ha : 0<a) :
    Tendsto (fun k : ℕ => (familyBOrder k : ℝ)^(-a)*(coreOrder (2^k) (k^2) : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := exists_nat_ge (4/a)
  have hbound : ∀ᶠ k : ℕ in atTop,
      (familyBOrder k : ℝ)^(-a)*(coreOrder (2^k) (k^2) : ℝ)≤(1/2 : ℝ)^k := by
    refine eventually_atTop.mpr ⟨max 4 K,?_⟩
    intro k hk
    have hKk : K≤k := (le_max_right _ _).trans hk
    have hh : 4/a≤(k : ℝ) := hK.trans (by exact_mod_cast hKk)
    apply familyB_precision_geometric ha ((le_max_left _ _).trans hk)
    have hh' := (div_le_iff₀ ha).mp hh
    nlinarith
  exact squeeze_zero' (Eventually.of_forall (fun k => by positivity)) hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ)≤1/2) (by norm_num))

#print axioms familyB_core_reservoir_tendsto_zero
#print axioms familyB_log_remainder_tendsto_zero
#print axioms familyB_precision_tendsto_zero

end PSDHighGirth.Parameters

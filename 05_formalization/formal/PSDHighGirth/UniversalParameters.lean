import PSDHighGirth.AsymptoticParameters

noncomputable section
namespace PSDHighGirth.Parameters
open scoped Topology

lemma square_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ (2:ℕ) k]; nlinarith

lemma familyB_source_large {k : ℕ} (hk : 4 ≤ k) : 4 ≤ 2^k := by
  calc
    4 = 2^2 := by norm_num
    _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma familyB_core_bound {k : ℕ} (hk : 4 ≤ k) : coreOrder (2^k) (k^2) ≤ 2^(3*k) := by
  have h1 := core_upper (familyB_source_large hk) (show 4 ≤ k^2 by nlinarith)
  have h2 := Nat.mul_le_mul_left ((2^k)^2) (square_le_two_pow hk)
  have he : (2^k)^2*2^k = 2^(3*k) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [he] at h2
  omega

lemma familyB_core_le_reservoir {k : ℕ} (hk : 4 ≤ k) :
    coreOrder (2^k) (k^2) ≤ 2^(k^2) := by
  apply (familyB_core_bound hk).trans
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def familyBOrder (k : ℕ) : ℕ := completedOrder (2^k) (k^2)

lemma familyB_order_bounds {k : ℕ} (hk : 4 ≤ k) :
    2^(k^2) ≤ familyBOrder k ∧ familyBOrder k ≤ 2^(k^2+1) := by
  constructor
  · unfold familyBOrder completedOrder; omega
  · exact completed_order_le (familyB_core_le_reservoir hk)

lemma familyB_even {k : ℕ} (hk : 1 ≤ k) : Even (2^k) := by
  refine ⟨2^(k-1), ?_⟩
  calc
    2^k = 2^(k-1+1) := by congr 1; omega
    _ = 2^(k-1)+2^(k-1) := by rw [pow_succ]; omega

lemma familyB_precision_bound {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 4 ≤ k)
    (hak : 3 ≤ a*(k:ℝ)) :
    (familyBOrder k:ℝ)^(-a)*(coreOrder (2^k) (k^2):ℝ) ≤ 1 := by
  have hN : (0:ℝ) < familyBOrder k := by exact_mod_cast completedOrder_pos (2^k) (k^2)
  have hpow : (0:ℝ) < (familyBOrder k:ℝ)^a := by positivity
  have hpoly : 3*(k:ℝ) ≤ a*(k:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right hak (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    nlinarith
  have hc : (coreOrder (2^k) (k^2):ℝ) ≤ (familyBOrder k:ℝ)^a := by
    calc
      _ ≤ (2:ℝ)^((3:ℝ)*(k:ℝ)) := by
        rw [show (3:ℝ)*(k:ℝ)=((3*k:ℕ):ℝ) by push_cast; rfl,
          Real.rpow_natCast]
        exact_mod_cast familyB_core_bound hk
      _ ≤ (2:ℝ)^(a*(k:ℝ)^2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpoly
      _ = ((2:ℝ)^(k^2))^a := by
        rw [← Real.rpow_natCast (2:ℝ) (k^2), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
      _ ≤ (familyBOrder k:ℝ)^a := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (familyB_order_bounds hk).1) ha.le
  rw [Real.rpow_neg hN.le, mul_comm, ← div_eq_mul_inv]
  exact (div_le_one hpow).mpr hc

/-- The same family k ↦ (n,g)=(2^k,k²) supports every fixed polynomial precision. -/
theorem familyB_every_precision {a : ℝ} (ha : 0 < a) :
    ∃ K : ℕ, 4 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      (familyBOrder k:ℝ)^(-a)*(coreOrder (2^k) (k^2):ℝ) ≤ 1 := by
  obtain ⟨K,hK⟩ := exists_nat_ge (3/a)
  refine ⟨max 4 K, le_max_left _ _, ?_⟩
  intro k hk
  have hk4 : 4 ≤ k := (le_max_left _ _).trans hk
  have hkK : K ≤ k := (le_max_right _ _).trans hk
  have hh : 3/a ≤ (k:ℝ) := hK.trans (by exact_mod_cast hkK)
  apply familyB_precision_bound ha hk4
  have hh' := (div_le_iff₀ ha).mp hh
  nlinarith

lemma familyB_log_bounds {k : ℕ} (hk : 4 ≤ k) :
    0 < Real.log (familyBOrder k) ∧
      (k:ℝ)^2 ≤ Real.log (familyBOrder k)/Real.log 2 ∧
      Real.log (familyBOrder k)/Real.log 2-1 ≤ (k:ℝ)^2 := by
  have hbal : (coreOrder (2^k) (k^2):ℝ) ≤ (2:ℝ)^((1:ℝ)*((k^2:ℕ):ℝ)) := by
    rw [one_mul, Real.rpow_natCast]
    exact_mod_cast familyB_core_le_reservoir hk
  simpa only [familyBOrder, Nat.cast_pow] using completedOrder_log_bounds
    (show 4 ≤ k^2 by nlinarith) (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) ≤ 1) hbal

lemma familyB_source_exponent {k : ℕ} (hk : 4 ≤ k) :
    (2:ℝ)^(Real.sqrt (Real.log (familyBOrder k)/Real.log 2-1)) ≤ ((2^k:ℕ):ℝ) := by
  have hs : Real.sqrt (Real.log (familyBOrder k)/Real.log 2-1) ≤ (k:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg k, (familyB_log_bounds hk).2.2⟩
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs
  simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using hh

#print axioms familyB_every_precision
#print axioms familyB_source_exponent
end PSDHighGirth.Parameters

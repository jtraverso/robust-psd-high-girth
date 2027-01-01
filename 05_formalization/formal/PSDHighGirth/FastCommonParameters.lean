import PSDHighGirth.MainTheoremB
import Mathlib.Data.Nat.Log

/-! A faster precision-independent choice: n=2^k, g=k*ceil(log₂ k).
This file proves the integer parameters and the approximation budget. -/
namespace PSDHighGirth.FastCommonParameters
open Parameters
set_option backward.isDefEq.respectTransparency false

def girth (k : ℕ) : ℕ := k * Nat.clog 2 k
def order (k : ℕ) : ℕ := completedOrder (2 ^ k) (girth k)

lemma clog_le_self (k : ℕ) : Nat.clog 2 k ≤ k :=
  Nat.clog_le_of_le_pow (Nat.le_of_lt k.lt_two_pow_self)

lemma girth_le_square (k : ℕ) : girth k ≤ k^2 := by
  have h := Nat.mul_le_mul_left k (clog_le_self k)
  simpa only [girth, pow_two] using h

lemma girth_ge_index {k : ℕ} (hk : 4 ≤ k) : k ≤ girth k := by
  have h := Nat.clog_pos (by norm_num : 1 < (2 : ℕ)) (show 1 < k by omega)
  have hh := Nat.mul_le_mul_left k (show 1 ≤ Nat.clog 2 k by omega)
  simpa only [girth, mul_one] using hh

lemma girth_large {k : ℕ} (hk : 4 ≤ k) : 4 ≤ girth k :=
  hk.trans (girth_ge_index hk)

lemma core_bound {k : ℕ} (hk : 4 ≤ k) :
    coreOrder (2^k) (girth k) ≤ 2^(3*k) := by
  have hc := core_upper (familyB_source_large hk) (girth_large hk)
  have hg := (girth_le_square k).trans (square_le_two_pow hk)
  have hp := Nat.mul_le_mul_left ((2^k)^2) hg
  have he : (2^k)^2 * 2^k = 2^(3*k) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [he] at hp
  omega

lemma girth_ge_three_mul {k : ℕ} (hk : 8 ≤ k) : 3*k ≤ girth k := by
  have hpow : 2^3 ≤ k := by norm_num; omega
  have hlog : 3 ≤ Nat.clog 2 k := by
    have h := Nat.clog_mono_right 2 hpow
    rw [Nat.clog_pow 2 3 (by norm_num)] at h
    exact h
  have h := Nat.mul_le_mul_left k hlog
  simpa only [girth, mul_comm] using h

lemma core_le_reservoir {k : ℕ} (hk : 8 ≤ k) :
    coreOrder (2^k) (girth k) ≤ 2^(girth k) :=
  (core_bound (by omega)).trans
    (Nat.pow_le_pow_right (by norm_num) (girth_ge_three_mul hk))

lemma order_bounds {k : ℕ} (hk : 8 ≤ k) :
    2^(girth k) ≤ order k ∧ order k ≤ 2^(girth k+1) := by
  constructor
  · unfold order completedOrder
    omega
  · exact completed_order_le (core_le_reservoir hk)

lemma precision_bound {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 8 ≤ k)
    (hak : 3 ≤ a*(Nat.clog 2 k : ℝ)) :
    (order k : ℝ)^(-a) * (coreOrder (2^k) (girth k) : ℝ) ≤ 1 := by
  have hN : (0 : ℝ) < order k := by
    exact_mod_cast completedOrder_pos (2^k) (girth k)
  have hp : (0 : ℝ) < (order k : ℝ)^a := Real.rpow_pos_of_pos hN a
  have hpoly : 3*(k : ℝ) ≤ a*(girth k : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hak (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    simp only [girth, Nat.cast_mul]
    nlinarith
  have hc : (coreOrder (2^k) (girth k) : ℝ) ≤ (order k : ℝ)^a := by
    calc
      _ ≤ (2 : ℝ)^((3 : ℝ)*(k : ℝ)) := by
        rw [show (3 : ℝ)*(k : ℝ)=((3*k : ℕ) : ℝ) by push_cast; rfl,
          Real.rpow_natCast]
        exact_mod_cast core_bound (show 4 ≤ k by omega)
      _ ≤ (2 : ℝ)^(a*(girth k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hpoly
      _ = ((2 : ℝ)^(girth k))^a := by
        rw [← Real.rpow_natCast (2 : ℝ) (girth k),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      _ ≤ (order k : ℝ)^a := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (order_bounds hk).1) ha.le
  rw [Real.rpow_neg hN.le, mul_comm, ← div_eq_mul_inv]
  exact (div_le_one hp).mpr hc

theorem every_precision {a : ℝ} (ha : 0 < a) :
    ∃ K₀ : ℕ, 8 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      (order k : ℝ)^(-a) * (coreOrder (2^k) (girth k) : ℝ) ≤ 1 := by
  obtain ⟨B,hB⟩ := exists_nat_ge (3/a)
  refine ⟨max 8 (2^B),le_max_left _ _,?_⟩
  intro k hk
  have hpow : 2^B ≤ k := (le_max_right _ _).trans hk
  have hBclog : B ≤ Nat.clog 2 k := by
    have h := Nat.clog_mono_right 2 hpow
    simpa using h
  have hdiv : 3/a ≤ (Nat.clog 2 k : ℝ) :=
    hB.trans (by exact_mod_cast hBclog)
  apply precision_bound ha ((le_max_left _ _).trans hk)
  have h := (div_le_iff₀ ha).mp hdiv
  nlinarith

lemma log_bounds {k : ℕ} (hk : 8 ≤ k) :
    0 < Real.log (order k) ∧
      (girth k : ℝ) ≤ Real.log (order k)/Real.log 2 ∧
      Real.log (order k)/Real.log 2-1 ≤ (girth k : ℝ) := by
  have hbal : (coreOrder (2^k) (girth k) : ℝ) ≤
      (2 : ℝ)^((1 : ℝ)*(girth k : ℝ)) := by
    rw [one_mul, Real.rpow_natCast]
    exact_mod_cast core_le_reservoir hk
  simpa only [order] using completedOrder_log_bounds (girth_large (by omega))
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1) hbal

#print axioms every_precision
#print axioms log_bounds
end PSDHighGirth.FastCommonParameters

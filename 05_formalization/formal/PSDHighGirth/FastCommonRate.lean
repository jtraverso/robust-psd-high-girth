import PSDHighGirth.MainTheoremB
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Quantitative inversion for g = k * ceil(log₂ k).
Only the dyadic host-order bounds are needed here. -/
namespace PSDHighGirth.FastCommonRate
open ShiftedRankParameters
set_option backward.isDefEq.respectTransparency false

lemma log_fraction_bound {k N : ℕ} (hk : 8 ≤ k)
    (hlo : 2 ^ (k * Nat.clog 2 k) ≤ N)
    (hhi : N ≤ 2 ^ (k * Nat.clog 2 k + 1)) :
    Real.logb 2 (N : ℝ) / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) ≤
      (3 / 4 : ℝ) * k := by
  have hkR : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le (pow_pos (by norm_num) _) hlo)
  have hcpos : 1 ≤ Nat.clog 2 k := by
    have h := Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < k)
    omega
  have hcg : k ≤ k * Nat.clog 2 k := by nlinarith
  have hclog : (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
    have hnonneg := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by linarith : (1 : ℝ) ≤ k)
    have h := (Nat.ceil_lt_add_one hnonneg).le
    have he : ⌈Real.logb 2 (k : ℝ)⌉₊ = Nat.clog 2 k := by
      simpa using Real.natCeil_logb_natCast 2 k
    rw [he] at h
    exact h
  have hlog3 : (3 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hkpos).mpr
    norm_num
    exact hk
  have hlow : (k * Nat.clog 2 k : ℕ) ≤ Real.logb 2 (N : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k * Nat.clog 2 k))
      (by exact_mod_cast hlo : (2 : ℝ) ^ (k * Nat.clog 2 k) ≤ (N : ℝ))
    simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one] using h
  have hupp : Real.logb 2 (N : ℝ) ≤ (k * Nat.clog 2 k + 1 : ℕ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hNpos
      (by exact_mod_cast hhi : (N : ℝ) ≤ (2 : ℝ) ^ (k * Nat.clog 2 k + 1))
    simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one] using h
  have hcgR : (k : ℝ) ≤ (k * Nat.clog 2 k : ℕ) := by exact_mod_cast hcg
  have hkL : (k : ℝ) ≤ Real.logb 2 (N : ℝ) := hcgR.trans hlow
  have hlogmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hkpos hkL
  have hden : (0 : ℝ) < 2 * Real.logb 2 (Real.logb 2 (N : ℝ)) := by linarith
  apply (div_le_iff₀ hden).mpr
  have hprod := mul_le_mul_of_nonneg_left hclog hkpos.le
  have hprod3 := mul_le_mul_of_nonneg_left hlog3 hkpos.le
  have hprodmono := mul_le_mul_of_nonneg_left hlogmono hkpos.le
  push_cast at hlow hupp
  nlinarith

lemma rate_le_three_quarter {k N : ℕ} (hk : 8 ≤ k)
    (hlo : 2 ^ (k * Nat.clog 2 k) ≤ N)
    (hhi : N ≤ 2 ^ (k * Nat.clog 2 k + 1)) :
    (N : ℝ) ^ (1 / (2 * Real.logb 2 (Real.logb 2 (N : ℝ)))) ≤
      (2 : ℝ) ^ ((3 / 4 : ℝ) * k) := by
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le (pow_pos (by norm_num) _) hlo)
  calc
    _ = ((2 : ℝ) ^ Real.logb 2 (N : ℝ)) ^
        (1 / (2 * Real.logb 2 (Real.logb 2 (N : ℝ)))) := by
      rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hNpos]
    _ = (2 : ℝ) ^ (Real.logb 2 (N : ℝ) /
        (2 * Real.logb 2 (Real.logb 2 (N : ℝ)))) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (log_fraction_bound hk hlo hhi)

/-- A fixed positive source constant is absorbed without changing the
denominator 2 log₂log₂N. -/
theorem eventual_rate_bound {c : ℝ} (hc : 0 < c) :
    ∃ K : ℕ, 8 ≤ K ∧ ∀ k N : ℕ, K ≤ k →
      2 ^ (k * Nat.clog 2 k) ≤ N → N ≤ 2 ^ (k * Nat.clog 2 k + 1) →
      (N : ℝ) ^ (1 / (2 * Real.logb 2 (Real.logb 2 (N : ℝ)))) ≤
        c * ((2 ^ k : ℕ) : ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (4 * Real.logb 2 (1 / c))
  refine ⟨max 8 m, le_max_left _ _, ?_⟩
  intro k N hk hlo hhi
  have hk8 : 8 ≤ k := (le_max_left _ _).trans hk
  have hmK : m ≤ k := (le_max_right _ _).trans hk
  have hlog : Real.logb 2 (1 / c) ≤ (k : ℝ) / 4 := by
    have hmk : (m : ℝ) ≤ k := by exact_mod_cast hmK
    linarith
  have hrecip : 1 / c ≤ (2 : ℝ) ^ ((k : ℝ) / 4) := by
    calc
      _ = (2 : ℝ) ^ Real.logb 2 (1 / c) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hc)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  have hone : (1 : ℝ) ≤ c * (2 : ℝ) ^ ((k : ℝ) / 4) := by
    have h := (div_le_iff₀ hc).mp hrecip
    simpa only [mul_comm] using h
  have hprod := mul_le_mul_of_nonneg_right hone
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 / 4 : ℝ) * k))
  have hsum : (k : ℝ) / 4 + (3 / 4 : ℝ) * k = k := by ring
  have habsorb : (2 : ℝ) ^ ((3 / 4 : ℝ) * k) ≤ c * ((2 ^ k : ℕ) : ℝ) := by
    calc
      _ ≤ (c * (2 : ℝ) ^ ((k : ℝ) / 4)) *
          (2 : ℝ) ^ ((3 / 4 : ℝ) * k) := by simpa only [one_mul] using hprod
      _ = c * (2 : ℝ) ^ ((k : ℝ) / 4 + (3 / 4 : ℝ) * k) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring
      _ = _ := by rw [hsum, Real.rpow_natCast]; push_cast; rfl
  exact (rate_le_three_quarter hk8 hlo hhi).trans habsorb

theorem source_rate_bound :
    ∃ K : ℕ, 8 ≤ K ∧ ∀ k N : ℕ, K ≤ k →
      2 ^ (k * Nat.clog 2 k) ≤ N → N ≤ 2 ^ (k * Nat.clog 2 k + 1) →
      (N : ℝ) ^ (1 / (2 * Real.logb 2 (Real.logb 2 (N : ℝ)))) ≤
        sourceExponent * ((2 ^ k : ℕ) : ℝ) :=
  eventual_rate_bound sourceExponent_pos

#print axioms source_rate_bound
end PSDHighGirth.FastCommonRate

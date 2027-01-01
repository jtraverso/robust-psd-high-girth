import PSDHighGirth.AsymptoticParameters

/-! Finite optimality bounds for the size and affine-test mechanism of this paper.
These bounds concern the source order n available to this mechanism; they are
not upper bounds on the PSD complexity of the resulting graphs. -/
namespace PSDHighGirth.Parameters

theorem selectorSpacing_le_iff (g t : ℕ) :
    selectorSpacing g ≤ t ↔ g ≤ 6 * t + 3 := by
  unfold selectorSpacing
  omega

theorem minimum_selector_order {n g t : ℕ} (ht : g ≤ 6 * t + 3) :
    coreOrder n g ≤ n * (2 * t * (n - 2) + 1) := by
  have h := (selectorSpacing_le_iff g t).mpr ht
  unfold coreOrder selectorLength
  gcongr

theorem selectorLength_ge_five {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    5 ≤ selectorLength n g := by
  have ht := spacing_pos hg
  have hsub : 2 ≤ n - 2 := by omega
  have hm := Nat.mul_le_mul ht hsub
  unfold selectorLength
  nlinarith

theorem core_le_five_row_coefficient {n g s : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g)
    (hquarter : n ≤ 4 * s) (hs : 0 < s) :
    (coreOrder n g : ℝ) ≤ 5 * ((selectorLength n g : ℝ) * s - 1) := by
  have hL : (5 : ℝ) ≤ selectorLength n g := by exact_mod_cast selectorLength_ge_five hn hg
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hq : (n : ℝ) ≤ 4 * s := by exact_mod_cast hquarter
  have h1 := mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ selectorLength n g by positivity)
  have h2 := mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ selectorLength n g by positivity)
  simp only [coreOrder, Nat.cast_mul]
  nlinarith

theorem row_budget_core_bound {n g s : ℕ} {a : ℝ} (hn : 4 ≤ n) (hg : 4 ≤ g)
    (hquarter : n ≤ 4 * s) (hs : 0 < s)
    (hbudget : (completedOrder n g : ℝ) ^ (-a) *
      ((selectorLength n g : ℝ) * s - 1) ≤ 1 / 2) :
    (coreOrder n g : ℝ) ≤ (5 / 2 : ℝ) * (completedOrder n g : ℝ) ^ (min a 1) := by
  have hN : (0 : ℝ) < completedOrder n g := by exact_mod_cast completedOrder_pos n g
  have hp : (0 : ℝ) < (completedOrder n g : ℝ) ^ a := Real.rpow_pos_of_pos hN _
  have hd : (selectorLength n g : ℝ) * s - 1 ≤
      (1 / 2 : ℝ) * (completedOrder n g : ℝ) ^ a := by
    rw [Real.rpow_neg hN.le, mul_comm, ← div_eq_mul_inv] at hbudget
    exact (div_le_iff₀ hp).mp hbudget
  have hc := core_le_five_row_coefficient hn hg hquarter hs
  by_cases ha1 : a ≤ 1
  · rw [min_eq_left ha1]
    linarith
  · rw [min_eq_right (le_of_not_ge ha1), Real.rpow_one]
    have hcore : (coreOrder n g : ℝ) ≤ completedOrder n g := by
      exact_mod_cast (Nat.le_add_right (coreOrder n g) (2 ^ g))
    linarith

/-- A finite ceiling on the source order permitted by the present transfer tests
at a logarithmic girth scale. The constant is explicit and independent of a. -/
theorem row_budget_source_upper {n g s : ℕ} {a : ℝ}
    (hn : 4 ≤ n) (hg : 4 ≤ g) (hquarter : n ≤ 4 * s) (hs : 0 < s)
    (hbudget : (completedOrder n g : ℝ) ^ (-a) *
      ((selectorLength n g : ℝ) * s - 1) ≤ 1 / 2)
    (hlogscale : Real.log (completedOrder n g : ℝ) / Real.log 2 - 1 ≤ (g : ℝ)) :
    (n : ℝ) ≤ Real.sqrt (45 * Real.log 2) *
      (completedOrder n g : ℝ) ^ (min a 1 / 2) /
        Real.sqrt (Real.log (completedOrder n g : ℝ)) := by
  have hN : (4 : ℝ) ≤ completedOrder n g := by
    exact_mod_cast hn.trans (completedOrder_ge_source n g)
  have hlog : 0 < Real.log (completedOrder n g : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgr : (4 : ℝ) ≤ g := by exact_mod_cast hg
  have hlog' : Real.log (completedOrder n g : ℝ) ≤ 2 * (g : ℝ) * Real.log 2 := by
    have h := (div_le_iff₀ hlog2).mp (show
      Real.log (completedOrder n g : ℝ) / Real.log 2 ≤ (g : ℝ) + 1 by linarith)
    have hg2 : ((g : ℝ) + 1) * Real.log 2 ≤ (2 * (g : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hlog2.le
    exact h.trans hg2
  have hbase : (n : ℝ) ^ 2 * g ≤ 9 * (coreOrder n g : ℝ) := by
    exact_mod_cast core_lower hn hg
  have hc := row_budget_core_bound hn hg hquarter hs hbudget
  have h1 := mul_le_mul_of_nonneg_left hlog' (sq_nonneg (n : ℝ))
  have h2 := mul_le_mul_of_nonneg_right hbase (show (0 : ℝ) ≤ 2 * Real.log 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ 18 * Real.log 2 by positivity)
  have hcross : (n : ℝ) ^ 2 * Real.log (completedOrder n g : ℝ) ≤
      (45 * Real.log 2) * (completedOrder n g : ℝ) ^ (min a 1) := by
    nlinarith only [h1, h2, h3]
  have hpow : ((completedOrder n g : ℝ) ^ (min a 1 / 2)) ^ 2 =
      (completedOrder n g : ℝ) ^ (min a 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity :
      (0 : ℝ) ≤ completedOrder n g)]
    congr 1
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 45 * Real.log 2),
    Real.sq_sqrt hlog.le, hpow]
  exact (le_div_iff₀ hlog).mpr hcross

#print axioms minimum_selector_order
#print axioms row_budget_source_upper
end PSDHighGirth.Parameters

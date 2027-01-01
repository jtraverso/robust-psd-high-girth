import PSDHighGirth.CriticalScale

/-! Explicit two-sided order scale of the balanced family, equivalent to
N = Theta_b(n^(2/b) (log n)^(1/b)). -/

noncomputable section
namespace PSDHighGirth.Parameters

theorem exists_critical_order_bounds {b : ℝ} (hb : 0<b) (hb1 : b≤1) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n g : ℕ, 4≤n → 4≤g →
      (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)) →
      (2:ℝ)^(b*(g:ℝ)) < 2*(coreOrder n g:ℝ) →
      c*((n:ℝ)^(2/b)*(Real.log n)^(1/b)) ≤ completedOrder n g ∧
      (completedOrder n g:ℝ) ≤ C*((n:ℝ)^(2/b)*(Real.log n)^(1/b)) := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0<criticalGirthMultiplier b := criticalGirthMultiplier_pos hb
  let A : ℝ := 1/(9*Real.log 2)
  let B : ℝ := criticalGirthMultiplier b/Real.log 2
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := div_pos hK h2
  refine ⟨A^(1/b),2*B^(1/b),by positivity,by positivity,?_⟩
  intro n g hn hg hbal hbal'
  have hnpos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hgpos : (0:ℝ)<g := by exact_mod_cast (by omega : 0<g)
  have hlog : 0<Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  obtain ⟨hy,hglo,hghi⟩ := balanced_girth_comparison hn hg hb hb1 hbal hbal'
  have hylog : binaryLog n*Real.log 2=Real.log n := div_mul_cancel₀ _ h2.ne'
  have hcorelo : (n:ℝ)^2*(g:ℝ) ≤ 9*(coreOrder n g:ℝ) := by exact_mod_cast core_lower hn hg
  have hcorehi : 2*(coreOrder n g:ℝ) ≤ (n:ℝ)^2*(g:ℝ) := by exact_mod_cast core_upper hn hg
  have hXlo : (n:ℝ)^2*binaryLog n ≤ 9*(2:ℝ)^(b*(g:ℝ)) :=
    (mul_le_mul_of_nonneg_left hglo (sq_nonneg (n:ℝ))).trans
      (hcorelo.trans (mul_le_mul_of_nonneg_left hbal (by norm_num)))
  have hXlo' : (n:ℝ)^2*Real.log n ≤ (9*Real.log 2)*(2:ℝ)^(b*(g:ℝ)) := by
    calc
      (n:ℝ)^2*Real.log n = ((n:ℝ)^2*binaryLog n)*Real.log 2 := by rw [mul_assoc,hylog]
      _ ≤ (9*(2:ℝ)^(b*(g:ℝ)))*Real.log 2 := mul_le_mul_of_nonneg_right hXlo h2.le
      _ = (9*Real.log 2)*(2:ℝ)^(b*(g:ℝ)) := by ring
  have hAineq : A*((n:ℝ)^2*Real.log n) ≤ (2:ℝ)^(b*(g:ℝ)) := by
    change (1/(9*Real.log 2))*_ ≤ _
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ (by positivity : (0:ℝ)<9*Real.log 2)).mpr (by nlinarith)
  have hBineq : (2:ℝ)^(b*(g:ℝ)) ≤ B*((n:ℝ)^2*Real.log n) := by
    calc
      (2:ℝ)^(b*(g:ℝ)) ≤ (n:ℝ)^2*(g:ℝ) := hbal'.le.trans hcorehi
      _ ≤ (n:ℝ)^2*(criticalGirthMultiplier b*binaryLog n) :=
        mul_le_mul_of_nonneg_left hghi (sq_nonneg (n:ℝ))
      _ = B*((n:ℝ)^2*Real.log n) := by dsimp [B,binaryLog]; ring
  have hroot : ((2:ℝ)^(b*(g:ℝ)))^(1/b) = (2:ℝ)^g := by
    rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    have he : (b*(g:ℝ))*(1/b)=(g:ℝ) := by field_simp
    rw [he,Real.rpow_natCast]
  have hfactor : ((n:ℝ)^2*Real.log n)^(1/b) = (n:ℝ)^(2/b)*(Real.log n)^(1/b) := by
    rw [Real.mul_rpow (by positivity : (0:ℝ)≤(n:ℝ)^2) hlog.le]
    congr 1
    rw [← Real.rpow_natCast (n:ℝ) 2,← Real.rpow_mul hnpos.le]
    congr 1
    push_cast
    ring
  have hinv : 0≤(1/b:ℝ) := (one_div_pos.mpr hb).le
  have hl := Real.rpow_le_rpow (by positivity : (0:ℝ)≤A*((n:ℝ)^2*Real.log n)) hAineq hinv
  rw [hroot,Real.mul_rpow hA.le (by positivity),hfactor] at hl
  have hu := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(2:ℝ)^(b*(g:ℝ))) hBineq hinv
  rw [hroot,Real.mul_rpow hB.le (by positivity),hfactor] at hu
  obtain ⟨hNlo,hNhi,_⟩ := balancing_order_bounds hb hb1 hbal
  have hNloR : (2:ℝ)^g ≤ completedOrder n g := by exact_mod_cast hNlo
  have hNhiR : (completedOrder n g:ℝ) ≤ 2*(2:ℝ)^g := by
    have hnat : completedOrder n g ≤ 2*2^g := by simpa only [pow_succ,Nat.mul_comm] using hNhi
    exact_mod_cast hnat
  constructor
  · exact hl.trans hNloR
  · calc
      (completedOrder n g:ℝ) ≤ 2*(2:ℝ)^g := hNhiR
      _ ≤ 2*(B^(1/b)*((n:ℝ)^(2/b)*(Real.log n)^(1/b))) :=
        mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = (2*B^(1/b))*((n:ℝ)^(2/b)*(Real.log n)^(1/b)) := by ring

#print axioms exists_critical_order_bounds

end PSDHighGirth.Parameters

import PSDHighGirth.AsymptoticParameters

/-! Quantified version of the critical-girth expansion, including the log-log
term. The bounded remainder is uniform over all balanced choices of n and g. -/

noncomputable section
namespace PSDHighGirth.Parameters

def binaryLog (x : ℝ) : ℝ := Real.log x / Real.log 2

def criticalGirthMultiplier (b : ℝ) : ℝ :=
  (2*Real.log 2 + |Real.log (b*Real.log 2/2)|) / (b*Real.log 2/2)

lemma criticalGirthMultiplier_pos {b : ℝ} (hb : 0 < b) :
    0 < criticalGirthMultiplier b := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold criticalGirthMultiplier
  positivity

lemma balanced_log_window {n g : ℕ} {b : ℝ} (hn : 4 ≤ n) (hg : 4 ≤ g)
    (hbal : (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)))
    (hbal' : (2:ℝ)^(b*(g:ℝ)) < 2*(coreOrder n g:ℝ)) :
    -Real.log 9 ≤ b*(g:ℝ)*Real.log 2 - 2*Real.log n - Real.log g ∧
      b*(g:ℝ)*Real.log 2 - 2*Real.log n - Real.log g ≤ 0 := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hgpos : (0:ℝ) < g := by exact_mod_cast (by omega : 0<g)
  have hl : (n:ℝ)^2*(g:ℝ) ≤ 9*(coreOrder n g:ℝ) := by exact_mod_cast core_lower hn hg
  have hu : 2*(coreOrder n g:ℝ) ≤ (n:ℝ)^2*(g:ℝ) := by exact_mod_cast core_upper hn hg
  have hxpos : (0:ℝ) < (2:ℝ)^(b*(g:ℝ)) := by positivity
  have hprod : Real.log ((n:ℝ)^2*(g:ℝ)) = 2*Real.log n+Real.log g := by
    rw [Real.log_mul (by positivity) hgpos.ne',Real.log_pow]
    norm_num
  have hx : Real.log ((2:ℝ)^(b*(g:ℝ))) = b*(g:ℝ)*Real.log 2 :=
    Real.log_rpow (by norm_num) _
  have hleft := Real.log_le_log (by positivity : (0:ℝ)<(n:ℝ)^2*(g:ℝ))
    (hl.trans (mul_le_mul_of_nonneg_left hbal (by norm_num)))
  rw [hprod,Real.log_mul (by norm_num : (9:ℝ)≠0) hxpos.ne',hx] at hleft
  have hright := Real.log_le_log hxpos (hbal'.le.trans hu)
  rw [hprod,hx] at hright
  constructor <;> linarith

lemma balanced_girth_comparison {n g : ℕ} {b : ℝ} (hn : 4 ≤ n) (hg : 4 ≤ g)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hbal : (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)))
    (hbal' : (2:ℝ)^(b*(g:ℝ)) < 2*(coreOrder n g:ℝ)) :
    1 ≤ binaryLog n ∧ binaryLog n ≤ (g:ℝ) ∧
      (g:ℝ) ≤ criticalGirthMultiplier b * binaryLog n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hgpos : (0:ℝ) < g := by exact_mod_cast (by omega : 0<g)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2≤n)
  have hy : 1 ≤ binaryLog n := by
    apply (le_div_iff₀ h2).mpr
    simpa only [one_mul] using Real.log_le_log (by norm_num : (0:ℝ)<2) hn2
  have hcore : n ≤ coreOrder n g := by
    unfold coreOrder
    calc
      n = n*1 := by simp
      _ ≤ n*selectorLength n g := Nat.mul_le_mul_left n (by unfold selectorLength; omega)
  have hcoreR : (n:ℝ) ≤ coreOrder n g := by exact_mod_cast hcore
  have hpow : (n:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)) := hcoreR.trans hbal
  have hlog := Real.log_le_log hnpos hpow
  rw [Real.log_rpow (by norm_num)] at hlog
  have hybg : binaryLog n ≤ b*(g:ℝ) := (div_le_iff₀ h2).mpr hlog
  have hbg : b*(g:ℝ) ≤ (g:ℝ) := by nlinarith
  refine ⟨hy,hybg.trans hbg,?_⟩
  let c : ℝ := b*Real.log 2/2
  have hc : 0<c := by dsimp [c]; positivity
  have hloglinear := Real.log_le_sub_one_of_pos (mul_pos hc hgpos)
  rw [Real.log_mul hc.ne' hgpos.ne'] at hloglinear
  have hlogg : Real.log g ≤ c*(g:ℝ)+|Real.log c| := by
    have hneg := neg_le_abs (Real.log c)
    linarith
  have hw := (balanced_log_window hn hg hbal hbal').2
  have hcg : c*(g:ℝ) ≤ 2*Real.log n+|Real.log c| := by
    have hcdef : 2*c = b*Real.log 2 := by dsimp [c]; ring
    nlinarith
  have hylog : binaryLog n*Real.log 2=Real.log n := by
    exact div_mul_cancel₀ _ h2.ne'
  have ha := mul_le_mul_of_nonneg_left hy (abs_nonneg (Real.log c))
  have hmul : c*(g:ℝ) ≤ (2*Real.log 2+|Real.log c|)*binaryLog n := by
    nlinarith
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    c*(g:ℝ) ≤ (2*Real.log 2+|Real.log c|)*binaryLog n := hmul
    _ = c*(criticalGirthMultiplier b*binaryLog n) := by
      change _ = c*(((2*Real.log 2+|Real.log c|)/c)*binaryLog n)
      field_simp

lemma balanced_log_ratio {n g : ℕ} {b : ℝ} (hn : 4 ≤ n) (hg : 4 ≤ g)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hbal : (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)))
    (hbal' : (2:ℝ)^(b*(g:ℝ)) < 2*(coreOrder n g:ℝ)) :
    0 ≤ Real.log g-Real.log (binaryLog n) ∧
      Real.log g-Real.log (binaryLog n) ≤ Real.log (criticalGirthMultiplier b) := by
  obtain ⟨hy,hlo,hhi⟩ := balanced_girth_comparison hn hg hb hb1 hbal hbal'
  have hypos : 0<binaryLog n := by linarith
  have hgpos : (0:ℝ)<g := by exact_mod_cast (by omega : 0<g)
  have hK := criticalGirthMultiplier_pos hb
  have hl := Real.log_le_log hypos hlo
  have hu := Real.log_le_log hgpos hhi
  rw [Real.log_mul hK.ne' hypos.ne'] at hu
  constructor <;> linarith

/-- The manuscript's O_b(1) remainder, quantified by one constant valid for every
balanced pair of parameters. Natural logarithms are converted to log base two. -/
theorem exists_critical_scale_bound {b : ℝ} (hb : 0<b) (hb1 : b≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ n g : ℕ, 4≤n → 4≤g →
      (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)) →
      (2:ℝ)^(b*(g:ℝ)) < 2*(coreOrder n g:ℝ) →
      |(g:ℝ) - (2/b)*binaryLog n - (1/b)*binaryLog (binaryLog n)| ≤ C := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have h9 : 0<Real.log 9 := Real.log_pos (by norm_num)
  let C : ℝ := (Real.log 9+|Real.log (criticalGirthMultiplier b)|+1)/(b*Real.log 2)
  have hden : 0<b*Real.log 2 := mul_pos hb h2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n g hn hg hbal hbal'
  obtain ⟨hlo,hhi⟩ := balanced_log_window hn hg hbal hbal'
  obtain ⟨hrlo,hrhi⟩ := balanced_log_ratio hn hg hb hb1 hbal hbal'
  let F : ℝ := b*(g:ℝ)*Real.log 2 - 2*Real.log n - Real.log (binaryLog n)
  have hF : |F| ≤ Real.log 9+|Real.log (criticalGirthMultiplier b)|+1 := by
    apply abs_le.mpr
    constructor
    · dsimp [F]
      have hK := abs_nonneg (Real.log (criticalGirthMultiplier b))
      linarith
    · dsimp [F]
      have hK := le_abs_self (Real.log (criticalGirthMultiplier b))
      linarith
  have he : (g:ℝ) - (2/b)*binaryLog n - (1/b)*binaryLog (binaryLog n) = F/(b*Real.log 2) := by
    dsimp only [F,binaryLog]
    field_simp
  rw [he,abs_div,abs_of_pos hden]
  exact (div_le_div_iff_of_pos_right hden).mpr hF

#print axioms exists_critical_scale_bound

end PSDHighGirth.Parameters

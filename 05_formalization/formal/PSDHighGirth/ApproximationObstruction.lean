import PSDHighGirth.UniformSquareApproximation
import PSDHighGirth.ParitySystem

namespace PSDHighGirth.ApproximationObstruction

open BlockFourier QuantifiedSquareApproximation UniformSquareApproximation
open scoped BigOperators

lemma tailRatio_le_one (a t : ℕ) : tailRatio a t ≤ 1 := by
  have hL := alphabetSize_one_le a
  have hbase : (1 : ℝ) ≤ 4*alphabetSize a := by linarith
  have hinv : (4*alphabetSize a)⁻¹ ≤ (1 : ℝ) := by
    simpa only [one_div,inv_one] using one_div_le_one_div_of_le zero_lt_one hbase
  exact pow_le_one₀ (inv_nonneg.mpr (by positivity)) hinv

lemma scaled_tailRatio (a t : ℕ) :
    (alphabetSize a)^t*tailRatio a t=(1/4 : ℝ)^t := by
  have hL : alphabetSize a≠0 := ne_of_gt (alphabetSize_pos a)
  unfold tailRatio
  rw [← mul_pow]
  congr 1
  field_simp

lemma scaled_error_le (a t : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    (alphabetSize a)^t*(2*B*tailRatio a t+B*(tailRatio a t)^2) ≤
      3*B*(1/4 : ℝ)^t := by
  have hδ := tailRatio_nonneg a t
  have hδ1 := tailRatio_le_one a t
  have hs : (tailRatio a t)^2 ≤ tailRatio a t := by nlinarith
  calc
    _ ≤ (alphabetSize a)^t*(2*B*tailRatio a t+B*tailRatio a t) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (alphabetSize_pos a).le _)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hB)
    _ = 3*B*((alphabetSize a)^t*tailRatio a t) := by ring
    _ = _ := by rw [scaled_tailRatio]

lemma linear_le_two_pow (t : ℕ) : t+2 ≤ 2*2^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ]
    omega

/-- An explicit threshold replaces the asymptotic limiting argument. -/
theorem scaled_error_lt_half (a t k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hlinear : B ≤ (k+1 : ℕ)*(t+2 : ℕ))
    (ht : 12*(k+1)+2 ≤ t) :
    (alphabetSize a)^t*(2*B*tailRatio a t+B*(tailRatio a t)^2) < 1/2 := by
  have hpNat := linear_le_two_pow t
  have hp : (t+2 : ℕ) ≤ 2*(2 : ℝ)^t := by exact_mod_cast hpNat
  have htwo : t<2^t := t.lt_two_pow_self
  have heNat : 12*(k+1)<2^t := lt_trans (by omega) htwo
  have he : (12 : ℝ)*(k+1 : ℕ)<(2 : ℝ)^t := by exact_mod_cast heNat
  have h2 : (0 : ℝ)<(2 : ℝ)^t := by positivity
  calc
    _ ≤ 3*B*(1/4 : ℝ)^t := scaled_error_le a t B hB
    _ ≤ 3*((k+1 : ℕ)*(t+2 : ℕ))*(1/4 : ℝ)^t := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlinear (by norm_num))
        (pow_nonneg (by norm_num) _)
    _ ≤ 3*((k+1 : ℕ)*(2*(2 : ℝ)^t))*(1/4 : ℝ)^t := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (by norm_num))
        (pow_nonneg (by norm_num) _)
    _ = 6*(k+1 : ℕ)/(2 : ℝ)^t := by
      have hpow : (2 : ℝ)^t*(1/4 : ℝ)^t=(1/2 : ℝ)^t := by rw [← mul_pow]; norm_num
      calc
        _ = 6*(k+1 : ℕ)*((2 : ℝ)^t*(1/4 : ℝ)^t) := by ring
        _ = _ := by rw [hpow,one_div_pow]; ring
    _ < 1/2 := (div_lt_iff₀ h2).mpr (by linarith)

theorem linear_functional_obstruction {t a D : ℕ} {I : Type*} [Fintype I]
    (Φ : (Cube t a → ℝ) →ₗ[ℝ] ℝ) (f : Cube t a → ℝ)
    (ε N E : ℝ) (g : I → Cube t a → ℝ)
    (hsquare : ∀ h, DegreeAtMost D h → 0 ≤ Φ (fun y => (h y)^2))
    (hnegative : Φ f = -ε)
    (hnorm : ∀ h : Cube t a → ℝ, (∀ y, |h y| ≤ E) → |Φ h| ≤ N*E)
    (hdegree : ∀ i, DegreeAtMost D (g i))
    (happrox : ∀ y, |f y-(∑ i, (g i y)^2)| ≤ E)
    (hsmall : N*E<ε) : False := by
  let fstar : Cube t a → ℝ := fun y => ∑ i, (g i y)^2
  have hfs : Φ fstar=∑ i, Φ (fun y => (g i y)^2) := by
    have he : fstar=∑ i, (fun y => (g i y)^2) := by funext y; simp [fstar]
    rw [he]
    exact map_sum Φ _ _
  have hpos : 0 ≤ Φ fstar := by
    rw [hfs]
    exact Finset.sum_nonneg fun i _ => hsquare (g i) (hdegree i)
  have hb := hnorm (f-fstar) happrox
  rw [map_sub,hnegative] at hb
  have hl : ε ≤ |-ε-Φ fstar| := by
    have h := neg_le_abs (-ε-Φ fstar)
    linarith
  linarith

theorem parity_obstruction (l k : ℕ) (hl : 1000 ≤ 2*l)
    (ht : 12*(k+1)+2 ≤ 2*l) (B : ℝ) (hB : 0 ≤ B)
    (hlinear : B ≤ (k+1 : ℕ)*(2*l+2 : ℕ))
    {I : Type*} [Fintype I] (g : I → Cube (2*l) 99 → ℝ)
    (hdegree : ∀ i, DegreeAtMost ((2*l)/1000) (g i))
    (happrox : ∀ y,
      |ParitySystem.shiftedDisagreements l (1/2) y-(∑ i, (g i y)^2)| ≤
        2*B*tailRatio 99 (2*l)+B*(tailRatio 99 (2*l))^2) : False := by
  apply linear_functional_obstruction (ParitySystem.functional l)
    (ParitySystem.shiftedDisagreements l (1/2)) (1/2) ((alphabetSize 99)^(2*l))
    (2*B*tailRatio 99 (2*l)+B*(tailRatio 99 (2*l))^2) g
  · exact ParitySystem.functional_square l hl
  · exact ParitySystem.functional_shift l hl (1/2)
  · intro f hf
    simpa only [alphabetSize,Nat.cast_pow,Nat.cast_ofNat] using
      ParitySystem.functional_bound l f hf
  · exact hdegree
  · exact happrox
  · exact scaled_error_lt_half 99 (2*l) k B hB hlinear ht

end PSDHighGirth.ApproximationObstruction

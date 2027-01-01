import PSDHighGirth.CubeMatrixTruncation

namespace PSDHighGirth.QuantifiedSquareApproximation

open Matrix BlockFourier FiniteMatrixAverages ProductCubeSmoothing
  MatrixSquareBounds CubeMatrixTruncation
open scoped BigOperators

noncomputable def alphabetSize (a : ℕ) : ℝ := (2 : ℝ)^a
noncomputable def smoothingWeight (a : ℕ) : ℝ := (64*(alphabetSize a)^4)^1000
noncomputable def tailRatio (a t : ℕ) : ℝ := ((4*alphabetSize a)⁻¹)^t

lemma alphabetSize_one_le (a : ℕ) : 1 ≤ alphabetSize a := one_le_pow₀ (by norm_num)
lemma alphabetSize_pos (a : ℕ) : 0 < alphabetSize a := lt_of_lt_of_le zero_lt_one (alphabetSize_one_le a)
lemma smoothingWeight_nonneg (a : ℕ) : 0 ≤ smoothingWeight a := by unfold smoothingWeight; positivity
lemma tailRatio_nonneg (a t : ℕ) : 0 ≤ tailRatio a t := by
  have hL := alphabetSize_pos a
  unfold tailRatio
  positivity

lemma discarded_weight_lower (a t d : ℕ) (hd : t/1000<d) :
    (64*(alphabetSize a)^4)^t ≤ (smoothingWeight a)^d := by
  have hL := alphabetSize_one_le a
  have hL4 : (1 : ℝ) ≤ (alphabetSize a)^4 := one_le_pow₀ hL
  have hb : (1 : ℝ) ≤ 64*(alphabetSize a)^4 := by nlinarith
  have hn : t ≤ 1000*d := by omega
  unfold smoothingWeight
  rw [← pow_mul]
  exact pow_le_pow_right₀ hb hn

lemma threshold_ratio_identity (a t : ℕ) (B : ℝ) :
    (64*(alphabetSize a)^4)^t*(B*(tailRatio a t)^2) =
      (alphabetSize a)^t*(B*(4*alphabetSize a)^t) := by
  let L := alphabetSize a
  have hL : L≠0 := ne_of_gt (alphabetSize_pos a)
  have he : (64*L^4)*((4*L)⁻¹)^2=L*(4*L) := by field_simp; ring
  change (64*L^4)^t*(B*(((4*L)⁻¹)^t)^2)=L^t*(B*(4*L)^t)
  calc
    _ = B*((64*L^4)*((4*L)⁻¹)^2)^t := by
      have hp : (((4*L)⁻¹)^t)^2=(((4*L)⁻¹)^2)^t := by
        rw [← pow_mul,← pow_mul,Nat.mul_comm]
      rw [mul_pow (64*L^4) (((4*L)⁻¹)^2),← hp]
      ring
    _ = _ := by rw [he,mul_pow]; ring

variable {R J K : Type} [Fintype R] [Fintype J] [Fintype K] {t a : ℕ}

lemma fourierMass_nonneg (w : ℝ) (hw : 0 ≤ w)
    (H : Cube t a → Cube t a → Matrix R K ℝ) : 0 ≤ fourierMass w H :=
  Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun p _ =>
    mul_nonneg (pow_nonneg hw _) (energy_nonneg _)

theorem post_factor_mass_le (w L r B : ℝ) (hw : 0 ≤ w) (hL : 0 ≤ L)
    (hr0 : 0 ≤ r) (hB : 0 ≤ B) (hr : r ≤ (2 : ℝ)^t)
    (H : Cube t a → Cube t a → Matrix R J ℝ) (V : Matrix J K ℝ)
    (hV : energy V ≤ r)
    (hmass : fourierMass w H ≤ L^t*Real.sqrt r*B*Real.sqrt ((2 : ℝ)^t)) :
    fourierMass w (fun q y => H q y*V) ≤ B*(4*L)^t := by
  have h2 : (0 : ℝ) ≤ (2 : ℝ)^t := pow_nonneg (by norm_num) _
  have hs : Real.sqrt r*Real.sqrt ((2 : ℝ)^t) ≤ (2 : ℝ)^t := by
    calc
      _ ≤ Real.sqrt ((2 : ℝ)^t)*Real.sqrt ((2 : ℝ)^t) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt h2
  have hprod : r*(Real.sqrt r*Real.sqrt ((2 : ℝ)^t)) ≤ (2 : ℝ)^t*(2 : ℝ)^t :=
    mul_le_mul hr hs (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h2
  have h4 : (2 : ℝ)^t*(2 : ℝ)^t=(4 : ℝ)^t := by rw [← mul_pow]; norm_num
  calc
    _ ≤ energy V*fourierMass w H := fourierMass_right_mul_le w hw H V
    _ ≤ r*(L^t*Real.sqrt r*B*Real.sqrt ((2 : ℝ)^t)) :=
      mul_le_mul hV hmass (fourierMass_nonneg w hw H) hr0
    _ = (L^t*B)*(r*(Real.sqrt r*Real.sqrt ((2 : ℝ)^t))) := by ring
    _ ≤ (L^t*B)*((2 : ℝ)^t*(2 : ℝ)^t) :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (pow_nonneg hL _) hB)
    _ = _ := by rw [h4,mul_pow]; ring

/-- The concrete exponential tail estimate at D=floor(t/1000). The weight
is an integer power, so this argument does not require real exponentiation. -/
theorem chosen_tail_bound (r B : ℝ) (hr0 : 0 ≤ r) (hB : 0 ≤ B)
    (hr : r ≤ (2 : ℝ)^t)
    (H : Cube t a → Cube t a → Matrix R J ℝ) (V : Matrix J K ℝ)
    (hV : energy V ≤ r)
    (hmass : fourierMass (smoothingWeight a) H ≤
      (alphabetSize a)^t*Real.sqrt r*B*Real.sqrt ((2 : ℝ)^t))
    (y : Cube t a) :
    tailEnergy (t/1000) (fun q y => H q y*V) y ≤ B*(tailRatio a t)^2 := by
  have hLa := alphabetSize_pos a
  have hT : 0 < (64*(alphabetSize a)^4)^t := by positivity
  have hmass' := post_factor_mass_le (smoothingWeight a) (alphabetSize a) r B
    (smoothingWeight_nonneg a) (alphabetSize_pos a).le hr0 hB hr H V hV hmass
  have hc : (Fintype.card (Cube t a) : ℝ)=(alphabetSize a)^t := by
    rw [card_cube,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  apply (mul_le_mul_iff_right₀ hT).mp
  calc
    _ ≤ (Fintype.card (Cube t a) : ℝ)*fourierMass (smoothingWeight a) (fun q y => H q y*V) :=
      threshold_tail_le (smoothingWeight a) ((64*(alphabetSize a)^4)^t)
        (smoothingWeight_nonneg a) hT.le (t/1000)
        (fun q p hd => discarded_weight_lower a t (distance q p) hd) _ y
    _ = (alphabetSize a)^t*fourierMass (smoothingWeight a) (fun q y => H q y*V) := by rw [hc]
    _ ≤ (alphabetSize a)^t*(B*(4*alphabetSize a)^t) :=
      mul_le_mul_of_nonneg_left hmass' (pow_nonneg (alphabetSize_pos a).le _)
    _ = _ := (threshold_ratio_identity a t B).symm

end PSDHighGirth.QuantifiedSquareApproximation

import PSDHighGirth.ProductCubeSmoothing

namespace PSDHighGirth.CubeMatrixTruncation

open Matrix BlockFourier FiniteMatrixAverages ProductCubeSmoothing MatrixSquareBounds
open scoped BigOperators

variable {R K J : Type} [Fintype R] [Fintype K] [Fintype J] {t a : ℕ}

noncomputable def matrixTruncate (q : Cube t a) (D : ℕ)
    (H : Cube t a → Matrix R K ℝ) (y : Cube t a) : Matrix R K ℝ :=
  fun i j => truncateAt q D (fun z => H z i j) y

noncomputable def fourierMass (w : ℝ)
    (H : Cube t a → Cube t a → Matrix R K ℝ) : ℝ :=
  ∑ q, ∑ p, w^(distance q p)*energy (cubeCoefficient (H q) p)

noncomputable def tailEnergy (D : ℕ)
    (H : Cube t a → Cube t a → Matrix R K ℝ) (y : Cube t a) : ℝ :=
  ∑ q, energy (H q y-matrixTruncate q D (H q) y)

lemma cubeCoefficient_right_mul (H : Cube t a → Matrix R J ℝ) (V : Matrix J K ℝ)
    (p : Cube t a) :
    cubeCoefficient (fun y => H y*V) p=cubeCoefficient H p*V := by
  ext i j
  change mean (fun y => (∑ k : J, H y i k*V k j)*character p y) =
    ∑ k : J, mean (fun y => H y i k*character p y)*V k j
  simp only [Finset.sum_mul]
  rw [mean_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = mean (fun y => (H y i k*character p y)*V k j) := by congr 1; funext y; ring
    _ = _ := mean_mul_const _ _

theorem fourierMass_right_mul_le (w : ℝ) (hw : 0 ≤ w)
    (H : Cube t a → Cube t a → Matrix R J ℝ) (V : Matrix J K ℝ) :
    fourierMass w (fun q y => H q y*V) ≤ energy V*fourierMass w H := by
  unfold fourierMass
  simp only [cubeCoefficient_right_mul]
  calc
    _ ≤ ∑ q, ∑ p, w^(distance q p)*(energy (cubeCoefficient (H q) p)*energy V) := by
      apply Finset.sum_le_sum
      intro q _
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (energy_mul_le _ _) (pow_nonneg hw _)
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro p _
      ring

lemma matrix_tail_expansion (q : Cube t a) (D : ℕ)
    (H : Cube t a → Matrix R K ℝ) (y : Cube t a) :
    H y-matrixTruncate q D H y =
      ∑ p, if D<distance q p then character p y • cubeCoefficient H p else 0 := by
  ext i j
  change H y i j-(∑ p, if distance q p≤D then
      fourierCoeff (fun z => H z i j) p*character p y else 0) = _
  rw [fourier_inversion (fun z => H z i j) y,← Finset.sum_sub_distrib]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hd : distance q p≤D
  · simp [hd,not_lt.mpr hd]
  · simp [hd,not_le.mp hd,cubeCoefficient,smul_eq_mul,mul_comm]

lemma matrix_tail_energy_le (q : Cube t a) (D : ℕ)
    (H : Cube t a → Matrix R K ℝ) (y : Cube t a) :
    energy (H y-matrixTruncate q D H y) ≤
      (Fintype.card (Cube t a) : ℝ)*
        ∑ p, if D<distance q p then energy (cubeCoefficient H p) else 0 := by
  rw [matrix_tail_expansion]
  have he (p : Cube t a) :
      energy (if D<distance q p then character p y • cubeCoefficient H p else 0)=
        if D<distance q p then energy (cubeCoefficient H p) else 0 := by
    by_cases hd : D<distance q p
    · rw [if_pos hd,if_pos hd,energy_smul,character_sq,one_mul]
    · simp [hd,energy]
  simpa only [he] using energy_sum_le
    (fun p => if D<distance q p then character p y • cubeCoefficient H p else 0)

/-- Uniform tail estimate with a freely chosen lower bound on discarded
frequency weights. The threshold is multiplied, avoiding division at zero. -/
theorem threshold_tail_le (w T : ℝ) (hw : 0 ≤ w) (hT : 0 ≤ T) (D : ℕ)
    (hthreshold : ∀ q p : Cube t a, D<distance q p → T≤w^(distance q p))
    (H : Cube t a → Cube t a → Matrix R K ℝ) (y : Cube t a) :
    T*tailEnergy D H y ≤ (Fintype.card (Cube t a) : ℝ)*fourierMass w H := by
  have hq (q : Cube t a) :
      T*energy (H q y-matrixTruncate q D (H q) y) ≤
        (Fintype.card (Cube t a) : ℝ)*
          ∑ p, w^(distance q p)*energy (cubeCoefficient (H q) p) := by
    have ht : T*(∑ p, if D<distance q p then energy (cubeCoefficient (H q) p) else 0) ≤
        ∑ p, w^(distance q p)*energy (cubeCoefficient (H q) p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      by_cases hd : D<distance q p
      · rw [if_pos hd]
        exact mul_le_mul_of_nonneg_right (hthreshold q p hd) (energy_nonneg _)
      · rw [if_neg hd,mul_zero]
        exact mul_nonneg (pow_nonneg hw _) (energy_nonneg _)
    calc
      _ ≤ T*((Fintype.card (Cube t a) : ℝ)*
          ∑ p, if D<distance q p then energy (cubeCoefficient (H q) p) else 0) :=
        mul_le_mul_of_nonneg_left (matrix_tail_energy_le q D (H q) y) hT
      _ = (Fintype.card (Cube t a) : ℝ)*
          (T*(∑ p, if D<distance q p then energy (cubeCoefficient (H q) p) else 0)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  unfold tailEnergy fourierMass
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => by simpa only [Finset.mul_sum] using hq q

lemma scalar_square_difference_bound {I : Type*} [Fintype I]
    (f g : I → ℝ) (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hfull : ∑ i, (f i)^2 ≤ B) (htail : ∑ i, (f i-g i)^2 ≤ B*δ^2) :
    |(∑ i, (f i)^2)-(∑ i, (g i)^2)| ≤ 2*B*δ+B*δ^2 := by
  let E : ℝ := ∑ i, (f i-g i)^2
  let Z : ℝ := ∑ i, f i*(f i-g i)
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hF : 0 ≤ ∑ i, (f i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hz : Z^2 ≤ (B*δ)^2 := by
    calc
      _ ≤ (∑ i, (f i)^2)*E := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ B*(B*δ^2) := mul_le_mul hfull htail hE hB
      _ = _ := by ring
  have habs : |Z| ≤ B*δ := by
    apply le_of_sq_le_sq _ (mul_nonneg hB hδ)
    simpa only [sq_abs] using hz
  have hid : (∑ i, (f i)^2)-(∑ i, (g i)^2)=2*Z-E := by
    unfold Z E
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hid]
  calc
    _ ≤ |2*Z|+|E| := abs_sub _ _
    _ = 2*|Z|+E := by rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ)≤2),abs_of_nonneg hE]
    _ ≤ 2*(B*δ)+B*δ^2 := add_le_add (mul_le_mul_of_nonneg_left habs (by norm_num)) htail
    _ = _ := by ring

end PSDHighGirth.CubeMatrixTruncation

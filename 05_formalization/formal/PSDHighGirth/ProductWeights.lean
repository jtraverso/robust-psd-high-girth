import PSDHighGirth.ProductInputEquiv

namespace PSDHighGirth.ProductSquareSmoothing
open Matrix FiniteMatrixAverages
open scoped BigOperators
variable {Y K : Type} [Fintype Y] [Fintype K] {θ : ℝ}

noncomputable def productWeight : (Cs : List (Channel Y θ)) →
    Parameters Cs → Points Cs → Inputs Cs → ℝ
  | [], _, _, _ => 1
  | C::Cs, m, y, x => C.π m.1 y.2 x.1 * productWeight Cs m.2 y.1 x.2

lemma productWeight_nonneg (Cs : List (Channel Y θ))
    (m : Parameters Cs) (y : Points Cs) (x : Inputs Cs) : 0 ≤ productWeight Cs m y x := by
  induction Cs with
  | nil => exact zero_le_one
  | cons C Cs ih => exact mul_nonneg (C.positive _ _ _) (ih m.2 y.1 x.2)

theorem productWeight_mass (Cs : List (Channel Y θ))
    (m : Parameters Cs) (y : Points Cs) : ∑ x, productWeight Cs m y x = 1 := by
  induction Cs with
  | nil => simp [productWeight, Inputs]
  | cons C Cs ih =>
    change (∑ x : C.X × Inputs Cs, C.π m.1 y.2 x.1 * productWeight Cs m.2 y.1 x.2) = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ih, mul_one]
    exact C.mass _ _

theorem productAverage_eq_sum (Cs : List (Channel Y θ))
    (F : Inputs Cs → Matrix K K ℝ) (m : Parameters Cs) (y : Points Cs) :
    productAverage Cs F m y = ∑ x, productWeight Cs m y x • F x := by
  induction Cs with
  | nil => simp [productAverage, productWeight, Inputs]
  | cons C Cs ih =>
    change weightedMatrix (C.π m.1 y.2)
      (fun x => productAverage Cs (fun xs => F (x,xs)) m.2 y.1) = _
    simp only [ih]
    ext i j
    simp only [weightedMatrix, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, productWeight, mul_assoc]

theorem trace_productAverage (Cs : List (Channel Y θ))
    (F : Inputs Cs → Matrix K K ℝ) (B : Matrix K K ℝ)
    (m : Parameters Cs) (y : Points Cs) :
    Matrix.trace (productAverage Cs F m y * B) =
      ∑ x, productWeight Cs m y x * Matrix.trace (F x * B) := by
  rw [productAverage_eq_sum, Matrix.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem trace_productAverage_of_support (Cs : List (Channel Y θ))
    (F : Inputs Cs → Matrix K K ℝ) (B : Matrix K K ℝ)
    (m : Parameters Cs) (y : Points Cs) (c : ℝ)
    (hc : ∀ x, productWeight Cs m y x ≠ 0 → Matrix.trace (F x * B) = c) :
    Matrix.trace (productAverage Cs F m y * B) = c := by
  rw [trace_productAverage]
  calc
    _ = ∑ x, productWeight Cs m y x * c := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : productWeight Cs m y x = 0
      · rw [hx, zero_mul, zero_mul]
      · rw [hc x hx]
    _ = c := by rw [← Finset.sum_mul, productWeight_mass, one_mul]

theorem trace_productAverage_le (Cs : List (Channel Y θ))
    (F : Inputs Cs → Matrix K K ℝ) (B : Matrix K K ℝ)
    (m : Parameters Cs) (y : Points Cs) (c : ℝ)
    (hc : ∀ x, Matrix.trace (F x * B) ≤ c) :
    Matrix.trace (productAverage Cs F m y * B) ≤ c := by
  rw [trace_productAverage]
  calc
    _ ≤ ∑ x, productWeight Cs m y x * c := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hc x) (productWeight_nonneg Cs m y x)
    _ = c := by rw [← Finset.sum_mul, productWeight_mass, one_mul]

end PSDHighGirth.ProductSquareSmoothing

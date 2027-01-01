import PSDHighGirth.FiniteMatrixAverages
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The centered second-moment kernel of a finite probability channel. -/
namespace PSDHighGirth.ChannelKernel

open scoped BigOperators
open FiniteMatrixAverages OAI.SquareRootDegree Matrix

variable {X M : Type*} [Fintype X] [Fintype M]

noncomputable def kernel (π : M → X → ℝ) : Matrix X X ℝ :=
  fun x y => (Fintype.card X : ℝ) * mean (fun m => π m x * π m y)

noncomputable def centeredWeight (π : M → X → ℝ) : M → X → ℝ :=
  fun m x => π m x - (Fintype.card X : ℝ)⁻¹

noncomputable def centeredKernel (π : M → X → ℝ) : Matrix X X ℝ :=
  kernel (centeredWeight π)

lemma kernel_symmetric (π : M → X → ℝ) (x y : X) : kernel π x y = kernel π y x := by
  simp only [kernel, mul_comm]

lemma centeredKernel_symmetric (π : M → X → ℝ) (x y : X) :
    centeredKernel π x y = centeredKernel π y x := kernel_symmetric _ _ _

lemma kernel_row_sum [Nonempty M] [Nonempty X] (π : M → X → ℝ)
    (hmass : ∀ m, ∑ x, π m x=1)
    (hmarginal : ∀ x, mean (fun m => π m x)=(Fintype.card X : ℝ)⁻¹) (x : X) :
    ∑ y, kernel π x y = 1 := by
  simp only [kernel, ← Finset.mul_sum, ← average_sum]
  simp only [← Finset.mul_sum, hmass, mul_one, hmarginal]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma centeredWeight_sum [Nonempty X] (π : M → X → ℝ)
    (hmass : ∀ m, ∑ x, π m x=1) (m : M) : ∑ x, centeredWeight π m x=0 := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [centeredWeight, Finset.sum_sub_distrib, hmass, hn]

lemma centeredKernel_row_sum [Nonempty X] (π : M → X → ℝ)
    (hmass : ∀ m, ∑ x, π m x=1) (x : X) : ∑ y, centeredKernel π x y=0 := by
  simp only [centeredKernel, kernel, ← Finset.mul_sum, ← average_sum]
  simp only [← Finset.mul_sum, centeredWeight_sum π hmass, mul_zero]
  simp [mean, average]

lemma centeredKernel_eq [Nonempty X] [Nonempty M] (π : M → X → ℝ)
    (hmarginal : ∀ x, mean (fun m => π m x)=(Fintype.card X : ℝ)⁻¹) (x y : X) :
    centeredKernel π x y = kernel π x y - (Fintype.card X : ℝ)⁻¹ := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (m : M) : centeredWeight π m x * centeredWeight π m y =
      π m x * π m y - (Fintype.card X : ℝ)⁻¹ * π m x -
        (Fintype.card X : ℝ)⁻¹ * π m y + ((Fintype.card X : ℝ)⁻¹)^2 := by
    unfold centeredWeight
    ring
  simp only [centeredKernel, kernel, he, average_add, average_sub,
    average_const_mul, average_const, hmarginal]
  field_simp
  ring

lemma weighted_centered (π : M → X → ℝ) (f : X → ℝ) (m : M) :
    (∑ x, centeredWeight π m x*f x) = (∑ x, π m x*f x)-mean f := by
  simp only [centeredWeight, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mean, average]

lemma kernel_quadratic [Nonempty X] (π : M → X → ℝ) (f : X → ℝ) :
    mean (fun m => (∑ x, π m x*f x)^2) =
      (Fintype.card X : ℝ)⁻¹ * ∑ x, f x * (kernel π *ᵥ f) x := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (m : M) : (∑ x, π m x*f x)^2 =
      ∑ x, ∑ y, (π m x*π m y)*(f x*f y) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp only [he, average_sum, average_mul_const, Matrix.mulVec, dotProduct,
    kernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  field_simp

theorem variance_quadratic [Nonempty X] (π : M → X → ℝ) (f : X → ℝ) :
    mean (fun m => ((∑ x, π m x*f x)-mean f)^2) =
      (Fintype.card X : ℝ)⁻¹ * ∑ x, f x*(centeredKernel π *ᵥ f) x := by
  simp_rw [← weighted_centered]
  exact kernel_quadratic (centeredWeight π) f

lemma trace_square_of_symmetric [DecidableEq X] (K : Matrix X X ℝ)
    (hK : ∀ x y, K x y=K y x) : Matrix.trace (K*K) = ∑ x, ∑ y, (K x y)^2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [hK y x, pow_two]

theorem trace_centered_square [DecidableEq X] [Nonempty X] [Nonempty M]
    (π : M → X → ℝ) (hmass : ∀ m, ∑ x, π m x=1)
    (hmarginal : ∀ x, mean (fun m => π m x)=(Fintype.card X : ℝ)⁻¹) :
    Matrix.trace (centeredKernel π * centeredKernel π) = Matrix.trace (kernel π * kernel π)-1 := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [trace_square_of_symmetric _ (centeredKernel_symmetric π),
    trace_square_of_symmetric _ (kernel_symmetric π)]
  simp only [centeredKernel_eq π hmarginal]
  have he (x : X) : (∑ y, (kernel π x y-(Fintype.card X : ℝ)⁻¹)^2) =
      (∑ y, (kernel π x y)^2)-(Fintype.card X : ℝ)⁻¹ := by
    calc
      _ = ∑ y, ((kernel π x y)^2 -
          2*(Fintype.card X : ℝ)⁻¹*kernel π x y + ((Fintype.card X : ℝ)⁻¹)^2) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = (∑ y, (kernel π x y)^2) -
          2*(Fintype.card X : ℝ)⁻¹*(∑ y, kernel π x y) +
          (Fintype.card X : ℝ)*((Fintype.card X : ℝ)⁻¹)^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [kernel_row_sum π hmass hmarginal]; field_simp; ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_inv_cancel₀ hn]

#print axioms variance_quadratic
#print axioms trace_centered_square

end PSDHighGirth.ChannelKernel

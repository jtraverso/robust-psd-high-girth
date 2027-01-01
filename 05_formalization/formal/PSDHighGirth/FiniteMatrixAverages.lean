import OAI.Combinatorics.BooleanFunctions.Walsh
import PSDHighGirth.BinaryPSDSplitting
import Mathlib.Algebra.Order.Chebyshev

namespace PSDHighGirth.FiniteMatrixAverages

open scoped BigOperators

noncomputable abbrev mean {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  OAI.SquareRootDegree.average f

variable {X M I J : Type*} [Fintype X] [Fintype M] [Fintype I] [Fintype J]

noncomputable def energy (A : Matrix I J ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

noncomputable def matrixMean (F : X → Matrix I J ℝ) : Matrix I J ℝ :=
  fun i j => mean (fun x => F x i j)

noncomputable def weightedMatrix (w : X → ℝ) (F : X → Matrix I J ℝ) : Matrix I J ℝ :=
  fun i j => ∑ x, w x*F x i j

lemma energy_nonneg (A : Matrix I J ℝ) : 0 ≤ energy A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

lemma energy_smul (c : ℝ) (A : Matrix I J ℝ) :
    energy (c • A)=c^2*energy A := by
  simp only [energy,Matrix.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]

lemma weighted_square_le (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x=1) :
    (∑ x, w x*f x)^2 ≤ ∑ x, w x*(f x)^2 := by
  let μ : ℝ := ∑ x, w x*f x
  have hn : 0 ≤ ∑ x, w x*(f x-μ)^2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have he : (∑ x, w x*(f x-μ)^2) = (∑ x, w x*(f x)^2)-μ^2 := by
    calc
      _ = ∑ x, (w x*(f x)^2-2*μ*(w x*f x)+μ^2*w x) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = (∑ x, w x*(f x)^2)-2*μ*μ+μ^2*1 := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum,← Finset.mul_sum,hs]
      _ = _ := by ring
  rw [he] at hn
  change μ^2 ≤ _
  linarith

lemma energy_weighted_le (w : X → ℝ) (F : X → Matrix I J ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x=1) :
    energy (weightedMatrix w F) ≤ ∑ x, w x*energy (F x) := by
  calc
    _ ≤ ∑ i, ∑ j, ∑ x, w x*(F x i j)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact weighted_square_le w (fun x => F x i j) hw hs
    _ = _ := by
      calc
        (∑ i, ∑ j, ∑ x, w x*(F x i j)^2) =
            ∑ i, ∑ x, ∑ j, w x*(F x i j)^2 := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = ∑ x, ∑ i, ∑ j, w x*(F x i j)^2 := Finset.sum_comm
        _ = _ := by simp only [energy,Finset.mul_sum]

lemma energy_matrixMean_le [Nonempty X] (F : X → Matrix I J ℝ) :
    energy (matrixMean F) ≤ mean (fun x => energy (F x)) := by
  let w : X → ℝ := fun _ => (Fintype.card X : ℝ)⁻¹
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : ∀ x, 0 ≤ w x := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hs : ∑ x, w x=1 := by simp [w,hn]
  have he : weightedMatrix w F=matrixMean F := by
    ext i j
    simp only [weightedMatrix,matrixMean,w,mean,OAI.SquareRootDegree.average,← Finset.mul_sum]
  have h := energy_weighted_le w F hw hs
  rw [he] at h
  simpa only [w,mean,OAI.SquareRootDegree.average,← Finset.mul_sum] using h

lemma mean_energy (F : X → Matrix I J ℝ) :
    mean (fun x => energy (F x)) =
      ∑ i, ∑ j, mean (fun x => (F x i j)^2) := by
  simp only [energy,OAI.SquareRootDegree.average_sum]

/-- Scalar variance implies matrix variance with exactly the same constant,
independent of either matrix dimension. -/
theorem matrix_variance_of_scalar (w : M → X → ℝ) (θ : ℝ)
    (hvariance : ∀ f : X → ℝ,
      mean (fun m => ((∑ x, w m x*f x)-mean f)^2) ≤
        θ*mean (fun x => (f x)^2))
    (F : X → Matrix I J ℝ) :
    mean (fun m => energy (weightedMatrix (w m) F-matrixMean F)) ≤
      θ*mean (fun x => energy (F x)) := by
  rw [mean_energy,mean_energy]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact hvariance (fun x => F x i j)

theorem mean_energy_weighted_le (w : M → X → ℝ) (F : X → Matrix I J ℝ)
    (hpositive : ∀ m x, 0 ≤ w m x) (hmass : ∀ m, ∑ x, w m x=1)
    (hmarginal : ∀ x, mean (fun m => w m x)=(Fintype.card X : ℝ)⁻¹) :
    mean (fun m => energy (weightedMatrix (w m) F)) ≤
      mean (fun x => energy (F x)) := by
  calc
    _ ≤ mean (fun m => ∑ x, w m x*energy (F x)) :=
      OAI.SquareRootDegree.average_mono fun m => energy_weighted_le (w m) F
        (hpositive m) (hmass m)
    _ = ∑ x, mean (fun m => w m x*energy (F x)) :=
      OAI.SquareRootDegree.average_sum _ _
    _ = ∑ x, (Fintype.card X : ℝ)⁻¹*energy (F x) := by
      apply Finset.sum_congr rfl
      intro x _
      change OAI.SquareRootDegree.average (fun m => w m x*energy (F x)) = _
      rw [OAI.SquareRootDegree.average_mul_const]
      exact congrArg (fun r : ℝ => r*energy (F x)) (hmarginal x)
    _ = _ := by simp only [mean,OAI.SquareRootDegree.average,Finset.mul_sum]

lemma energy_sum_le (F : X → Matrix I J ℝ) :
    energy (∑ x, F x) ≤ (Fintype.card X : ℝ)*∑ x, energy (F x) := by
  calc
    _ ≤ ∑ i, ∑ j, (Fintype.card X : ℝ)*(∑ x, (F x i j)^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.sum_apply,Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => F x i j))
    _ = (Fintype.card X : ℝ)*(∑ i, ∑ j, ∑ x, (F x i j)^2) := by
      simp only [Finset.mul_sum]
    _ = _ := by
      congr 1
      calc
        (∑ i, ∑ j, ∑ x, (F x i j)^2) =
            ∑ i, ∑ x, ∑ j, (F x i j)^2 := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = ∑ x, ∑ i, ∑ j, (F x i j)^2 := Finset.sum_comm
        _ = _ := rfl

lemma mean_sub (f g : X → ℝ) :
    mean (fun x => f x-g x)=mean f-mean g :=
  OAI.SquareRootDegree.average_sub f g

lemma mean_add (f g : X → ℝ) :
    mean (fun x => f x+g x)=mean f+mean g :=
  OAI.SquareRootDegree.average_add f g

lemma mean_sum {Z : Type*} [Fintype Z] (f : X → Z → ℝ) :
    mean (fun x => ∑ z, f x z)=∑ z, mean (fun x => f x z) :=
  OAI.SquareRootDegree.average_sum _ _

lemma mean_mul_const (f : X → ℝ) (c : ℝ) :
    mean (fun x => f x*c)=mean f*c :=
  OAI.SquareRootDegree.average_mul_const f c

lemma mean_const_mul (c : ℝ) (f : X → ℝ) :
    mean (fun x => c*f x)=c*mean f :=
  OAI.SquareRootDegree.average_const_mul c f

lemma mean_swap {Y : Type*} [Fintype Y] (f : X → Y → ℝ) :
    mean (fun x => mean (fun y => f x y)) =
      mean (fun y => mean (fun x => f x y)) := by
  unfold mean OAI.SquareRootDegree.average
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma matrixMean_centered_sign (χ : X → ℝ) (F : X → Matrix I J ℝ)
    (B : Matrix I J ℝ) (hχ : mean χ=0) :
    matrixMean (fun x => χ x • (F x-B))=matrixMean (fun x => χ x • F x) := by
  ext i j
  change mean (fun x => χ x*(F x i j-B i j)) =
    mean (fun x => χ x*F x i j)
  simp_rw [mul_sub]
  rw [mean_sub,mean_mul_const,hχ,zero_mul,sub_zero]

lemma mean_signed_energy_le {Y : Type*} [Fintype Y] [Nonempty Y]
    (χ : Y → ℝ) (F : Y → M → Matrix I J ℝ)
    (hχ : ∀ y, (χ y)^2=1) {E : ℝ}
    (hF : ∀ y, mean (fun m => energy (F y m)) ≤ E) :
    mean (fun m => energy (matrixMean (fun y => χ y • F y m))) ≤ E := by
  calc
    _ ≤ mean (fun m => mean (fun y => energy (χ y • F y m))) :=
      OAI.SquareRootDegree.average_mono fun m =>
        energy_matrixMean_le (fun y => χ y • F y m)
    _ = mean (fun y => mean (fun m => energy (χ y • F y m))) :=
      mean_swap _
    _ = mean (fun y => mean (fun m => energy (F y m))) := by
      simp only [energy_smul,hχ,one_mul]
    _ ≤ mean (fun _ : Y => E) := OAI.SquareRootDegree.average_mono hF
    _ = E := OAI.SquareRootDegree.average_const E

/-- Mean-zero signs remove the constant component before the variance bound.
This is the off-diagonal frequency overlap estimate before normalization. -/
theorem mean_channel_fourier_energy {Y : Type*} [Fintype Y] [Nonempty Y]
    (w : Y → M → X → ℝ) (χ : Y → ℝ) (θ : ℝ)
    (hχ : ∀ y, (χ y)^2=1) (hχzero : mean χ=0)
    (hvariance : ∀ y, ∀ f : X → ℝ,
      mean (fun m => ((∑ x, w y m x*f x)-mean f)^2) ≤
        θ*mean (fun x => (f x)^2))
    (F : X → Matrix I J ℝ) :
    mean (fun m => energy (matrixMean (fun y => χ y • weightedMatrix (w y m) F))) ≤
      θ*mean (fun x => energy (F x)) := by
  have he (m : M) :
      matrixMean (fun y => χ y • (weightedMatrix (w y m) F-matrixMean F)) =
        matrixMean (fun y => χ y • weightedMatrix (w y m) F) :=
    matrixMean_centered_sign χ (fun y => weightedMatrix (w y m) F) (matrixMean F) hχzero
  have h := mean_signed_energy_le χ
    (fun y m => weightedMatrix (w y m) F-matrixMean F) hχ
    (fun y => matrix_variance_of_scalar (w y) θ (hvariance y) F)
  simpa only [he] using h

end PSDHighGirth.FiniteMatrixAverages

import PSDHighGirth.ProductSquareSmoothing
import PSDHighGirth.MatrixSquareBounds
import Mathlib.Data.Fintype.Lattice

namespace PSDHighGirth.ProductSquareSmoothing

open Matrix BinaryPSDSplitting FiniteMatrixAverages GramPotential
  MatrixFourierSquares MatrixSquareBounds
open scoped BigOperators

variable {Y K : Type} [Fintype Y] [Fintype K] {θ : ℝ}

lemma card_points (Cs : List (Channel Y θ)) :
    Fintype.card (Points Cs)=(Fintype.card Y)^Cs.length := by
  induction Cs with
  | nil => simp [Points]
  | cons C Cs ih =>
    change Fintype.card (Points Cs × Y)=(Fintype.card Y)^(Cs.length+1)
    rw [Fintype.card_prod,ih,pow_succ]

lemma exists_le_mean {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    ∃ a, f a ≤ mean f := by
  obtain ⟨a,ha⟩ := Finite.exists_min f
  refine ⟨a,?_⟩
  have h := OAI.SquareRootDegree.average_mono ha
  rw [OAI.SquareRootDegree.average_const] at h
  exact h

/-- PSD input version of the complete product smoothing construction. -/
theorem exists_product_psd_squares [DecidableEq Y] [Nonempty Y] [DecidableEq K]
    (ψ : Y → Y → ℝ) (hunit : ∀ z y, (ψ z y)^2=1)
    (horth : ∀ z z', z≠z' → mean (fun y => ψ z y*ψ z' y)=0)
    (w : ℝ) (hw : 0 ≤ w) (hθ : 0 ≤ θ)
    (hparameter : (Fintype.card Y : ℝ)*w^2*(2 : ℝ)^(Fintype.card Y-1)*θ ≤ 1)
    (Cs : List (Channel Y θ)) (F : Inputs Cs → Matrix K K ℝ)
    (hF : ∀ x, (F x).PosSemidef) (B : ℝ) (hB : 0 ≤ B)
    (htrace : ∀ x, Matrix.trace (F x) ≤ B) :
    ∃ H : Parameters Cs → Points Cs → Points Cs → Matrix (Rows Cs K) K ℝ,
      (∀ m y, (∑ q, (H m q y)ᵀ*H m q y)=productAverage Cs F m y) ∧
      mean (fun m => ∑ q, energy
        (weightedGram (weights w Cs q) (chars ψ Cs) (H m q))) ≤
        (2 : ℝ)^Cs.length*B^2 := by
  classical
  choose G hsym hleft hright using fun x => exists_psd_square (F x) (hF x)
  obtain ⟨H,hsq,hbound⟩ := exists_product_squares ψ hunit horth w hw hθ hparameter Cs G
  refine ⟨H,?_,?_⟩
  · simpa only [hleft] using hsq
  · calc
      _ ≤ (2 : ℝ)^Cs.length*mean (fun x => energy (G x*(G x)ᵀ)) := hbound
      _ = (2 : ℝ)^Cs.length*mean (fun x => energy (F x)) := by simp only [hright]
      _ ≤ (2 : ℝ)^Cs.length*mean (fun _ : Inputs Cs => B^2) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
        apply OAI.SquareRootDegree.average_mono
        intro x
        exact (psd_energy_le_trace_sq (F x) (hF x)).trans
          ((sq_le_sq₀ (hF x).trace_nonneg hB).mpr (htrace x))
      _ = _ := congrArg (fun r : ℝ => (2 : ℝ)^Cs.length*r)
        (OAI.SquareRootDegree.average_const (α := Inputs Cs) (B^2))

/-- A concrete column and square representation with the weighted Fourier mass
bound. The matrix row dimension is unrestricted; only the original columns K
enter the bound. -/
theorem exists_product_fourier_mass [DecidableEq Y] [Nonempty Y] [DecidableEq K]
    (ψ : Y → Y → ℝ) (hunit : ∀ z y, (ψ z y)^2=1)
    (horth : ∀ z z', z≠z' → mean (fun y => ψ z y*ψ z' y)=0)
    (w : ℝ) (hw : 0 ≤ w) (hθ : 0 ≤ θ)
    (hparameter : (Fintype.card Y : ℝ)*w^2*(2 : ℝ)^(Fintype.card Y-1)*θ ≤ 1)
    (Cs : List (Channel Y θ)) (F : Inputs Cs → Matrix K K ℝ)
    (hF : ∀ x, (F x).PosSemidef) (B : ℝ) (hB : 0 ≤ B)
    (htrace : ∀ x, Matrix.trace (F x) ≤ B) :
    ∃ m : Parameters Cs, ∃ H : Points Cs → Points Cs → Matrix (Rows Cs K) K ℝ,
      (∀ y, (∑ q, (H q y)ᵀ*H q y)=productAverage Cs F m y) ∧
      (∑ q, ∑ p, weights w Cs q p*energy (coefficient (chars ψ Cs) (H q) p)) ≤
        (Fintype.card Y : ℝ)^Cs.length*Real.sqrt (Fintype.card K)*B*
          Real.sqrt ((2 : ℝ)^Cs.length) := by
  classical
  obtain ⟨H,hsq,hpotential⟩ :=
    exists_product_psd_squares ψ hunit horth w hw hθ hparameter Cs F hF B hB htrace
  obtain ⟨m,hm⟩ := exists_le_mean (fun m => ∑ q, energy
    (weightedGram (weights w Cs q) (chars ψ Cs) (H m q)))
  refine ⟨m,H m,hsq m,?_⟩
  have hmass := weighted_mass_sq_le (weights w Cs) (weights_nonneg w hw Cs)
    (chars ψ Cs) (H m)
  have hcard : (Fintype.card (Points Cs) : ℝ)=(Fintype.card Y : ℝ)^Cs.length := by
    rw [card_points,Nat.cast_pow]
  rw [hcard] at hmass
  have hsqbound := hmass.trans
    (mul_le_mul_of_nonneg_left (hm.trans hpotential)
      (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (pow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)))
  have hnK : (0 : ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ (2 : ℝ)^Cs.length := pow_nonneg (by norm_num) _
  have he : ((Fintype.card Y : ℝ)^Cs.length*Real.sqrt (Fintype.card K)*B*
        Real.sqrt ((2 : ℝ)^Cs.length))^2 =
      (Fintype.card Y : ℝ)^Cs.length*(Fintype.card Y : ℝ)^Cs.length*
        (Fintype.card K : ℝ)*((2 : ℝ)^Cs.length*B^2) := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hnK,Real.sq_sqrt hn2]
    ring
  have hnonneg : 0 ≤ (Fintype.card Y : ℝ)^Cs.length*Real.sqrt (Fintype.card K)*B*
      Real.sqrt ((2 : ℝ)^Cs.length) := by positivity
  rw [← he] at hsqbound
  exact le_of_sq_le_sq hsqbound hnonneg

end PSDHighGirth.ProductSquareSmoothing

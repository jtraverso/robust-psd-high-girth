import PSDHighGirth.MatrixFourierSquares
import Mathlib.Analysis.Matrix.Order

namespace PSDHighGirth.MatrixSquareBounds

open Matrix BinaryPSDSplitting FiniteMatrixAverages GramPotential MatrixFourierSquares
open scoped BigOperators MatrixOrder

variable {R K J Q : Type*} [Fintype R] [Fintype K] [Fintype J] [Fintype Q]

lemma energy_eq_trace (U : Matrix R K ℝ) : energy U=Matrix.trace (Uᵀ*U) := by
  simp only [energy,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,pow_two]
  exact Finset.sum_comm

lemma energy_transpose (U : Matrix R K ℝ) : energy Uᵀ=energy U := Finset.sum_comm

lemma energy_mul_le (U : Matrix R J ℝ) (V : Matrix J K ℝ) :
    energy (U*V) ≤ energy U*energy V := by
  calc
    _ ≤ ∑ i : R, ∑ k : K, (∑ j : J, (U i j)^2)*(∑ j : J, (V j k)^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ∑ i : R, (∑ j : J, (U i j)^2)*(∑ k : K, ∑ j : J, (V j k)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = (∑ i : R, ∑ j : J, (U i j)^2)*(∑ k : K, ∑ j : J, (V j k)^2) := by
      rw [Finset.sum_mul]
    _ = energy U*energy V := by
      congr 1
      exact Finset.sum_comm

lemma gram_energy_le (U : Matrix R K ℝ) : energy (Uᵀ*U) ≤ (energy U)^2 := by
  simpa only [energy_transpose,pow_two] using energy_mul_le Uᵀ U

theorem exists_psd_square [DecidableEq K] (F : Matrix K K ℝ) (hF : F.PosSemidef) :
    ∃ G : Matrix K K ℝ, Gᵀ=G ∧ Gᵀ*G=F ∧ G*Gᵀ=F := by
  let G : Matrix K K ℝ := CFC.sqrt F
  have hG : G.PosSemidef := (CFC.sqrt_nonneg F).posSemidef
  have hs : Gᵀ=G := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hsq : G*G=F := CFC.sqrt_mul_sqrt_self F hF.nonneg
  exact ⟨G,hs,by rw [hs,hsq],by rw [hs,hsq]⟩

lemma psd_energy_le_trace_sq [DecidableEq K] (F : Matrix K K ℝ) (hF : F.PosSemidef) :
    energy F ≤ (Matrix.trace F)^2 := by
  obtain ⟨G,_,hG,_⟩ := exists_psd_square F hF
  have he : energy G=Matrix.trace F := by rw [energy_eq_trace,hG]
  have h := gram_energy_le G
  simpa only [hG,he] using h

lemma gram_trace_nonneg (U : Matrix R K ℝ) : 0 ≤ Matrix.trace (U*Uᵀ) := by
  rw [Matrix.trace_mul_comm,← energy_eq_trace]
  exact energy_nonneg U

lemma trace_sq_le_card_energy (F : Matrix K K ℝ) :
    (Matrix.trace F)^2 ≤ (Fintype.card K : ℝ)*energy F := by
  have hd : (∑ k : K, (F k k)^2) ≤ energy F := by
    apply Finset.sum_le_sum
    intro k _
    exact Finset.single_le_sum (fun j _ => sq_nonneg (F k j)) (Finset.mem_univ k)
  calc
    _ ≤ (Fintype.card K : ℝ)*∑ k : K, (F k k)^2 := by
      simpa only [Matrix.trace,Matrix.diag,Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => F k k))
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

/-- The number of columns bounds the trace of a Gram matrix, regardless of
the number of rows. No rank theorem is used in this estimate. -/
lemma gram_trace_sq_le_columns (U : Matrix R K ℝ) :
    (Matrix.trace (U*Uᵀ))^2 ≤ (Fintype.card K : ℝ)*energy (U*Uᵀ) := by
  classical
  rw [Matrix.trace_mul_comm,two_gram_energies]
  exact trace_sq_le_card_energy (Uᵀ*U)

theorem sum_gram_trace_sq_le (U : Q → Matrix R K ℝ) :
    (∑ q, Matrix.trace (U q*(U q)ᵀ))^2 ≤
      (Fintype.card Q : ℝ)*(Fintype.card K : ℝ)*∑ q, energy (U q*(U q)ᵀ) := by
  calc
    _ ≤ (Fintype.card Q : ℝ)*∑ q, (Matrix.trace (U q*(U q)ᵀ))^2 := by
      simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun q => Matrix.trace (U q*(U q)ᵀ)))
    _ ≤ (Fintype.card Q : ℝ)*∑ q, (Fintype.card K : ℝ)*energy (U q*(U q)ᵀ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun q _ => gram_trace_sq_le_columns (U q)
    _ = _ := by rw [← Finset.mul_sum]; ring

lemma weightedGram_trace {V P : Type*} [Fintype V] [Fintype P]
    (w : P → ℝ) (χ : P → V → ℝ) (H : V → Matrix R K ℝ) :
    Matrix.trace (weightedGram w χ H)=∑ p, w p*energy (coefficient χ H p) := by
  simp only [weightedGram,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_mul_comm _ (coefficient χ H _)ᵀ,← energy_eq_trace]

theorem weighted_mass_sq_le {V P : Type*} [Fintype V] [Fintype P]
    (w : Q → P → ℝ) (hw : ∀ q p, 0 ≤ w q p)
    (χ : P → V → ℝ) (H : Q → V → Matrix R K ℝ) :
    (∑ q, ∑ p, w q p*energy (coefficient χ (H q) p))^2 ≤
      (Fintype.card Q : ℝ)*(Fintype.card P : ℝ)*(Fintype.card K : ℝ)*
        ∑ q, energy (weightedGram (w q) χ (H q)) := by
  have h := sum_gram_trace_sq_le (fun q => weightedConcat (w q) χ (H q))
  have he (q : Q) : weightedConcat (w q) χ (H q)*(weightedConcat (w q) χ (H q))ᵀ =
      weightedGram (w q) χ (H q) := (weightedGram_eq_concat _ _ _ (hw q)).symm
  simpa only [he,weightedGram_trace,Fintype.card_prod,Nat.cast_mul,mul_assoc] using h

end PSDHighGirth.MatrixSquareBounds

import OAI.Combinatorics.MatchingPSD.PSDDuality
import OAI.Combinatorics.MatchingPSD.AffineSums

/-! Finite affine tests with one scalar block and no tight-row assumption. -/
namespace PSDHighGirth.AffineTests
open Matrix Finset
open scoped BigOperators
variable {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]

noncomputable def appendOne (X : Matrix R R ℝ) : Matrix (R ⊕ Unit) (R ⊕ Unit) ℝ :=
  Matrix.fromBlocks X 0 0 1

lemma appendOne_posSemidef {X : Matrix R R ℝ} (hX : X.PosSemidef) :
    (appendOne X).PosSemidef := by
  classical
  letI : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  simpa [appendOne] using
    (Matrix.PosDef.fromBlocks₂₂ X (0 : Matrix R Unit ℝ)
      (Matrix.PosDef.one : (1 : Matrix Unit Unit ℝ).PosDef)).2 (by simpa using hX)

lemma coefficient_sum_nonneg (X : I → Matrix R R ℝ) (c : I → ℝ)
    (h : (∑ i, c i • appendOne (X i)).PosSemidef) :
    0 ≤ ∑ i, c i := by
  have hd := h.diag_nonneg (i := Sum.inr ())
  simpa [appendOne, Matrix.sum_apply, Matrix.smul_apply] using hd

lemma original_sum_posSemidef (X : I → Matrix R R ℝ) (c : I → ℝ)
    (h : (∑ i, c i • appendOne (X i)).PosSemidef) :
    (∑ i, c i • X i).PosSemidef := by
  have hs := h.submatrix (Sum.inl : R → R ⊕ Unit)
  convert hs using 1
  ext i j
  simp [appendOne, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

lemma affine_evaluation_nonneg_of_pos
    (L : AffineSubspace ℝ (Matrix R R ℝ))
    (X : I → Matrix R R ℝ) (hXL : ∀ i, X i ∈ L)
    (f : Matrix R R ℝ →ᵃ[ℝ] ℝ)
    (hf : ∀ Y ∈ L, Y.PosSemidef → 0 ≤ f Y)
    (c : I → ℝ) (hc : (∑ i, c i • X i).PosSemidef)
    (hs : 0 < ∑ i, c i) :
    0 ≤ ∑ i, c i * f (X i) := by
  classical
  let w : I → ℝ := fun i => c i / (∑ j, c j)
  have hw : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hs.ne'
  have hmatrix :
      ∑ i, w i • X i = (∑ i, c i)⁻¹ • (∑ i, c i • X i) := by
    simp only [w, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  have hpos : (∑ i, w i • X i).PosSemidef := by
    rw [hmatrix]
    exact hc.smul (inv_nonneg.mpr hs.le)
  have hnonneg := hf _ (OAI.AffinePSD.affine_sum_mem L X hXL w hw) hpos
  rw [OAI.AffinePSD.affine_sum_apply f X w hw] at hnonneg
  have hvalue :
      ∑ i, w i • f (X i) =
        (∑ i, c i * f (X i)) / (∑ i, c i) := by
    simp only [w, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hvalue] at hnonneg
  have hh := (le_div_iff₀ hs).mp hnonneg
  simpa using hh

lemma affine_evaluation_nonneg_of_zero
    (L : AffineSubspace ℝ (Matrix R R ℝ))
    (X : I → Matrix R R ℝ) (hX : ∀ i, (X i).PosSemidef)
    (hXL : ∀ i, X i ∈ L)
    (f : Matrix R R ℝ →ᵃ[ℝ] ℝ)
    (hf : ∀ Y ∈ L, Y.PosSemidef → 0 ≤ f Y)
    (i₀ : I) (c : I → ℝ) (hc : (∑ i, c i • X i).PosSemidef)
    (hs0 : ∑ i, c i = 0) :
    0 ≤ ∑ i, c i * f (X i) := by
  classical
  let y : ℝ := ∑ i, c i * f (X i)
  change 0 ≤ y
  by_contra hy
  have hyneg : y < 0 := lt_of_not_ge hy
  have hf0 : 0 ≤ f (X i₀) := hf _ (hXL i₀) (hX i₀)
  let t : ℝ := (f (X i₀) + 1) / (-y)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  let w : I → ℝ := fun i => t * c i + if i = i₀ then 1 else 0
  have hw : ∑ i, w i = 1 := by
    simp [w, Finset.sum_add_distrib, ← Finset.mul_sum, hs0]
  have hmatrix : ∑ i, w i • X i = t • (∑ i, c i • X i) + X i₀ := by
    simp [w, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hpos : (∑ i, w i • X i).PosSemidef := by
    rw [hmatrix]
    exact (hc.smul ht.le).add (hX i₀)
  have hnonneg := hf _ (OAI.AffinePSD.affine_sum_mem L X hXL w hw) hpos
  rw [OAI.AffinePSD.affine_sum_apply f X w hw] at hnonneg
  have hvalue : ∑ i, w i • f (X i) = t * y + f (X i₀) := by
    simp [w, y, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hvalue] at hnonneg
  have htvalue : t * (-y) = f (X i₀) + 1 := by
    exact div_mul_cancel₀ _ (neg_ne_zero.mpr (ne_of_lt hyneg))
  nlinarith

/-- A valid affine test has a PSD row factor after one scalar augmentation.
There is no tight-row hypothesis and no imported rank assumption. -/
theorem affine_test_certificate
    (L : AffineSubspace ℝ (Matrix R R ℝ))
    (X : I → Matrix R R ℝ) (hX : ∀ i, (X i).PosSemidef)
    (hXL : ∀ i, X i ∈ L)
    (f : Matrix R R ℝ →ᵃ[ℝ] ℝ)
    (hf : ∀ Y ∈ L, Y.PosSemidef → 0 ≤ f Y)
    (i₀ : I) :
    ∃ A : Matrix (R ⊕ Unit) (R ⊕ Unit) ℝ,
      A.PosSemidef ∧ ∀ i, (A * appendOne (X i)).trace = f (X i) := by
  classical
  have heval :
      ∃ A : Matrix (R ⊕ Unit) (R ⊕ Unit) ℝ,
        A.PosSemidef ∧
          OAI.AffinePSD.evaluation (fun i => appendOne (X i)) A = fun i => f (X i) := by
    apply OAI.AffinePSD.exists_psd_evaluation
      (fun i => appendOne (X i)) (fun i => appendOne_posSemidef (hX i))
    intro c hc
    have hs := coefficient_sum_nonneg X c hc
    have hQ := original_sum_posSemidef X c hc
    by_cases hs0 : ∑ i, c i = 0
    · exact affine_evaluation_nonneg_of_zero L X hX hXL f hf i₀ c hQ hs0
    · exact affine_evaluation_nonneg_of_pos L X hXL f hf c hQ
        (lt_of_le_of_ne hs (Ne.symm hs0))
  obtain ⟨A, hA, he⟩ := heval
  exact ⟨A, hA, fun i => congrFun he i⟩

end PSDHighGirth.AffineTests

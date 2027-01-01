import PSDHighGirth.UpstreamImports

/-! Signed coset moment matrices: positivity follows from an explicit Gram factor. -/
namespace PSDHighGirth.ParityMomentMatrix
open Matrix
open scoped BigOperators

def signedBlocks {I C : Type*} [DecidableEq C] (label : I → C) (σ : I → ℝ) : Matrix I I ℝ :=
  fun i j => if label i = label j then σ i * σ j else 0

theorem labelled_sign_gram {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (label : I → C) (σ : I → ℝ) :
    (signedBlocks label σ).PosSemidef := by
  classical
  let B : Matrix C I ℝ := fun c i => if c = label i then σ i else 0
  have heq : B.conjTranspose * B = signedBlocks label σ := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ c, (if c = label i then σ i else 0) * (if c = label j then σ j else 0)) =
      if label i = label j then σ i * σ j else 0
    rw [Finset.sum_eq_single (label i)]
    · by_cases h : label i = label j <;> simp [h]
    · intro c _ hci
      simp [hci]
    · simp
  rw [← heq]
  exact Matrix.posSemidef_conjTranspose_mul_self B

theorem signed_coset_matrix_psd {I : Type*} [Fintype I]
    (R : I → I → Prop) (hR : Equivalence R) (M : Matrix I I ℝ)
    (hsym : ∀ i j, M i j = M j i)
    (hzero : ∀ i j, ¬ R i j → M i j = 0)
    (hunit : ∀ i j, R i j → M i j ^ 2 = 1)
    (hcycle : ∀ i j k, R i j → R j k → M i j * M j k * M k i = 1) :
    M.PosSemidef := by
  classical
  let sr : Setoid I := ⟨R, hR⟩
  let C := Quotient sr
  letI : Fintype C := Fintype.ofFinite C
  let label : I → C := fun i => Quotient.mk sr i
  let rep : I → I := fun i => Quotient.out (label i)
  let σ : I → ℝ := fun i => M i (rep i)
  have hrep (i : I) : R i (rep i) :=
    Quotient.exact (Quotient.out_eq (label i)).symm
  have heq : M = signedBlocks label σ := by
    ext i j
    change M i j = if label i = label j then σ i * σ j else 0
    by_cases hij : R i j
    · have hlabel : label i = label j := Quotient.sound hij
      have hreps : rep j = rep i := congrArg Quotient.out hlabel.symm
      have hjr : R j (rep i) := hreps ▸ hrep j
      have hc := hcycle i j (rep i) hij hjr
      rw [hsym (rep i) i] at hc
      simp only [if_pos hlabel]
      change M i j = M i (rep i) * M j (rep j)
      rw [hreps]
      calc
        M i j = M i j * 1 := by ring
        _ = M i j * (M i j * M j (rep i) * M i (rep i)) := by rw [hc]
        _ = M i j ^ 2 * M i (rep i) * M j (rep i) := by ring
        _ = M i (rep i) * M j (rep i) := by rw [hunit i j hij, one_mul]
    · have hlabel : label i ≠ label j := fun h => hij (Quotient.exact h)
      simp only [if_neg hlabel, hzero i j hij]
  rw [heq]
  exact labelled_sign_gram label σ

end PSDHighGirth.ParityMomentMatrix

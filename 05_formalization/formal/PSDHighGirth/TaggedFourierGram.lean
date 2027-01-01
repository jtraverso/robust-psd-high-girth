import PSDHighGirth.GramPotential
import PSDHighGirth.BlockFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PSDHighGirth.TaggedFourierGram

open Matrix BinaryPSDSplitting PSDSplitting FiniteMatrixAverages GramPotential
open scoped BigOperators

variable {X M Y R K : Type*} [Fintype X] [DecidableEq X] [Fintype M] [Fintype Y]
  [Fintype R] [Fintype K] [DecidableEq Y] [DecidableEq R] [DecidableEq K]

/-- Fourier coefficients of the tagged square-root channel, with arbitrary
old weighted columns. Every row keeps both the output tag and input label. -/
noncomputable def taggedFourier (π : M → Y → X → ℝ) (χ : Y → Y → ℝ)
    (U : X → Matrix R K ℝ) (m : M) (z : Y) : Matrix (Y × (X × R)) K ℝ :=
  fun row k => (Fintype.card Y : ℝ)⁻¹ * χ z row.1 *
    Real.sqrt (π m row.1 row.2.1) * U row.2.1 row.2.2 k

noncomputable def taggedGram (π : M → Y → X → ℝ) (χ : Y → Y → ℝ)
    (U : X → Matrix R K ℝ) (m : M) (z : Y) :
    Matrix (Y × (X × R)) (Y × (X × R)) ℝ :=
  taggedFourier π χ U m z * (taggedFourier π χ U m z)ᵀ

lemma taggedGram_posSemidef (π : M → Y → X → ℝ) (χ : Y → Y → ℝ)
    (U : X → Matrix R K ℝ) (m : M) (z : Y) :
    (taggedGram π χ U m z).PosSemidef := by
  simpa only [taggedGram,Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (taggedFourier π χ U m z)

lemma tagged_inner_gram (π : M → Y → X → ℝ) (χ : Y → Y → ℝ)
    (U : X → Matrix R K ℝ) (hπ : ∀ m y x, 0 ≤ π m y x)
    (m : M) (z z' : Y) :
    (taggedFourier π χ U m z)ᵀ * taggedFourier π χ U m z' =
      (Fintype.card Y : ℝ)⁻¹ •
        matrixMean (fun y => (χ z y*χ z' y) •
          weightedMatrix (π m y) (fun x => (U x)ᵀ*U x)) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,taggedFourier,
    Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul,matrixMean,
    weightedMatrix,mean,OAI.SquareRootDegree.average]
  calc
    _ = ∑ y : Y, ∑ x : X, ∑ r : R,
        (Fintype.card Y : ℝ)⁻¹ ^ 2 * (χ z y*χ z' y) *
          (π m y x * (U x r i*U x r j)) := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro r _
      have hs := Real.sq_sqrt (hπ m y x)
      calc
        _ = (Fintype.card Y : ℝ)⁻¹ ^ 2 * (χ z y*χ z' y) *
            ((Real.sqrt (π m y x))^2 * (U x r i*U x r j)) := by ring
        _ = _ := by rw [hs]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro r _
      ring

lemma tagged_overlap (π : M → Y → X → ℝ) (χ : Y → Y → ℝ)
    (U : X → Matrix R K ℝ) (hπ : ∀ m y x, 0 ≤ π m y x)
    (m : M) (z z' : Y) :
    Matrix.trace (taggedGram π χ U m z*taggedGram π χ U m z') =
      (Fintype.card Y : ℝ)⁻¹ ^ 2 *
        energy (matrixMean (fun y => (χ z y*χ z' y) •
          weightedMatrix (π m y) (fun x => (U x)ᵀ*U x))) := by
  classical
  rw [taggedGram,taggedGram,gram_overlap,tagged_inner_gram π χ U hπ,
    energy_smul]

theorem mean_tagged_energy_le [Nonempty Y]
    (π : M → Y → X → ℝ) (χ : Y → Y → ℝ) (U : X → Matrix R K ℝ)
    (hπ : ∀ m y x, 0 ≤ π m y x) (hmass : ∀ m y, ∑ x, π m y x=1)
    (hmarginal : ∀ y x, mean (fun m => π m y x)=(Fintype.card X : ℝ)⁻¹)
    (hunit : ∀ z y, (χ z y)^2=1) (z : Y) :
    mean (fun m => energy (taggedGram π χ U m z)) ≤
      mean (fun x => energy (U x*(U x)ᵀ))/(Fintype.card Y : ℝ)^2 := by
  classical
  have hsign (y : Y) : (χ z y*χ z y)^2=1 := by rw [mul_pow,hunit,one_mul]
  have h := mean_signed_energy_le (fun y => χ z y*χ z y)
    (fun y m => weightedMatrix (π m y) (fun x => (U x)ᵀ*U x)) hsign
    (fun y => mean_energy_weighted_le (fun m x => π m y x)
      (fun x => (U x)ᵀ*U x) (fun m x => hπ m y x)
      (fun m => hmass m y) (hmarginal y))
  have he (m : M) : energy (taggedGram π χ U m z)=
      (Fintype.card Y : ℝ)⁻¹ ^ 2 *
        energy (matrixMean (fun y => (χ z y*χ z y) •
          weightedMatrix (π m y) (fun x => (U x)ᵀ*U x))) := by
    unfold taggedGram
    rw [two_gram_energies,tagged_inner_gram π χ U hπ,energy_smul]
  simp_rw [he]
  rw [mean_const_mul]
  calc
    _ ≤ (Fintype.card Y : ℝ)⁻¹ ^ 2 * mean (fun x => energy ((U x)ᵀ*U x)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by simp only [← two_gram_energies,div_eq_mul_inv,inv_pow]; ring

theorem mean_tagged_overlap_le [Nonempty Y]
    (π : M → Y → X → ℝ) (χ : Y → Y → ℝ) (U : X → Matrix R K ℝ) (θ : ℝ)
    (hπ : ∀ m y x, 0 ≤ π m y x) (hunit : ∀ z y, (χ z y)^2=1)
    (horth : ∀ z z', z≠z' → mean (fun y => χ z y*χ z' y)=0)
    (hvariance : ∀ y, ∀ f : X → ℝ,
      mean (fun m => ((∑ x, π m y x*f x)-mean f)^2) ≤
        θ*mean (fun x => (f x)^2)) (z z' : Y) (hzz : z≠z') :
    mean (fun m => Matrix.trace (taggedGram π χ U m z*taggedGram π χ U m z')) ≤
      θ*mean (fun x => energy (U x*(U x)ᵀ))/(Fintype.card Y : ℝ)^2 := by
  classical
  have hsign (y : Y) : (χ z y*χ z' y)^2=1 := by rw [mul_pow,hunit,hunit,one_mul]
  have h := mean_channel_fourier_energy (fun y m x => π m y x)
    (fun y => χ z y*χ z' y) θ hsign (horth z z' hzz) hvariance
    (fun x => (U x)ᵀ*U x)
  simp_rw [tagged_overlap π χ U hπ]
  rw [mean_const_mul]
  calc
    _ ≤ (Fintype.card Y : ℝ)⁻¹ ^ 2 * (θ*mean (fun x => energy ((U x)ᵀ*U x))) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by simp only [← two_gram_energies,div_eq_mul_inv,inv_pow]; ring

/-- One actual tagged Fourier step, including construction of its projections
and the factor-two bound. Its inputs are only scalar channel hypotheses. -/
theorem exists_tagged_gram_split [Nonempty M] [Nonempty Y]
    (π : M → Y → X → ℝ) (χ : Y → Y → ℝ) (U : X → Matrix R K ℝ) (w θ : ℝ)
    (hθ : 0 ≤ θ) (hπ : ∀ m y x, 0 ≤ π m y x)
    (hmass : ∀ m y, ∑ x, π m y x=1)
    (hmarginal : ∀ y x, mean (fun m => π m y x)=(Fintype.card X : ℝ)⁻¹)
    (hunit : ∀ z y, (χ z y)^2=1)
    (horth : ∀ z z', z≠z' → mean (fun y => χ z y*χ z' y)=0)
    (hvariance : ∀ y, ∀ f : X → ℝ,
      mean (fun m => ((∑ x, π m y x*f x)-mean f)^2) ≤
        θ*mean (fun x => (f x)^2))
    (hparameter : (Fintype.card Y : ℝ)*w^2*(2 : ℝ)^(Fintype.card Y-1)*θ ≤ 1) :
    ∃ P : M → Y → Matrix (Y × (X × R)) (Y × (X × R)) ℝ,
      (∀ m z, IsOrthogonalProjection (P m z)) ∧ (∀ m, (∑ z, P m z)=1) ∧
      (∀ m z z', z≠z' → P m z*P m z'=0) ∧
      mean (fun m => ∑ s, energy (newGram (taggedGram π χ U m) (P m) w s)) ≤
        2*mean (fun x => energy (U x*(U x)ᵀ)) := by
  classical
  apply exists_mean_gram_split (taggedGram π χ U)
    (taggedGram_posSemidef π χ U) w θ _ hθ
    (OAI.SquareRootDegree.average_nonneg fun x => energy_nonneg _)
  · exact mean_tagged_energy_le π χ U hπ hmass hmarginal hunit
  · exact mean_tagged_overlap_le π χ U θ hπ hunit horth hvariance
  · exact hparameter

end PSDHighGirth.TaggedFourierGram

import PSDHighGirth.TaggedFourierGram
import Mathlib.Data.Fin.Tuple.Basic

namespace PSDHighGirth.MatrixFourierSquares

open Matrix BinaryPSDSplitting FiniteMatrixAverages GramPotential TaggedFourierGram
open scoped BigOperators

variable {V X M Y P R K : Type*} [Fintype V] [Fintype X] [Fintype M]
  [Fintype Y] [Fintype P] [Fintype R] [Fintype K]

noncomputable def coefficient (χ : P → V → ℝ) (H : V → Matrix R K ℝ)
    (p : P) : Matrix R K ℝ := matrixMean (fun v => χ p v • H v)

noncomputable def weightedConcat (w : P → ℝ) (χ : P → V → ℝ)
    (H : V → Matrix R K ℝ) : Matrix R (P × K) ℝ :=
  fun r pk => Real.sqrt (w pk.1)*coefficient χ H pk.1 r pk.2

noncomputable def weightedGram (w : P → ℝ) (χ : P → V → ℝ)
    (H : V → Matrix R K ℝ) : Matrix R R ℝ :=
  ∑ p, w p • (coefficient χ H p * (coefficient χ H p)ᵀ)

lemma weightedGram_eq_concat (w : P → ℝ) (χ : P → V → ℝ)
    (H : V → Matrix R K ℝ) (hw : ∀ p, 0 ≤ w p) :
    weightedGram w χ H = weightedConcat w χ H*(weightedConcat w χ H)ᵀ := by
  ext i j
  simp only [weightedGram,weightedConcat,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (Real.sqrt (w p))^2 * (coefficient χ H p i k*coefficient χ H p j k) := by
      rw [Real.sq_sqrt (hw p)]
    _ = _ := by ring

lemma mean_prod (f : V × Y → ℝ) :
    mean f=mean (fun v => mean (fun y => f (v,y))) := by
  simp only [mean,OAI.SquareRootDegree.average,Fintype.card_prod,Nat.cast_mul,
    _root_.mul_inv_rev,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma coefficient_left_mul (χ : P → V → ℝ)
    (H : V → Matrix R K ℝ) (A : Matrix X R ℝ) (p : P) :
    coefficient χ (fun v => A*H v) p=A*coefficient χ H p := by
  ext i j
  change mean (fun v => χ p v*(∑ r, A i r*H v r j)) =
    ∑ r, A i r*mean (fun v => χ p v*H v r j)
  simp only [Finset.mul_sum]
  rw [mean_sum]
  apply Finset.sum_congr rfl
  intro r _
  calc
    _ = mean (fun v => A i r*(χ p v*H v r j)) := by congr 1; funext v; ring
    _ = _ := mean_const_mul _ _

noncomputable def taggedStack [DecidableEq Y] (π : M → Y → X → ℝ)
    (H : X → V → Matrix R K ℝ) (m : M) (v : V × Y) :
    Matrix (Y × (X × R)) K ℝ :=
  fun row k => if row.1=v.2 then Real.sqrt (π m row.1 row.2.1)*H row.2.1 v.1 row.2.2 k else 0

lemma taggedStack_square [DecidableEq Y] (π : M → Y → X → ℝ)
    (H : X → V → Matrix R K ℝ) (hπ : ∀ m y x, 0 ≤ π m y x)
    (m : M) (v : V × Y) :
    (taggedStack π H m v)ᵀ*taggedStack π H m v =
      weightedMatrix (π m v.2) (fun x => (H x v.1)ᵀ*H x v.1) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,taggedStack,
    Fintype.sum_prod_type,weightedMatrix]
  calc
    _ = ∑ x : X, ∑ r : R,
        (Real.sqrt (π m v.2 x)*H x v.1 r i)*(Real.sqrt (π m v.2 x)*H x v.1 r j) := by
      rw [Finset.sum_eq_single v.2]
      · simp only [ite_true]
      · intro y _ hy
        simp [hy]
      · simp
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro r _
      calc
        _ = (Real.sqrt (π m v.2 x))^2*(H x v.1 r i*H x v.1 r j) := by ring
        _ = _ := by rw [Real.sq_sqrt (hπ m v.2 x)]

lemma projection_partition_square [DecidableEq R]
    (P : X → Matrix R R ℝ) (hP : ∀ x, IsOrthogonalProjection (P x))
    (hsum : ∑ x, P x=1) (H : Matrix R K ℝ) :
    (∑ x, (P x*H)ᵀ*(P x*H))=Hᵀ*H := by
  have he (x : X) : (P x*H)ᵀ*(P x*H)=Hᵀ*P x*H := by
    rw [Matrix.transpose_mul,(hP x).1]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (P x) (P x), (hP x).2]
  simp only [he,← Matrix.sum_mul,← Matrix.mul_sum,hsum,Matrix.mul_one]

lemma coefficient_taggedStack [DecidableEq Y]
    (π : M → Y → X → ℝ) (χ : P → V → ℝ) (ψ : Y → Y → ℝ)
    (H : X → V → Matrix R K ℝ) (m : M) (p : P) (z : Y)
    (row : Y × (X × R)) (k : K) :
    coefficient (fun q v => χ q.1 v.1*ψ q.2 v.2) (taggedStack π H m) (p,z) row k =
      (Fintype.card Y : ℝ)⁻¹*ψ z row.1*Real.sqrt (π m row.1 row.2.1)*
        coefficient χ (H row.2.1) p row.2.2 k := by
  change mean (fun v : V × Y => (χ p v.1*ψ z v.2)*
    (if row.1=v.2 then Real.sqrt (π m row.1 row.2.1)*H row.2.1 v.1 row.2.2 k else 0)) = _
  rw [mean_prod]
  have hy (v : V) : mean (fun y : Y => (χ p v*ψ z y)*
      (if row.1=y then Real.sqrt (π m row.1 row.2.1)*H row.2.1 v row.2.2 k else 0)) =
      (Fintype.card Y : ℝ)⁻¹*ψ z row.1*Real.sqrt (π m row.1 row.2.1)*
        (χ p v*H row.2.1 v row.2.2 k) := by
    simp only [mean,OAI.SquareRootDegree.average,mul_ite,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  simp_rw [hy]
  exact mean_const_mul _ _

lemma weightedGram_left_mul (w : P → ℝ) (χ : P → V → ℝ)
    (H : V → Matrix R K ℝ) (A : Matrix X R ℝ) :
    weightedGram w χ (fun v => A*H v)=A*weightedGram w χ H*Aᵀ := by
  simp only [weightedGram,coefficient_left_mul,Matrix.transpose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  simp only [Matrix.mul_assoc]

lemma weightedGram_product (w : P → ℝ) (v : Y → ℝ)
    (χ : P → V → ℝ) (ψ : Y → Y → ℝ) (H : V × Y → Matrix R K ℝ) :
    weightedGram (fun q : P × Y => w q.1*v q.2)
      (fun q y => χ q.1 y.1*ψ q.2 y.2) H =
      ∑ z, v z • weightedGram w (fun p y => χ p y.1*ψ z y.2) H := by
  simp only [weightedGram,Fintype.sum_prod_type,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_comm (w p) (v z)]
  rfl

lemma taggedGram_eq_weightedGram [DecidableEq Y]
    (π : M → Y → X → ℝ) (χ : P → V → ℝ) (ψ : Y → Y → ℝ)
    (H : X → V → Matrix R K ℝ) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    (m : M) (z : Y) :
    taggedGram π ψ (fun x => weightedConcat w χ (H x)) m z =
      weightedGram w (fun p v => χ p v.1*ψ z v.2) (taggedStack π H m) := by
  have he : taggedFourier π ψ (fun x => weightedConcat w χ (H x)) m z =
      weightedConcat w (fun p v => χ p v.1*ψ z v.2) (taggedStack π H m) := by
    ext row pk
    change (Fintype.card Y : ℝ)⁻¹*ψ z row.1*Real.sqrt (π m row.1 row.2.1)*
      (Real.sqrt (w pk.1)*coefficient χ (H row.2.1) pk.1 row.2.2 pk.2) =
      Real.sqrt (w pk.1)*coefficient (fun q v => χ q.1 v.1*ψ q.2 v.2)
        (taggedStack π H m) (pk.1,z) row pk.2
    rw [coefficient_taggedStack]
    ring
  rw [taggedGram,he,← weightedGram_eq_concat w _ _ hw]

/-- The next weighted Fourier Gram matrix is exactly the compression sum
used in the potential estimate. -/
theorem projected_weightedGram [DecidableEq Y]
    (π : M → Y → X → ℝ) (χ : P → V → ℝ) (ψ : Y → Y → ℝ)
    (H : X → V → Matrix R K ℝ) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    (A : Y → Matrix (Y × (X × R)) (Y × (X × R)) ℝ)
    (hA : ∀ s, (A s)ᵀ=A s) (m : M) (s : Y) (c : ℝ) :
    weightedGram (fun q : P × Y => w q.1*(if q.2=s then 1 else c))
      (fun q y => χ q.1 y.1*ψ q.2 y.2)
      (fun y => A s*taggedStack π H m y) =
      newGram (taggedGram π ψ (fun x => weightedConcat w χ (H x)) m) A c s := by
  rw [weightedGram_product w (fun z => if z=s then 1 else c) χ ψ
    (fun y => A s*taggedStack π H m y)]
  unfold newGram
  apply Finset.sum_congr rfl
  intro z _
  rw [weightedGram_left_mul,hA,← taggedGram_eq_weightedGram π χ ψ H w hw m z]

end PSDHighGirth.MatrixFourierSquares

import PSDHighGirth.PSDSplitting
import PSDHighGirth.FiniteMatrixAverages

namespace PSDHighGirth.GramPotential

open Matrix BinaryPSDSplitting PSDSplitting FiniteMatrixAverages
open scoped BigOperators

variable {R K Z : Type*} [Fintype R] [Fintype K] [Fintype Z]
  [DecidableEq R] [DecidableEq K] [DecidableEq Z]

lemma gram_overlap (V W : Matrix R K ℝ) :
    Matrix.trace ((V*Vᵀ)*(W*Wᵀ)) = energy (Vᵀ*W) := by
  change Matrix.trace ((V*Vᵀ)*(W*Wᵀ)) = frobeniusSq (Vᵀ*W)
  rw [frobeniusSq_eq_trace,Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _ = Matrix.trace ((V*Vᵀ)*W*Wᵀ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Wᵀ*(V*Vᵀ)*W) := Matrix.trace_mul_cycle _ _ _
    _ = _ := by simp only [Matrix.mul_assoc]

lemma two_gram_energies (V : Matrix R K ℝ) :
    energy (V*Vᵀ)=energy (Vᵀ*V) := by
  have hs : (V*Vᵀ)ᵀ=V*Vᵀ := by simp
  change frobeniusSq (V*Vᵀ)=energy (Vᵀ*V)
  rw [frobeniusSq_eq_trace,hs]
  exact gram_overlap V V

noncomputable def newGram (A P : Z → Matrix R R ℝ) (w : ℝ) (s : Z) : Matrix R R ℝ :=
  ∑ z, (if z=s then 1 else w) • (P s*A z*P s)

lemma weighted_compression_identity (A P : Z → Matrix R R ℝ) (w : ℝ) :
    (∑ s, ∑ z, (if z=s then 1 else w)^2*energy (P s*A z*P s)) =
      (∑ s, energy (P s*A s*P s)) + w^2*misplaced A P := by
  have ht (s z : Z) :
      (if z=s then 1 else w)^2*energy (P s*A z*P s) =
        (if z=s then energy (P s*A z*P s) else 0) +
          w^2*(if z=s then 0 else energy (P s*A z*P s)) := by
    by_cases h : z=s <;> simp [h]
  have hoff :
      (∑ s, ∑ z, if z=s then 0 else energy (P s*A z*P s)) = misplaced A P :=
    Finset.sum_comm
  calc
    _ = (∑ s, energy (P s*A s*P s)) +
        w^2*(∑ s, ∑ z, if z=s then 0 else energy (P s*A z*P s)) := by
      simp_rw [ht]
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
    _ = _ := by rw [hoff]

/-- The exact one-step weighted Gram estimate. Its constant depends on
the number of frequency labels, not the ambient matrix dimension. -/
theorem exists_gram_split [Nonempty Z] (A : Z → Matrix R R ℝ)
    (hA : ∀ z, (A z).PosSemidef) (w : ℝ) :
    ∃ P : Z → Matrix R R ℝ,
      (∀ z, IsOrthogonalProjection (P z)) ∧ (∑ z, P z)=1 ∧
      (∀ z z', z≠z' → P z*P z'=0) ∧
      (∑ s, energy (newGram A P w s)) ≤
        (Fintype.card Z : ℝ)*((∑ z, energy (A z)) +
          w^2*(2 : ℝ)^(Fintype.card Z-1)*overlap A) := by
  obtain ⟨P,hP,hsum,horth,hbound⟩ := exists_splitting_fintype A hA
  refine ⟨P,hP,hsum,horth,?_⟩
  have hdiag : (∑ s, energy (P s*A s*P s)) ≤ ∑ s, energy (A s) := by
    apply Finset.sum_le_sum
    intro s _
    exact frobeniusSq_compression_le (A s) (P s) (hP s)
  have hscaled := mul_le_mul_of_nonneg_left hbound (sq_nonneg w)
  calc
    _ ≤ ∑ s, (Fintype.card Z : ℝ) *
        (∑ z, (if z=s then 1 else w)^2*energy (P s*A z*P s)) := by
      apply Finset.sum_le_sum
      intro s _
      simpa only [newGram,energy_smul] using
        energy_sum_le (fun z => (if z=s then 1 else w) • (P s*A z*P s))
    _ = (Fintype.card Z : ℝ) *
        ((∑ s, energy (P s*A s*P s)) + w^2*misplaced A P) := by
      rw [← Finset.mul_sum,weighted_compression_identity]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h := add_le_add hdiag hscaled
      simpa only [mul_assoc] using h

/-- Averaged one-coordinate growth bound for the fourth-order Gram potential. -/
theorem exists_mean_gram_split {M : Type*} [Fintype M] [Nonempty M] [Nonempty Z]
    (A : M → Z → Matrix R R ℝ) (hA : ∀ m z, (A m z).PosSemidef)
    (w θ E : ℝ) (hθ : 0 ≤ θ) (hE : 0 ≤ E)
    (hdiag : ∀ z, mean (fun m => energy (A m z)) ≤ E/(Fintype.card Z : ℝ)^2)
    (hoff : ∀ z z', z≠z' →
      mean (fun m => Matrix.trace (A m z*A m z')) ≤ θ*E/(Fintype.card Z : ℝ)^2)
    (hparameter : (Fintype.card Z : ℝ)*w^2*(2 : ℝ)^(Fintype.card Z-1)*θ ≤ 1) :
    ∃ P : M → Z → Matrix R R ℝ,
      (∀ m z, IsOrthogonalProjection (P m z)) ∧ (∀ m, (∑ z, P m z)=1) ∧
      (∀ m z z', z≠z' → P m z*P m z'=0) ∧
      mean (fun m => ∑ s, energy (newGram (A m) (P m) w s)) ≤ 2*E := by
  classical
  choose P hP hsum horth hbound using fun m => exists_gram_split (A m) (hA m) w
  refine ⟨P,hP,hsum,horth,?_⟩
  let L : ℝ := Fintype.card Z
  let C : ℝ := (2 : ℝ)^(Fintype.card Z-1)
  have hL : 0 < L := by
    dsimp [L]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Z)
  have hLn : L≠0 := ne_of_gt hL
  have hC : 0 ≤ C := pow_nonneg (by norm_num) _
  have hD : mean (fun m => ∑ z, energy (A m z)) ≤ E/L := by
    rw [mean_sum]
    calc
      _ ≤ ∑ z : Z, E/L^2 := Finset.sum_le_sum fun z _ => hdiag z
      _ = E/L := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; change L*(E/L^2)=E/L; field_simp
  have hO : mean (fun m => overlap (A m)) ≤ θ*E := by
    change mean (fun m => ∑ z, ∑ z', if z=z' then 0 else Matrix.trace (A m z*A m z')) ≤ _
    rw [mean_sum]
    simp_rw [mean_sum]
    calc
      _ ≤ ∑ z : Z, ∑ z' : Z, θ*E/L^2 := by
        apply Finset.sum_le_sum
        intro z _
        apply Finset.sum_le_sum
        intro z' _
        by_cases he : z=z'
        · simp only [he,ite_true,mean,OAI.SquareRootDegree.average_zero]
          exact div_nonneg (mul_nonneg hθ hE) (sq_nonneg L)
        · simpa only [he,ite_false] using hoff z z' he
      _ = θ*E := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; change L*(L*(θ*E/L^2))=θ*E; field_simp
  calc
    _ ≤ mean (fun m => L*((∑ z, energy (A m z))+w^2*C*overlap (A m))) :=
      OAI.SquareRootDegree.average_mono hbound
    _ = L*(mean (fun m => ∑ z, energy (A m z))+w^2*C*mean (fun m => overlap (A m))) := by
      rw [mean_const_mul,mean_add,mean_const_mul]
    _ ≤ L*(E/L+w^2*C*(θ*E)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hD (mul_le_mul_of_nonneg_left hO (mul_nonneg (sq_nonneg w) hC))) hL.le
    _ = E+(L*w^2*C*θ)*E := by field_simp
    _ ≤ E+1*E := add_le_add le_rfl (mul_le_mul_of_nonneg_right hparameter hE)
    _ = 2*E := by ring

end PSDHighGirth.GramPotential

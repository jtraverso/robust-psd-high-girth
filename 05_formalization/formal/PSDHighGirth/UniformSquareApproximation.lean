import PSDHighGirth.QuantifiedSquareApproximation

namespace PSDHighGirth.UniformSquareApproximation

open Matrix BlockFourier FiniteMatrixAverages ProductCubeSmoothing
  MatrixSquareBounds CubeMatrixTruncation QuantifiedSquareApproximation
  ProductSquareSmoothing
open scoped BigOperators

variable {R J K : Type} [Fintype R] [Fintype J] [Fintype K] {t a : ℕ}

noncomputable def centeredTruncation (D : ℕ)
    (H : Cube t a → Cube t a → Matrix R K ℝ)
    (i : Cube t a × (R × K)) (y : Cube t a) : ℝ :=
  character i.1 y*truncateAt i.1 D (fun z => H i.1 z i.2.1 i.2.2) y

lemma centeredTruncation_degree (D : ℕ)
    (H : Cube t a → Cube t a → Matrix R K ℝ) (i : Cube t a × (R × K)) :
    DegreeAtMost D (centeredTruncation D H i) :=
  centered_truncate_degree i.1 D (fun z => H i.1 z i.2.1 i.2.2)

lemma uniform_error_of_tail (D : ℕ)
    (H : Cube t a → Cube t a → Matrix R K ℝ) (B δ : ℝ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (y : Cube t a)
    (hfull : ∑ q, energy (H q y) ≤ B) (htail : tailEnergy D H y ≤ B*δ^2) :
    |(∑ q, energy (H q y))-(∑ i, (centeredTruncation D H i y)^2)| ≤
      2*B*δ+B*δ^2 := by
  let f : Cube t a × (R × K) → ℝ := fun i => H i.1 y i.2.1 i.2.2
  let g : Cube t a × (R × K) → ℝ :=
    fun i => matrixTruncate i.1 D (H i.1) y i.2.1 i.2.2
  have hf : ∑ i, (f i)^2 ≤ B := by
    simpa only [f,Fintype.sum_prod_type,energy] using hfull
  have hg : ∑ i, (f i-g i)^2 ≤ B*δ^2 := by
    simpa only [f,g,Fintype.sum_prod_type,tailEnergy,energy,Matrix.sub_apply] using htail
  have h := scalar_square_difference_bound f g B δ hB hδ hf hg
  simpa only [f,g,Fintype.sum_prod_type,energy,centeredTruncation,
    centered_truncate_square,matrixTruncate] using h

theorem exists_chosen_low_degree_approximation (r B : ℝ)
    (hr0 : 0 ≤ r) (hB : 0 ≤ B) (hr : r ≤ (2 : ℝ)^t)
    (H : Cube t a → Cube t a → Matrix R J ℝ) (V : Matrix J K ℝ)
    (hV : energy V ≤ r)
    (hmass : fourierMass (smoothingWeight a) H ≤
      (alphabetSize a)^t*Real.sqrt r*B*Real.sqrt ((2 : ℝ)^t))
    (hfull : ∀ y, ∑ q, energy (H q y*V) ≤ B) :
    ∃ g : (Cube t a × (R × K)) → Cube t a → ℝ,
      (∀ i, DegreeAtMost (t/1000) (g i)) ∧
      (∀ y, |(∑ q, energy (H q y*V))-(∑ i, (g i y)^2)| ≤
        2*B*tailRatio a t+B*(tailRatio a t)^2) := by
  refine ⟨centeredTruncation (t/1000) (fun q y => H q y*V),
    centeredTruncation_degree _ _,?_⟩
  intro y
  exact uniform_error_of_tail (t/1000) (fun q y => H q y*V) B (tailRatio a t)
    hB (tailRatio_nonneg a t) y (hfull y)
    (chosen_tail_bound r B hr0 hB hr H V hV hmass y)

lemma energy_mul_eq_trace (H : Matrix R J ℝ) (V : Matrix J K ℝ) :
    energy (H*V)=Matrix.trace ((Hᵀ*H)*(V*Vᵀ)) := by
  rw [energy_eq_trace,Matrix.transpose_mul]
  calc
    _ = Matrix.trace (Vᵀ*((Hᵀ*H)*V)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (((Hᵀ*H)*V)*Vᵀ) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

lemma trace_from_squares {Q : Type*} [Fintype Q]
    (H : Q → Matrix R J ℝ) (F : Matrix J J ℝ) (V : Matrix J K ℝ)
    (W : Matrix J J ℝ) (hF : ∑ q, (H q)ᵀ*H q=F) (hV : V*Vᵀ=W) :
    Matrix.trace (F*W)=∑ q, energy (H q*V) := by
  rw [← hF,← hV,Matrix.sum_mul,Matrix.trace_sum]
  simp only [energy_mul_eq_trace]

theorem exists_pairing_approximation [DecidableEq K] (r B : ℝ)
    (hr0 : 0 ≤ r) (hB : 0 ≤ B) (hr : r ≤ (2 : ℝ)^t)
    (H : Cube t a → Cube t a → Matrix R K ℝ) (W : Matrix K K ℝ)
    (hW : W.PosSemidef) (htrace : Matrix.trace W ≤ r)
    (hmass : fourierMass (smoothingWeight a) H ≤
      (alphabetSize a)^t*Real.sqrt r*B*Real.sqrt ((2 : ℝ)^t))
    (hfull : ∀ y, Matrix.trace ((∑ q, (H q y)ᵀ*H q y)*W) ≤ B) :
    ∃ g : (Cube t a × (R × K)) → Cube t a → ℝ,
      (∀ i, DegreeAtMost (t/1000) (g i)) ∧
      (∀ y, |Matrix.trace ((∑ q, (H q y)ᵀ*H q y)*W)-(∑ i, (g i y)^2)| ≤
        2*B*tailRatio a t+B*(tailRatio a t)^2) := by
  obtain ⟨V,_,hleft,hright⟩ := exists_psd_square W hW
  have hV : energy V ≤ r := by rw [energy_eq_trace,hleft]; exact htrace
  have hid (y : Cube t a) :
      Matrix.trace ((∑ q, (H q y)ᵀ*H q y)*W)=∑ q, energy (H q y*V) :=
    trace_from_squares (fun q => H q y) _ V W rfl hright
  have hf : ∀ y, ∑ q, energy (H q y*V) ≤ B := by simpa only [hid] using hfull
  obtain ⟨g,hdegree,herror⟩ :=
    exists_chosen_low_degree_approximation r B hr0 hB hr H V hV hmass hf
  exact ⟨g,hdegree,by simpa only [hid] using herror⟩

/-- End-to-end analytic statement: the channels, PSD factors, and scalar trace
bounds construct a real column and low-degree squares with the explicit error.
There is no Fourier representation or potential bound among the inputs. -/
theorem exists_smoothed_pairing_approximation {θ : ℝ} [DecidableEq K]
    (hθ : 0 ≤ θ)
    (hparameter : (Fintype.card (Bits a) : ℝ)*(smoothingWeight a)^2*
      (2 : ℝ)^(Fintype.card (Bits a)-1)*θ ≤ 1)
    (Cs : List (Channel (Bits a) θ)) (F : Inputs Cs → Matrix K K ℝ)
    (W : Parameters Cs → Matrix K K ℝ)
    (hF : ∀ x, (F x).PosSemidef) (hW : ∀ m, (W m).PosSemidef)
    (B : ℝ) (hB : 0 ≤ B) (htraceF : ∀ x, Matrix.trace (F x) ≤ B)
    (htraceW : ∀ m, Matrix.trace (W m) ≤ (Fintype.card K : ℝ))
    (hr : (Fintype.card K : ℝ) ≤ (2 : ℝ)^Cs.length)
    (hfull : ∀ m y, Matrix.trace
      (productAverage Cs F m ((pointEquiv Cs).symm y)*W m) ≤ B) :
    ∃ m : Parameters Cs,
    ∃ g : (Cube Cs.length a × (Rows Cs K × K)) → Cube Cs.length a → ℝ,
      (∀ i, DegreeAtMost (Cs.length/1000) (g i)) ∧
      (∀ y, |Matrix.trace (productAverage Cs F m ((pointEquiv Cs).symm y)*W m)-
          (∑ i, (g i y)^2)| ≤
        2*B*tailRatio a Cs.length+B*(tailRatio a Cs.length)^2) := by
  classical
  obtain ⟨m,H,hsq,hmass⟩ := exists_cube_fourier_mass (smoothingWeight a)
    (smoothingWeight_nonneg a) hθ hparameter Cs F hF B hB htraceF
  have hf : ∀ y, Matrix.trace ((∑ q, (H q y)ᵀ*H q y)*W m) ≤ B := by
    simpa only [hsq] using hfull m
  obtain ⟨g,hdegree,herror⟩ := exists_pairing_approximation (Fintype.card K) B
    (Nat.cast_nonneg _) hB hr H (W m) (hW m) (htraceW m) hmass hf
  exact ⟨m,g,hdegree,by simpa only [hsq] using herror⟩

end PSDHighGirth.UniformSquareApproximation

import PSDHighGirth.ProductSequence
import PSDHighGirth.CubeCast
import PSDHighGirth.UniformSquareApproximation

namespace PSDHighGirth.ProductSquareSmoothing
open BlockFourier ProductCubeSmoothing UniformSquareApproximation QuantifiedSquareApproximation
open scoped BigOperators
variable {a t : ℕ} {θ : ℝ}

lemma sequencePoints_cubeCast (C : Fin t → Channel (Bits a) θ)
    (p : Points (channelList C)) :
    sequencePoints C p = cubeCast (channelList_length C) (pointEquiv (channelList C) p) := by
  funext i
  exact sequencePoints_apply C p i

lemma point_symm_cubeCast (C : Fin t → Channel (Bits a) θ) (y : Cube t a) :
    (pointEquiv (channelList C)).symm ((cubeCast (channelList_length C)).symm y) =
      (sequencePoints C).symm y := by
  apply (sequencePoints C).injective
  rw [sequencePoints_cubeCast, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

theorem exists_sequence_pairing_approximation {K : Type} [Fintype K] [DecidableEq K]
    (hθ : 0 ≤ θ)
    (hparameter : (Fintype.card (Bits a) : ℝ)*(smoothingWeight a)^2*
      (2 : ℝ)^(Fintype.card (Bits a)-1)*θ ≤ 1)
    (C : Fin t → Channel (Bits a) θ) (F : Inputs (channelList C) → Matrix K K ℝ)
    (W : Parameters (channelList C) → Matrix K K ℝ)
    (hF : ∀ x, (F x).PosSemidef) (hW : ∀ m, (W m).PosSemidef)
    (B : ℝ) (hB : 0 ≤ B) (htraceF : ∀ x, Matrix.trace (F x) ≤ B)
    (htraceW : ∀ m, Matrix.trace (W m) ≤ (Fintype.card K : ℝ))
    (hr : (Fintype.card K : ℝ) ≤ (2 : ℝ)^t)
    (hfull : ∀ m y, Matrix.trace
      (productAverage (channelList C) F m ((sequencePoints C).symm y)*W m) ≤ B) :
    ∃ m : Parameters (channelList C),
    ∃ g : (Cube (channelList C).length a × (Rows (channelList C) K × K)) → Cube t a → ℝ,
      (∀ i, DegreeAtMost (t/1000) (g i)) ∧
      (∀ y, |Matrix.trace (productAverage (channelList C) F m ((sequencePoints C).symm y)*W m)-
          (∑ i, (g i y)^2)| ≤ 2*B*tailRatio a t+B*(tailRatio a t)^2) := by
  have hr' : (Fintype.card K : ℝ) ≤ (2 : ℝ)^(channelList C).length := by
    simpa only [channelList_length] using hr
  have hf' : ∀ m y, Matrix.trace
      (productAverage (channelList C) F m ((pointEquiv (channelList C)).symm y)*W m) ≤ B := by
    intro m y
    have hp := point_symm_cubeCast C (cubeCast (channelList_length C) y)
    simp only [Equiv.symm_apply_apply] at hp
    rw [hp]
    exact hfull m _
  obtain ⟨m,g,hdegree,herror⟩ := exists_smoothed_pairing_approximation hθ hparameter
    (channelList C) F W hF hW B hB htraceF htraceW hr' hf'
  refine ⟨m, fun i y => g i ((cubeCast (channelList_length C)).symm y), ?_, ?_⟩
  · intro i
    apply (degree_cubeCast (channelList_length C) (g i)).mpr
    simpa only [channelList_length] using hdegree i
  · intro y
    simpa only [point_symm_cubeCast, channelList_length] using
      herror ((cubeCast (channelList_length C)).symm y)

end PSDHighGirth.ProductSquareSmoothing

import PSDHighGirth.InvolutionMatching
import OAI.Combinatorics.MatchingPSD.DeterminantNormalization

/-! Determinant normalization of factors of the actual shifted odd-cut matrix. -/
namespace PSDHighGirth.ShiftedMatching
open OAI.PerfectMatchingPSD

theorem shifted_factors_normalized {n r : ℕ} (hn : Even n) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hf : HasPSDFactors (shiftedSlack (n := n) ρ) r) :
    ∃ (A : OddCut n → Matrix (Fin r) (Fin r) ℝ)
      (B : PerfectMatching n → Matrix (Fin r) (Fin r) ℝ),
      (∀ U, (A U).PosSemidef) ∧ (∀ M, (B M).PosSemidef) ∧
      (∀ U M, shiftedSlack ρ U M = Matrix.trace (A U * B M)) ∧
      (∀ U, (A U).trace ≤ (n : ℝ) + 1) ∧
      (∀ M, (B M).trace ≤ (r : ℝ)) := by
  classical
  letI := InvolutionMatching.perfectMatching_nonempty hn
  obtain ⟨A, B, hA, hB, hab⟩ := hf
  obtain ⟨A', B', hA', hB', heq, hrow, hcol⟩ :=
    exists_normalized_factors A B hA hB (n : ℝ)
      (fun U M => (hab U M).symm ▸ shiftedSlack_le_vertices hρ U M)
  refine ⟨A', B', hA', hB', ?_, hrow, ?_⟩
  · intro U M
    exact (hab U M).trans (heq U M).symm
  · simpa only [Fintype.card_fin] using hcol

#print axioms shifted_factors_normalized
end PSDHighGirth.ShiftedMatching

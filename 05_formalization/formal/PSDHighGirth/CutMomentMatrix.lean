import PSDHighGirth.CutParity

/-! Moment positivity constructed from actual cuts and expansion. -/
namespace PSDHighGirth.CutParity
open scoped BigOperators symmDiff
variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]
  [DecidableEq V] [DecidableEq E]

theorem cut_coset_equivalence (u v : E → V) (F : I → Finset E) :
    Equivalence (fun i j => IsCut u v (F i ∆ F j)) := by
  constructor
  · intro i
    exact ⟨∅, by simp⟩
  · intro i j hij
    simpa only [symmDiff_comm] using hij
  · intro i j k hij hjk
    obtain ⟨S, hS⟩ := hij
    obtain ⟨T, hT⟩ := hjk
    refine ⟨S ∆ T, ?_⟩
    rw [cut_symmDiff, hS, hT]
    ext e
    simp only [Finset.mem_symmDiff]
    tauto

noncomputable def moment (u v : E → V) (σ : V → ℝ) (F : I → Finset E) (q : ℕ) :
    Matrix I I ℝ := by
  classical
  exact fun i j => if IsCut u v (F i ∆ F j) then
    sign σ (smallSide u v (F i ∆ F j) q) else 0

theorem cut_moment_posSemidef (u v : E → V) (hexp : Expands u v)
    (σ : V → ℝ) (hσ : ∀ x, σ x ^ 2 = 1)
    (F : I → Finset E) (h : ℕ) (hF : ∀ i, (F i).card ≤ h)
    (hsize : 6 * h < Fintype.card V) :
    (moment u v σ F (2 * h)).PosSemidef := by
  classical
  have hp (i j : I) : (F i ∆ F j).card ≤ 2 * h := by
    have h₁ := card_symmDiff_le (F i) (F j)
    have h₂ := hF i
    have h₃ := hF j
    omega
  let R : I → I → Prop := fun i j => IsCut u v (F i ∆ F j)
  have hR : Equivalence R := cut_coset_equivalence u v F
  apply ParityMomentMatrix.signed_coset_matrix_psd R hR
  · intro i j
    simp only [moment, symmDiff_comm]
  · intro i j hij
    change ¬ IsCut u v (F i ∆ F j) at hij
    simp only [moment, if_neg hij]
  · intro i j hij
    change IsCut u v (F i ∆ F j) at hij
    simp only [moment, if_pos hij]
    exact sign_sq σ hσ _
  · intro i j k hij hjk
    have hki : R k i := hR.symm (hR.trans hij hjk)
    change IsCut u v (F i ∆ F j) at hij
    change IsCut u v (F j ∆ F k) at hjk
    change IsCut u v (F k ∆ F i) at hki
    let S₁ := smallSide u v (F i ∆ F j) (2 * h)
    let S₂ := smallSide u v (F j ∆ F k) (2 * h)
    let S₃ := smallSide u v (F k ∆ F i) (2 * h)
    have hs₁ : cut u v S₁ = F i ∆ F j ∧ S₁.card ≤ 2 * h :=
      smallSide_spec u v hexp _ hij (hp i j)
    have hs₂ : cut u v S₂ = F j ∆ F k ∧ S₂.card ≤ 2 * h :=
      smallSide_spec u v hexp _ hjk (hp j k)
    have hs₃ : cut u v S₃ = F k ∆ F i ∧ S₃.card ≤ 2 * h :=
      smallSide_spec u v hexp _ hki (hp k i)
    have hc : cut u v ((S₁ ∆ S₂) ∆ S₃) = ∅ := by
      rw [cut_symmDiff, cut_symmDiff, hs₁.1, hs₂.1, hs₃.1]
      ext e
      by_cases hi : e ∈ F i <;> by_cases hj : e ∈ F j <;> by_cases hk : e ∈ F k <;>
        simp [Finset.mem_symmDiff, hi, hj, hk]
    have hsmall : ((S₁ ∆ S₂) ∆ S₃).card < Fintype.card V := by
      have h₁ := card_symmDiff_le S₁ S₂
      have h₂ := card_symmDiff_le (S₁ ∆ S₂) S₃
      omega
    have he := empty_cut_of_small u v hexp _ hc hsmall
    have hsign : sign σ S₁ * sign σ S₂ * sign σ S₃ = 1 := by
      rw [← sign_symmDiff σ hσ, ← sign_symmDiff σ hσ, he, sign_empty]
    simpa only [moment, if_pos hij, if_pos hjk, if_pos hki] using hsign

end PSDHighGirth.CutParity

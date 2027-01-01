import PSDHighGirth.FourierFunctional

/-! A concrete low-block-degree functional built from small sides of cuts. -/
namespace PSDHighGirth.ParityFunctional
open BlockFourier IncidenceFourier FourierFunctional
open scoped BigOperators symmDiff
variable {t a : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

noncomputable def weight (u v : E → Fin t) (inc : Fin t × Fin a → E)
    (σ : Fin t → ℝ) (D : ℕ) (p : Cube t a) : ℝ := by
  classical
  exact if blockDegree p ≤ 2 * D ∧ CutParity.IsCut u v (edgeImage inc p) then
    CutParity.sign σ (CutParity.smallSide u v (edgeImage inc p) (2 * (a * D))) else 0

noncomputable def parityFunctional (u v : E → Fin t) (inc : Fin t × Fin a → E)
    (σ : Fin t → ℝ) (D : ℕ) : (Cube t a → ℝ) →ₗ[ℝ] ℝ :=
  functional (weight u v inc σ D)

lemma weight_abs_le (u v : E → Fin t) (inc : Fin t × Fin a → E)
    (σ : Fin t → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) (D : ℕ) (p : Cube t a) :
    |weight u v inc σ D p| ≤ 1 := by
  classical
  unfold weight
  split_ifs
  · have h := CutParity.sign_sq σ hσ (CutParity.smallSide u v (edgeImage inc p) (2 * (a * D)))
    nlinarith [sq_abs (CutParity.sign σ (CutParity.smallSide u v (edgeImage inc p) (2 * (a * D)))),
      abs_nonneg (CutParity.sign σ (CutParity.smallSide u v (edgeImage inc p) (2 * (a * D))))]
  · norm_num

theorem parityFunctional_bound (u v : E → Fin t) (inc : Fin t × Fin a → E)
    (σ : Fin t → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) (D : ℕ)
    (f : Cube t a → ℝ) {B : ℝ} (hf : ∀ y, |f y| ≤ B) :
    |parityFunctional u v inc σ D f| ≤ ((2 ^ a) ^ t : ℕ) * B :=
  functional_abs_le _ (weight_abs_le u v inc σ hσ D) f hf

theorem parityFunctional_square_nonneg (u v : E → Fin t) (hexp : CutParity.Expands u v)
    (inc : Fin t × Fin a → E) (σ : Fin t → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (D : ℕ) (hsize : 6 * (a * D) < t)
    (f : Cube t a → ℝ) (hf : DegreeAtMost D f) :
    0 ≤ parityFunctional u v inc σ D (fun y => (f y)^2) := by
  classical
  let J := {p : Cube t a // blockDegree p ≤ D}
  let F : J → Finset E := fun p => edgeImage inc p.1
  have hF (p : J) : (F p).card ≤ a * D :=
    (edgeImage_card_le inc p.1).trans (Nat.mul_le_mul_left a p.2)
  have hm := CutParity.cut_moment_posSemidef u v hexp σ hσ F (a * D) hF
    (by simpa using hsize)
  have heq : momentOf (weight u v inc σ D) (fun p : J => p.1) =
      CutParity.moment u v σ F (2 * (a * D)) := by
    ext p q
    have hd : blockDegree (BlockFourier.xor p.1 q.1) ≤ 2 * D := by
      have hh := blockDegree_xor_le p.1 q.1
      have hp := p.2
      have hq := q.2
      omega
    simp only [momentOf, weight, hd, true_and, edgeImage_xor, CutParity.moment, F]
  exact nonneg_low_degree_square _ D (heq.symm ▸ hm) f hf

theorem parityFunctional_character_of_cut (u v : E → Fin t) (hexp : CutParity.Expands u v)
    (inc : Fin t × Fin a → E) (σ : Fin t → ℝ) (D : ℕ) (hsize : 6 * (a * D) < t)
    (p : Cube t a) (hd : blockDegree p ≤ 2 * D) (S : Finset (Fin t))
    (hcut : CutParity.cut u v S = edgeImage inc p) (hS : S.card ≤ 2 * (a * D)) :
    parityFunctional u v inc σ D (character p) = CutParity.sign σ S := by
  classical
  have hF : (edgeImage inc p).card ≤ 2 * (a * D) := by
    have hh := (edgeImage_card_le inc p).trans (Nat.mul_le_mul_left a hd)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
  have hc : CutParity.IsCut u v (edgeImage inc p) := ⟨S, hcut⟩
  have hs := CutParity.smallSide_spec u v hexp _ hc hF
  have heq : CutParity.smallSide u v (edgeImage inc p) (2 * (a * D)) = S := by
    apply CutParity.equal_small_sides u v hexp _ S (hs.1.trans hcut.symm)
    simp only [Fintype.card_fin]
    omega
  change functional (weight u v inc σ D) (character p) = _
  rw [functional_character]
  simp only [weight, hd, hc, and_self, ite_true, heq]

theorem parityFunctional_one (u v : E → Fin t) (hexp : CutParity.Expands u v)
    (inc : Fin t × Fin a → E) (σ : Fin t → ℝ) (D : ℕ) (hsize : 6 * (a * D) < t) :
    parityFunctional u v inc σ D (fun _ => 1) = 1 := by
  have hchar : (fun _ : Cube t a => (1 : ℝ)) = character (fun _ _ => false) := by
    funext y
    simp [character]
  rw [hchar]
  have h := parityFunctional_character_of_cut u v hexp inc σ D hsize
    (fun _ _ => false) (by simp [blockDegree]) ∅
    (by simp [edgeImage_false]) (by simp)
  simpa using h

theorem parityFunctional_signed_character (u v : E → Fin t) (hexp : CutParity.Expands u v)
    (inc : Fin t × Fin a → E) (σ : Fin t → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (D : ℕ) (hsize : 6 * (a * D) < t)
    (p : Cube t a) (hd : blockDegree p ≤ 2 * D) (S : Finset (Fin t))
    (hcut : CutParity.cut u v S = edgeImage inc p) (hS : S.card ≤ 2 * (a * D)) :
    parityFunctional u v inc σ D (fun y => CutParity.sign σ S * character p y) = 1 := by
  change parityFunctional u v inc σ D (CutParity.sign σ S • character p) = 1
  rw [map_smul, parityFunctional_character_of_cut u v hexp inc σ D hsize p hd S hcut hS]
  simpa only [smul_eq_mul, ← pow_two] using CutParity.sign_sq σ hσ S

end PSDHighGirth.ParityFunctional

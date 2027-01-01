import PSDHighGirth.IncidenceFourier

/-! Linear functionals specified on the actual Boolean Fourier basis. -/
namespace PSDHighGirth.FourierFunctional
open BlockFourier
open scoped BigOperators
variable {t a : ℕ}

lemma fourierCoeff_add (f g : Cube t a → ℝ) (p : Cube t a) :
    fourierCoeff (f + g) p = fourierCoeff f p + fourierCoeff g p := by
  unfold fourierCoeff
  simp only [Pi.add_apply, add_mul, OAI.SquareRootDegree.average_add]

noncomputable def functional (w : Cube t a → ℝ) : (Cube t a → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ p, fourierCoeff f p * w p
  map_add' f g := by simp [fourierCoeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    change (∑ p, fourierCoeff (fun y => c * f y) p * w p) = _
    simp only [fourierCoeff_const_mul, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

@[simp] lemma functional_character (w : Cube t a → ℝ) (p : Cube t a) :
    functional w (character p) = w p := by
  classical
  simp [functional, fourierCoeff_character]

lemma fourierCoeff_abs_le (f : Cube t a → ℝ) {B : ℝ} (hf : ∀ y, |f y| ≤ B)
    (p : Cube t a) : |fourierCoeff f p| ≤ B := by
  have h (y : Cube t a) : |f y * character p y| ≤ B := by
    simpa only [abs_mul, character_abs, mul_one] using hf y
  change |OAI.SquareRootDegree.average (fun y => f y * character p y)| ≤ B
  apply abs_le.mpr
  constructor
  · have hh := OAI.SquareRootDegree.average_mono (fun y => (abs_le.mp (h y)).1)
    simpa only [OAI.SquareRootDegree.average_const] using hh
  · have hh := OAI.SquareRootDegree.average_mono (fun y => (abs_le.mp (h y)).2)
    simpa only [OAI.SquareRootDegree.average_const] using hh

theorem functional_abs_le (w : Cube t a → ℝ) (hw : ∀ p, |w p| ≤ 1)
    (f : Cube t a → ℝ) {B : ℝ} (hf : ∀ y, |f y| ≤ B) :
    |functional w f| ≤ ((2 ^ a) ^ t : ℕ) * B := by
  change |∑ p, fourierCoeff f p * w p| ≤ _
  calc
    _ ≤ ∑ p, |fourierCoeff f p * w p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Cube t a, B := by
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hw p) (abs_nonneg _)).trans
        (by simpa using fourierCoeff_abs_le f hf p)
    _ = _ := by simp [card_cube]

noncomputable def momentOf {I : Type*} (w : Cube t a → ℝ) (p : I → Cube t a) :
    Matrix I I ℝ := fun i j => w (BlockFourier.xor (p i) (p j))

lemma square_character_sum {I : Type*} [Fintype I] (w : Cube t a → ℝ)
    (p : I → Cube t a) (c : I → ℝ) :
    functional w (fun y => (∑ i, c i * character (p i) y)^2) =
      ∑ i, ∑ j, c i * c j * w (BlockFourier.xor (p i) (p j)) := by
  have heq : (fun y => (∑ i, c i * character (p i) y)^2) =
      ∑ i, ∑ j, (c i * c j) • character (BlockFourier.xor (p i) (p j)) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [character_xor]
    ring
  rw [heq]
  simp only [map_sum, map_smul, smul_eq_mul, functional_character]

theorem nonneg_square_character_sum {I : Type*} [Fintype I]
    (w : Cube t a → ℝ) (p : I → Cube t a) (hM : (momentOf w p).PosSemidef)
    (c : I → ℝ) : 0 ≤ functional w (fun y => (∑ i, c i * character (p i) y)^2) := by
  rw [square_character_sum]
  have h := hM.dotProduct_mulVec_nonneg c
  simpa only [dotProduct, Matrix.mulVec, momentOf, Pi.star_apply, star_trivial,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h

lemma low_degree_expansion {D : ℕ} (f : Cube t a → ℝ) (hf : DegreeAtMost D f)
    (y : Cube t a) :
    f y = ∑ p : {p : Cube t a // blockDegree p ≤ D}, fourierCoeff f p.1 * character p.1 y := by
  classical
  rw [fourier_inversion f y]
  calc
    _ = ∑ p ∈ Finset.univ.filter (fun p : Cube t a => blockDegree p ≤ D),
        fourierCoeff f p * character p y := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp
      have hnot : ¬ blockDegree p ≤ D := by simpa only [Finset.mem_filter, Finset.mem_univ,
        true_and] using hp
      rw [hf p (Nat.lt_of_not_ge hnot), zero_mul]
    _ = _ := Finset.sum_subtype _ (by intro p; simp) _

theorem nonneg_low_degree_square (w : Cube t a → ℝ) (D : ℕ)
    (hM : (momentOf w (fun p : {p : Cube t a // blockDegree p ≤ D} => p.1)).PosSemidef)
    (f : Cube t a → ℝ) (hf : DegreeAtMost D f) :
    0 ≤ functional w (fun y => (f y)^2) := by
  have heq : (fun y => (f y)^2) = fun y =>
      (∑ p : {p : Cube t a // blockDegree p ≤ D}, fourierCoeff f p.1 * character p.1 y)^2 := by
    funext y
    rw [low_degree_expansion f hf y]
  rw [heq]
  exact nonneg_square_character_sum w _ hM (fun p => fourierCoeff f p.1)

end PSDHighGirth.FourierFunctional

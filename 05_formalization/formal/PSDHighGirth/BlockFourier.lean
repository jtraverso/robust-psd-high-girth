import OAI.Combinatorics.BooleanFunctions.Walsh
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-! Finite Boolean Fourier analysis with degree measured in vertex blocks. -/

namespace PSDHighGirth.BlockFourier

open scoped BigOperators

abbrev Cube (t a : ℕ) := Fin t → Fin a → Bool
noncomputable abbrev average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  OAI.SquareRootDegree.average f

def flattenEquiv (t a : ℕ) : Cube t a ≃ ((Fin t × Fin a) → Bool) where
  toFun y := fun z => y z.1 z.2
  invFun y := fun i j => y (i,j)
  left_inv _ := rfl
  right_inv _ := rfl

def bitSetEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    (α → Bool) ≃ Finset α where
  toFun p := Finset.univ.filter (fun i => p i=true)
  invFun s := fun i => decide (i∈s)
  left_inv p := by
    funext i
    cases hi : p i <;> simp [hi]
  right_inv s := by
    ext i
    simp

def frequencyEquiv (t a : ℕ) : Cube t a ≃ Finset (Fin t × Fin a) :=
  (flattenEquiv t a).trans (bitSetEquiv (Fin t × Fin a))

noncomputable def character {t a : ℕ} (p y : Cube t a) : ℝ :=
  ∏ i, ∏ j, if p i j then OAI.SquareRootDegree.sign (y i j) else 1

noncomputable def fourierCoeff {t a : ℕ} (f : Cube t a → ℝ) (p : Cube t a) : ℝ :=
  average (fun y => f y * character p y)

def blockDegree {t a : ℕ} (p : Cube t a) : ℕ :=
  (Finset.univ.filter (fun i => ∃ j, p i j=true)).card

def xor {t a : ℕ} (p q : Cube t a) : Cube t a :=
  fun i j => Bool.xor (p i j) (q i j)

def distance {t a : ℕ} (p q : Cube t a) : ℕ := blockDegree (xor p q)

def DegreeAtMost {t a : ℕ} (D : ℕ) (f : Cube t a → ℝ) : Prop :=
  ∀ p, D < blockDegree p → fourierCoeff f p=0

lemma card_cube (t a : ℕ) : Fintype.card (Cube t a)=(2^a)^t := by
  simp [Cube,Fintype.card_fun]

lemma character_eq_walsh {t a : ℕ} (p y : Cube t a) :
    character p y = OAI.SquareRootDegree.character (frequencyEquiv t a p)
      (flattenEquiv t a y) := by
  classical
  dsimp [character,OAI.SquareRootDegree.character,frequencyEquiv,bitSetEquiv,flattenEquiv]
  rw [Finset.prod_filter]
  exact (Fintype.prod_prod_type (fun z : Fin t × Fin a =>
    if p z.1 z.2 then OAI.SquareRootDegree.sign (y z.1 z.2) else (1 : ℝ))).symm

lemma character_sq {t a : ℕ} (p y : Cube t a) : character p y ^ 2=1 := by
  rw [character_eq_walsh]
  exact OAI.SquareRootDegree.character_sq _ _

lemma character_symm {t a : ℕ} (p y : Cube t a) : character p y=character y p := by
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  cases hp : p i j <;> cases hy : y i j <;> simp [hp,hy,OAI.SquareRootDegree.sign]

lemma character_xor {t a : ℕ} (p q y : Cube t a) :
    character (xor p q) y = character p y * character q y := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases hp : p i j <;> cases hq : q i j <;> cases hy : y i j <;>
    simp [xor,hp,hq,hy,OAI.SquareRootDegree.sign]

lemma fourierCoeff_eq_walsh {t a : ℕ} (f : Cube t a → ℝ) (p : Cube t a) :
    fourierCoeff f p = OAI.SquareRootDegree.fourierCoeff
      (fun y => f ((flattenEquiv t a).symm y)) (frequencyEquiv t a p) := by
  classical
  letI : DecidableEq (Fin t × Fin a) := Classical.decEq _
  unfold fourierCoeff OAI.SquareRootDegree.fourierCoeff
  simpa only [character_eq_walsh,(flattenEquiv t a).symm_apply_apply] using
    OAI.SquareRootDegree.average_equiv (flattenEquiv t a)
      (fun y => f ((flattenEquiv t a).symm y) *
        OAI.SquareRootDegree.character (frequencyEquiv t a p) y)

theorem fourier_inversion {t a : ℕ} (f : Cube t a → ℝ) (y : Cube t a) :
    f y = ∑ p, fourierCoeff f p * character p y := by
  classical
  calc
    f y = ∑ s : Finset (Fin t × Fin a),
        OAI.SquareRootDegree.fourierCoeff (fun z => f ((flattenEquiv t a).symm z)) s *
          OAI.SquareRootDegree.character s (flattenEquiv t a y) := by
      simpa only [(flattenEquiv t a).symm_apply_apply] using
        OAI.SquareRootDegree.fourier_inversion
          (fun z => f ((flattenEquiv t a).symm z)) (flattenEquiv t a y)
    _ = ∑ p, OAI.SquareRootDegree.fourierCoeff
        (fun z => f ((flattenEquiv t a).symm z)) (frequencyEquiv t a p) *
          OAI.SquareRootDegree.character (frequencyEquiv t a p) (flattenEquiv t a y) :=
      ((frequencyEquiv t a).sum_comp _).symm
    _ = _ := by simp only [fourierCoeff_eq_walsh,character_eq_walsh]

lemma character_kernel {t a : ℕ} (x y : Cube t a) :
    (∑ p, character p x * character p y) =
      if x=y then (Fintype.card (Cube t a) : ℝ) else 0 := by
  classical
  letI : DecidableEq (Fin t × Fin a) := Classical.decEq _
  calc
    _ = ∑ s : Finset (Fin t × Fin a),
        OAI.SquareRootDegree.character s (flattenEquiv t a x) *
          OAI.SquareRootDegree.character s (flattenEquiv t a y) := by
      simp only [character_eq_walsh]
      exact (frequencyEquiv t a).sum_comp
        (fun s => OAI.SquareRootDegree.character s (flattenEquiv t a x) *
          OAI.SquareRootDegree.character s (flattenEquiv t a y))
    _ = if flattenEquiv t a x=flattenEquiv t a y then
        (Fintype.card ((Fin t × Fin a) → Bool) : ℝ) else 0 :=
      OAI.SquareRootDegree.character_kernel _ _
    _ = _ := by
      rw [← Fintype.card_congr (flattenEquiv t a)]
      simp only [(flattenEquiv t a).injective.eq_iff]

lemma average_character_mul {t a : ℕ} (p q : Cube t a) :
    average (fun y => character p y * character q y) = if p=q then 1 else 0 := by
  have hn : (Fintype.card (Cube t a) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (∑ y, character p y * character q y) =
      if p=q then (Fintype.card (Cube t a) : ℝ) else 0 := by
    calc
      _ = ∑ y, character y p * character y q := by
        apply Finset.sum_congr rfl
        intro y _
        rw [character_symm p y,character_symm q y]
      _ = _ := character_kernel p q
  change (Fintype.card (Cube t a) : ℝ)⁻¹ *
    (∑ y, character p y * character q y) = _
  rw [hs]
  by_cases hpq : p=q <;> simp [hpq,hn]

lemma character_abs {t a : ℕ} (p y : Cube t a) : |character p y|=1 := by
  have h := character_sq p y
  nlinarith [sq_abs (character p y),abs_nonneg (character p y)]

lemma fourierCoeff_character {t a : ℕ} (p q : Cube t a) :
    fourierCoeff (character q) p = if q=p then 1 else 0 :=
  average_character_mul q p

lemma fourierCoeff_zero {t a : ℕ} (p : Cube t a) :
    fourierCoeff (fun _ => 0) p=0 := by
  simp [fourierCoeff,average,OAI.SquareRootDegree.average]

lemma fourierCoeff_const_mul {t a : ℕ} (c : ℝ) (f : Cube t a → ℝ) (p : Cube t a) :
    fourierCoeff (fun y => c*f y) p=c*fourierCoeff f p := by
  unfold fourierCoeff
  simp only [mul_assoc,OAI.SquareRootDegree.average_const_mul]

lemma fourierCoeff_sum {t a : ℕ} {κ : Type*} [Fintype κ]
    (f : κ → Cube t a → ℝ) (p : Cube t a) :
    fourierCoeff (fun y => ∑ i, f i y) p=∑ i, fourierCoeff (f i) p := by
  unfold fourierCoeff
  simp only [Finset.sum_mul,OAI.SquareRootDegree.average_sum]

lemma fourierCoeff_mul_character {t a : ℕ} (f : Cube t a → ℝ) (q p : Cube t a) :
    fourierCoeff (fun y => character q y*f y) p=fourierCoeff f (xor q p) := by
  unfold fourierCoeff
  congr 1
  funext y
  rw [character_xor]
  ring

lemma xor_self_cancel {t a : ℕ} (q p : Cube t a) : xor q (xor q p)=p := by
  funext i j
  cases hq : q i j <;> cases hp : p i j <;> simp [xor,hq,hp]

lemma average_sq_eq_sum_fourier_sq {t a : ℕ} (f : Cube t a → ℝ) :
    average (fun y => (f y)^2)=∑ p, (fourierCoeff f p)^2 := by
  have he (y : Cube t a) :
      (f y)^2=∑ p, fourierCoeff f p*(f y*character p y) := by
    calc
      _ = f y*(∑ p, fourierCoeff f p*character p y) := by
        rw [← fourier_inversion f y]
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
  calc
    _ = average (fun y => ∑ p, fourierCoeff f p*(f y*character p y)) :=
      congrArg average (funext he)
    _ = ∑ p, average (fun y => fourierCoeff f p*(f y*character p y)) :=
      OAI.SquareRootDegree.average_sum _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      change OAI.SquareRootDegree.average
        (fun y => fourierCoeff f p*(f y*character p y)) = _
      rw [OAI.SquareRootDegree.average_const_mul]
      change fourierCoeff f p*fourierCoeff f p=(fourierCoeff f p)^2
      ring

noncomputable def truncateAt {t a : ℕ} (q : Cube t a) (D : ℕ)
    (f : Cube t a → ℝ) (y : Cube t a) : ℝ :=
  ∑ p, if distance q p ≤ D then fourierCoeff f p*character p y else 0

lemma fourierCoeff_truncateAt {t a : ℕ} (q : Cube t a) (D : ℕ)
    (f : Cube t a → ℝ) (s : Cube t a) :
    fourierCoeff (truncateAt q D f) s =
      if distance q s ≤ D then fourierCoeff f s else 0 := by
  classical
  unfold truncateAt
  rw [fourierCoeff_sum]
  have ht (p : Cube t a) :
      fourierCoeff (fun y => if distance q p ≤ D then fourierCoeff f p*character p y else 0) s =
        if p=s then (if distance q s ≤ D then fourierCoeff f s else 0) else 0 := by
    by_cases hps : p=s
    · subst p
      by_cases hd : distance q s ≤ D <;>
        simp [hd,fourierCoeff_const_mul,fourierCoeff_character,fourierCoeff_zero]
    · by_cases hd : distance q p ≤ D <;>
        simp [hd,hps,fourierCoeff_const_mul,fourierCoeff_character,fourierCoeff_zero]
  simp_rw [ht]
  simp

theorem centered_truncate_degree {t a : ℕ} (q : Cube t a) (D : ℕ)
    (f : Cube t a → ℝ) :
    DegreeAtMost D (fun y => character q y*truncateAt q D f y) := by
  intro p hp
  rw [fourierCoeff_mul_character,fourierCoeff_truncateAt]
  have hd : distance q (xor q p)=blockDegree p := by
    rw [distance,xor_self_cancel]
  simp [hd,not_le.mpr hp]

lemma centered_truncate_square {t a : ℕ} (q : Cube t a) (D : ℕ)
    (f : Cube t a → ℝ) (y : Cube t a) :
    (character q y*truncateAt q D f y)^2=(truncateAt q D f y)^2 := by
  rw [mul_pow,character_sq,one_mul]

end PSDHighGirth.BlockFourier

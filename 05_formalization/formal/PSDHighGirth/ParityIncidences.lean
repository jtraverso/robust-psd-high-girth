import PSDHighGirth.IncidenceSystem
import PSDHighGirth.CellMatchings

/-! Actual incidence bits with prescribed vertex parity and their edge characters. -/
namespace PSDHighGirth.IncidenceSystem
open BlockFourier IncidenceFourier
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {t a : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

abbrev bitSign := OAI.SquareRootDegree.sign

noncomputable def completedSign (b : Fin t → Bool) (y : Cube t a)
    (i : Fin t) (j : Fin (a+1)) : ℝ :=
  Fin.lastCases (bitSign (b i) * ∏ k, bitSign (y i k)) (fun k => bitSign (y i k)) j

noncomputable def completedBits (b : Fin t → Bool) (y : Cube t a) : Cube t (a+1) :=
  fun i j => decide (completedSign b y i j = -1)

@[simp] lemma bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign, OAI.SquareRootDegree.sign]

@[simp] lemma completedSign_free (b : Fin t → Bool) (y : Cube t a) (i : Fin t) (j : Fin a) :
    completedSign b y i j.castSucc = bitSign (y i j) := by simp [completedSign]

@[simp] lemma completedSign_last (b : Fin t → Bool) (y : Cube t a) (i : Fin t) :
    completedSign b y i (Fin.last a) = bitSign (b i) * ∏ j, bitSign (y i j) := by
  simp [completedSign]

lemma completedSign_sq (b : Fin t → Bool) (y : Cube t a) (i : Fin t) (j : Fin (a+1)) :
    completedSign b y i j ^ 2 = 1 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [completedSign_last, mul_pow, ← Finset.prod_pow]
    simp only [bitSign_sq, Finset.prod_const_one, mul_one]
  · simp

@[simp] lemma sign_completedBits (b : Fin t → Bool) (y : Cube t a) (i : Fin t) (j : Fin (a+1)) :
    bitSign (completedBits b y i j) = completedSign b y i j := by
  have hs := completedSign_sq b y i j
  by_cases h : completedSign b y i j = -1
  · simp [completedBits, h, bitSign, OAI.SquareRootDegree.sign]
  · have he : completedSign b y i j = 1 := (sq_eq_one_iff.mp hs).resolve_right h
    norm_num [completedBits, he, bitSign, OAI.SquareRootDegree.sign]

@[simp] lemma completedBits_free (b : Fin t → Bool) (y : Cube t a) (i : Fin t) (j : Fin a) :
    completedBits b y i j.castSucc = y i j := by
  cases hy : y i j <;> norm_num [completedBits, completedSign_free, hy, bitSign, OAI.SquareRootDegree.sign]

lemma completedSign_product (b : Fin t → Bool) (y : Cube t a) (i : Fin t) :
    (∏ j, completedSign b y i j) = bitSign (b i) := by
  rw [Fin.prod_univ_castSucc]
  simp only [completedSign_free, completedSign_last]
  have hs : (∏ j, bitSign (y i j)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    simp only [bitSign_sq, Finset.prod_const_one]
  calc
    _ = bitSign (b i) * (∏ j, bitSign (y i j)) ^ 2 := by ring
    _ = _ := by rw [hs, mul_one]

noncomputable def fullCharacter (b : Fin t → Bool) (q : Cube t (a+1)) (y : Cube t a) : ℝ :=
  ∏ i, ∏ j, if q i j then completedSign b y i j else 1

lemma free_character_factor (q : Cube t (a+1)) (y : Cube t a) (i : Fin t) :
    (∏ j, if freePattern q i j then bitSign (y i j) else 1) =
      (∏ j, if q i j.castSucc then bitSign (y i j) else 1) *
        (if q i (Fin.last a) then ∏ j, bitSign (y i j) else 1) := by
  cases hl : q i (Fin.last a)
  · simp [freePattern, hl]
  · simp only [hl, ite_true]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    cases hq : q i j.castSucc <;> cases hy : y i j <;>
      simp [freePattern, hl, hq, hy, bitSign, OAI.SquareRootDegree.sign]

theorem fullCharacter_eq (b : Fin t → Bool) (q : Cube t (a+1)) (y : Cube t a) :
    fullCharacter b q y = CutParity.sign (fun i => bitSign (b i)) (lastSet q) *
      character (freePattern q) y := by
  unfold fullCharacter character CutParity.sign lastSet
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_castSucc, free_character_factor]
  simp only [completedSign_free, completedSign_last]
  cases hl : q i (Fin.last a) <;> simp only [hl, Bool.false_eq_true,
    ite_false, ite_true, one_mul, mul_one] <;> ring

end PSDHighGirth.IncidenceSystem

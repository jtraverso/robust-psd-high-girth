import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PSDHighGirth.Expanders
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev PermMaps (A B : Finset α) := {π : Equiv.Perm α // ∀ x ∈ A, π x ∈ B}
abbrev Completion {A B : Finset α} (f : A ↪ B) :=
  {π : Equiv.Perm α // ∀ x : A, π x = (f x).val}

def restriction {A B : Finset α} (π : PermMaps A B) : A ↪ B where
  toFun x := ⟨π.val x, π.property x x.property⟩
  inj' _x _y h := Subtype.ext (π.val.injective (congrArg Subtype.val h))

/-- Decompose a constrained permutation into its partial injection and its completion. -/
def permMapsEquiv (A B : Finset α) : PermMaps A B ≃ Σ f : A ↪ B, Completion f where
  toFun π := ⟨restriction π, ⟨π.val, fun _ => rfl⟩⟩
  invFun p := ⟨p.2.val, by
    intro x hx
    have he := p.2.property ⟨x,hx⟩
    rw [he]
    exact (p.1 ⟨x,hx⟩).property⟩
  left_inv π := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨f, π, hπ⟩
    apply Sigma.ext
    · ext x
      exact hπ x
    · apply (Subtype.heq_iff_coe_eq (fun σ => by
        change (∀ x : A, σ x = π x) ↔ (∀ x : A, σ x = (f x).val)
        simp only [hπ])).mpr
      rfl

/-- Fixing any injective partial map leaves exactly `(N-|A|)!` completions. -/
theorem completion_card {A B : Finset α} (f : A ↪ B) :
    Fintype.card (Completion f) = (Fintype.card α - A.card).factorial := by
  classical
  let g : A → α := fun x => (f x).val
  have hg : Function.Injective g := by
    intro x y h
    exact f.injective (Subtype.ext h)
  let T : Set α := Set.range g
  let e₀ : (A : Set α) ≃ T := Equiv.ofInjective g hg
  have hT : Fintype.card T = A.card := by
    rw [Fintype.card_congr e₀.symm]
    exact Fintype.card_coe A
  have hAc : Fintype.card (A : Set α) = A.card := Fintype.card_coe A
  have hA : Fintype.card ((A : Set α)ᶜ : Set α) = Fintype.card α - A.card := by
    rw [Fintype.card_compl_set, hAc]
  have hTc : Fintype.card (Tᶜ : Set α) = Fintype.card α - A.card := by
    rw [Fintype.card_compl_set, hT]
  let e₁ : ((A : Set α)ᶜ : Set α) ≃ (Tᶜ : Set α) := Fintype.equivOfCardEq (hA.trans hTc.symm)
  have he : Completion f ≃ (((A : Set α)ᶜ : Set α) ≃ (Tᶜ : Set α)) := Equiv.Set.compl e₀
  rw [Fintype.card_congr he, Fintype.card_equiv e₁, hA]

/-- Exact finite count for sampling the images of a set without replacement. -/
theorem permMaps_card (A B : Finset α) :
    Fintype.card (PermMaps A B) =
      B.card.descFactorial A.card * (Fintype.card α - A.card).factorial := by
  classical
  rw [Fintype.card_congr (permMapsEquiv A B), Fintype.card_sigma]
  simp only [completion_card, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]

def allPermMapsEquiv {ι : Type*} (A : ι → Finset α) (B : Finset α) :
    {π : ι → Equiv.Perm α // ∀ j, ∀ x ∈ A j, π j x ∈ B} ≃
      ((j : ι) → PermMaps (A j) B) where
  toFun π j := ⟨π.val j, π.property j⟩
  invFun f := ⟨fun j => (f j).val, fun j => (f j).property⟩
  left_inv π := Subtype.ext rfl
  right_inv f := by funext j; rfl

theorem allPermMaps_card {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Finset α) (B : Finset α) :
    Fintype.card {π : ι → Equiv.Perm α // ∀ j, ∀ x ∈ A j, π j x ∈ B} =
      ∏ j, B.card.descFactorial (A j).card * (Fintype.card α - (A j).card).factorial := by
  classical
  rw [Fintype.card_congr (allPermMapsEquiv A B), Fintype.card_pi]
  exact Finset.prod_congr rfl (fun j _ => permMaps_card (A j) B)

#print axioms completion_card
#print axioms permMaps_card

end PSDHighGirth.Expanders

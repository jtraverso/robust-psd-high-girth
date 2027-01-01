import PSDHighGirth.Selectors.CoreMatching
import Mathlib.Data.Finset.Prod

namespace PSDHighGirth.Selectors
open InvolutionMatching

/-- The whole-selector vertex set associated with a base cut. -/
def selectorUnion {n t : ℕ} (S : Finset (Fin n)) : Finset (CoreVertex n t) :=
  S.product Finset.univ

@[simp] theorem mem_selectorUnion {n t : ℕ} (S : Finset (Fin n)) (x : CoreVertex n t) :
    x ∈ selectorUnion S ↔ x.1 ∈ S := by simp [selectorUnion]

 theorem selectorUnion_card {n t : ℕ} (S : Finset (Fin n)) :
    (selectorUnion (t:=t) S).card = S.card * (2*t*(n-2)+1) := by
  simp only [selectorUnion, Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  unfold lastIndex
  ring

 theorem selectorUnion_odd {n t : ℕ} (S : Finset (Fin n)) (hS : Odd S.card) :
    Odd (selectorUnion (t:=t) S).card := by
  rw [selectorUnion_card]
  apply hS.mul
  exact ⟨t*(n-2), by ring⟩

/-- Crossing a whole-selector cut occurs exactly at the unique selected external port. -/
 theorem core_boundary_iff {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n))
    (S : Finset (Fin n)) (x : CoreVertex n t) :
    (x ∈ selectorUnion S ∧ (corePairing hn P).partner x ∉ selectorUnion S) ↔
      x.1 ∈ S ∧ P.partner x.1 ∉ S ∧ x.2.val = 2 * selectedPort (t:=t) P x.1 := by
  rw [mem_selectorUnion, mem_selectorUnion, corePairing_first]
  by_cases hx : x.2.val = 2 * selectedPort (t:=t) P x.1 <;> simp [hx]

/-- The matching boundary is in bijection with the base matching boundary. -/
def coreBoundaryEquiv {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) (S : Finset (Fin n)) :
    {x : CoreVertex n t // x ∈ selectorUnion S ∧ (corePairing hn P).partner x ∉ selectorUnion S} ≃
      {u : Fin n // u ∈ S ∧ P.partner u ∉ S} where
  toFun x := ⟨x.val.1, ((core_boundary_iff hn P S x.val).mp x.property).1,
    ((core_boundary_iff hn P S x.val).mp x.property).2.1⟩
  invFun u := ⟨selectedVertex hn P u.val,
    (core_boundary_iff hn P S _).mpr ⟨u.property.1, u.property.2, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact ((core_boundary_iff hn P S x.val).mp x.property).2.2.symm
  right_inv u := Subtype.ext rfl

 theorem core_boundary_card {n t : ℕ} (hn : 2 ≤ n) (P : Pairing (Fin n)) (S : Finset (Fin n)) :
    Fintype.card {x : CoreVertex n t //
      x ∈ selectorUnion S ∧ (corePairing hn P).partner x ∉ selectorUnion S} =
      Fintype.card {u : Fin n // u ∈ S ∧ P.partner u ∉ S} :=
  Fintype.card_congr (coreBoundaryEquiv hn P S)

#print axioms selectorUnion_card
#print axioms selectorUnion_odd
#print axioms core_boundary_iff
#print axioms coreBoundaryEquiv
#print axioms core_boundary_card

end PSDHighGirth.Selectors

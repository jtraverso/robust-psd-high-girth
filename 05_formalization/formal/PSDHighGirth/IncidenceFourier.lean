import PSDHighGirth.BlockFourier
import PSDHighGirth.CutMomentMatrix
import Mathlib.Data.ZMod.Basic

/-! The concrete parity image of selected free incidences. -/
namespace PSDHighGirth.IncidenceFourier
open BlockFourier
open scoped BigOperators symmDiff
variable {t a : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

lemma bit_xor (b c : Bool) : bit (Bool.xor b c) = bit b + bit c := by
  cases b <;> cases c <;> decide

lemma add_ne_zero_iff (x y : ZMod 2) :
    x + y ≠ 0 ↔ (x ≠ 0 ∧ y = 0) ∨ (x = 0 ∧ y ≠ 0) := by
  have hf : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hf x with rfl | rfl <;> rcases hf y with rfl | rfl <;> decide

def edgeParity (inc : Fin t × Fin a → E) (p : Cube t a) (e : E) : ZMod 2 :=
  ∑ i, ∑ j, if inc (i, j) = e then bit (p i j) else 0

def edgeImage (inc : Fin t × Fin a → E) (p : Cube t a) : Finset E :=
  Finset.univ.filter fun e => edgeParity inc p e ≠ 0

@[simp] lemma mem_edgeImage (inc : Fin t × Fin a → E) (p : Cube t a) (e : E) :
    e ∈ edgeImage inc p ↔ edgeParity inc p e ≠ 0 := by simp [edgeImage]

lemma edgeParity_xor (inc : Fin t × Fin a → E) (p q : Cube t a) (e : E) :
    edgeParity inc (BlockFourier.xor p q) e = edgeParity inc p e + edgeParity inc q e := by
  simp only [edgeParity, BlockFourier.xor, bit_xor]
  simp only [ite_add_zero, Finset.sum_add_distrib]

theorem edgeImage_xor (inc : Fin t × Fin a → E) (p q : Cube t a) :
    edgeImage inc (BlockFourier.xor p q) = edgeImage inc p ∆ edgeImage inc q := by
  ext e
  simp only [mem_edgeImage, edgeParity_xor, add_ne_zero_iff, Finset.mem_symmDiff, not_not]
  tauto

lemma mem_frequency (p : Cube t a) (z : Fin t × Fin a) :
    z ∈ frequencyEquiv t a p ↔ p z.1 z.2 = true := by
  simp [frequencyEquiv, flattenEquiv, bitSetEquiv]

lemma edgeImage_subset_image (inc : Fin t × Fin a → E) (p : Cube t a) :
    edgeImage inc p ⊆ (frequencyEquiv t a p).image inc := by
  intro e he
  by_contra hnot
  apply (mem_edgeImage inc p e).mp he
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hinc : inc (i, j) = e
  · have hp : p i j = false := by
      cases hc : p i j
      · rfl
      · exact False.elim (hnot (Finset.mem_image.mpr ⟨(i,j), (mem_frequency p _).mpr hc, hinc⟩))
    simp [hinc, hp, bit]
  · simp [hinc]

lemma frequency_card_le (p : Cube t a) :
    (frequencyEquiv t a p).card ≤ a * blockDegree p := by
  let S : Finset (Fin t) := Finset.univ.filter fun i => ∃ j, p i j = true
  have hs : frequencyEquiv t a p ⊆ S ×ˢ Finset.univ := by
    intro z hz
    have h := (mem_frequency p z).mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z.2, h⟩⟩,
      Finset.mem_univ _⟩
  have hc := Finset.card_le_card hs
  simpa [Finset.card_product, S, blockDegree, mul_comm] using hc

theorem edgeImage_card_le (inc : Fin t × Fin a → E) (p : Cube t a) :
    (edgeImage inc p).card ≤ a * blockDegree p :=
  (Finset.card_le_card (edgeImage_subset_image inc p)).trans
    ((Finset.card_image_le).trans (frequency_card_le p))

lemma blockDegree_xor_le (p q : Cube t a) :
    blockDegree (BlockFourier.xor p q) ≤ blockDegree p + blockDegree q := by
  let S (p : Cube t a) := Finset.univ.filter fun i => ∃ j, p i j = true
  have hs : S (BlockFourier.xor p q) ⊆ S p ∪ S q := by
    intro i hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    by_cases hp : p i j = true
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hp⟩⟩)
    · have hq : q i j = true := by
        cases hp' : p i j <;> cases hq' : q i j <;> simp_all [BlockFourier.xor]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hq⟩⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le (S p) (S q))

lemma edgeImage_false (inc : Fin t × Fin a → E) :
    edgeImage inc (fun _ _ => false) = ∅ := by
  ext e
  simp [edgeImage, edgeParity, bit]

end PSDHighGirth.IncidenceFourier

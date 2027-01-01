import PSDHighGirth.LocalChannels
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod
import Lean.Elab.Tactic.Omega

namespace PSDHighGirth.LocalChannels

open scoped BigOperators
open FiniteMatrixAverages

lemma slice_nonempty {V : Type*} [Fintype V] {w : ℕ} (hw : w ≤ Fintype.card V) :
    Nonempty (Slice V w) := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset V)) (by simpa using hw)
  exact ⟨⟨s, hs⟩⟩

lemma card_slice (V : Type*) [Fintype V] (w : ℕ) :
    Fintype.card (Slice V w) = (Fintype.card V).choose w := by
  classical
  let e : Slice V w ≃ {s // s ∈ (Finset.univ : Finset V).powersetCard w} :=
    Equiv.subtypeEquivRight (by intro s; simp)
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

abbrev CellVertex (d h : ℕ) := Fin d ⊕ (Fin h × Bool)

def terminalSet {d : ℕ} (y : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter (fun i => y i = true)

def weight {d : ℕ} (y : Fin d → Bool) : ℕ := (terminalSet y).card

lemma weight_le {d : ℕ} (y : Fin d → Bool) : weight y ≤ d := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin d)

def templateSet {d h g : ℕ} (y : Fin d → Bool) (z : Slice (Fin h) g) :
    Finset (CellVertex d h) :=
  (terminalSet y).disjSum (z.1 ×ˢ Finset.univ)

lemma templateSet_card {d h g : ℕ} (y : Fin d → Bool) (z : Slice (Fin h) g) :
    (templateSet y z).card = weight y + 2*g := by
  simp only [templateSet, Finset.card_disjSum, Finset.card_product, Finset.card_univ,
    Fintype.card_bool, z.2, weight, mul_comm g 2]

def templateCut {d h g w : ℕ} (y : Fin d → Bool) (hw : weight y + 2*g = w)
    (z : Slice (Fin h) g) : Slice (CellVertex d h) w :=
  ⟨templateSet y z, (templateSet_card y z).trans hw⟩

@[simp] lemma template_terminal {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y + 2*g = w) (z : Slice (Fin h) g) (i : Fin d) :
    Sum.inl i ∈ (templateCut y hw z).1 ↔ y i = true := by
  simp [templateCut, templateSet, terminalSet]

@[simp] lemma template_internal {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y + 2*g = w) (z : Slice (Fin h) g) (i : Fin h) (b : Bool) :
    Sum.inr (i,b) ∈ (templateCut y hw z).1 ↔ i ∈ z.1 := by
  simp [templateCut, templateSet]

lemma templateCut_injective {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y + 2*g = w) : Function.Injective (templateCut (h := h) y hw) := by
  intro z z' he
  apply Subtype.ext
  ext i
  have h := congrArg (fun a : Slice (CellVertex d h) w => Sum.inr (i,false) ∈ a.1) he
  exact Iff.of_eq (by simpa only [template_internal] using h)

noncomputable def channel {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y + 2*g = w) (σ : Equiv.Perm (CellVertex d h))
    (a : Slice (CellVertex d h) w) : ℝ :=
  orbitWeight (templateCut y hw) σ a

theorem channel_nonneg {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y + 2*g = w) (σ : Equiv.Perm (CellVertex d h))
    (a : Slice (CellVertex d h) w) : 0 ≤ channel y hw σ a :=
  orbitWeight_nonneg _ _ _

theorem channel_mass {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y + 2*g = w) (hg : g ≤ h) (σ : Equiv.Perm (CellVertex d h)) :
    ∑ a, channel y hw σ a = 1 := by
  letI := slice_nonempty (V := Fin h) (by simpa using hg)
  exact orbitWeight_mass _ _

theorem channel_marginal {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y + 2*g = w) (hg : g ≤ h) (a : Slice (CellVertex d h) w) :
    mean (fun σ : Equiv.Perm (CellVertex d h) => channel y hw σ a) =
      (Fintype.card (Slice (CellVertex d h) w) : ℝ)⁻¹ := by
  letI := slice_nonempty (V := Fin h) (by simpa using hg)
  exact orbitWeight_marginal _ _

lemma orbitWeight_support {V Z : Type*} [Fintype V] [DecidableEq V] [Fintype Z]
    {w : ℕ} (A : Z → Slice V w) (σ : Equiv.Perm V) (a : Slice V w)
    (ha : orbitWeight A σ a ≠ 0) : ∃ z, act σ (A z) = a := by
  classical
  by_contra h
  push_neg at h
  apply ha
  simp [orbitWeight, h, mean, OAI.SquareRootDegree.average]

theorem channel_support {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y + 2*g = w) (σ : Equiv.Perm (CellVertex d h))
    (a : Slice (CellVertex d h) w) (ha : channel y hw σ a ≠ 0) :
    (∀ i, σ (Sum.inl i) ∈ a.1 ↔ y i = true) ∧
    (∀ i, σ (Sum.inr (i,false)) ∈ a.1 ↔ σ (Sum.inr (i,true)) ∈ a.1) := by
  obtain ⟨z, rfl⟩ := orbitWeight_support (templateCut y hw) σ a ha
  constructor
  · intro i
    simp
  · intro i
    simp

/-- An infinite sequence of even cell sizes is sufficient for the main theorem.
Using `4*r+100` makes the two possible slice weights especially simple. -/
def cellWeight (r : ℕ) (b : Bool) : ℕ := 2*r+50+(if b then 1 else 0)

def pairCount {d : ℕ} (r : ℕ) (b : Bool) (y : Fin d → Bool) : ℕ :=
  (cellWeight r b - weight y)/2

lemma local_parameters (r : ℕ) (hr : 50 ≤ r) (b : Bool) (y : Fin 100 → Bool)
    (hy : weight y % 2 = if b then 1 else 0) :
    weight y + 2*pairCount r b y = cellWeight r b ∧ pairCount r b y ≤ 2*r := by
  have hs := weight_le y
  unfold pairCount cellWeight
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

lemma cellWeight_parity (r : ℕ) (b : Bool) :
    cellWeight r b % 2 = if b then 1 else 0 := by
  unfold cellWeight
  cases b <;> simp <;> omega

#print axioms channel_marginal
#print axioms channel_support
#print axioms local_parameters

end PSDHighGirth.LocalChannels

import PSDHighGirth.Graph.PartialMatching
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Lean.Elab.Tactic.Omega

namespace PSDHighGirth.Graph.PartialMatching

universe u
variable {V : Type u} [DecidableEq V]
attribute [local instance] Classical.propDecidable

def imageFinset (M : PartialMatching V) (T : Finset V) : Finset V :=
  T.filterMap M.mate (fun _x _y _z hx hy => M.mate_injective hx hy)

omit [DecidableEq V] in
@[simp] theorem mem_imageFinset (M : PartialMatching V) (T : Finset V) (y : V) :
    y ∈ M.imageFinset T ↔ ∃ x ∈ T, M.mate x = some y := by
  simp [imageFinset]

theorem imageFinset_card_le (M : PartialMatching V) (T : Finset V) :
    (M.imageFinset T).card ≤ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [imageFinset]
  | @insert a T ha ih =>
      cases h : M.mate a with
      | none =>
          have heq : M.imageFinset (Insert.insert a T) = M.imageFinset T := by
            ext y
            simp [mem_imageFinset, h]
          rw [heq, Finset.card_insert_of_notMem ha]
          omega
      | some b =>
          have heq : M.imageFinset (Insert.insert a T) = Insert.insert b (M.imageFinset T) := by
            ext y
            simp [mem_imageFinset, h, eq_comm]
          rw [heq, Finset.card_insert_of_notMem ha]
          exact (Finset.card_insert_le b _).trans (Nat.add_le_add_right ih 1)

theorem imageFinset_erase_uncovered (M : PartialMatching V) (T : Finset V)
    (b : V) (hb : M.mate b = none) :
    M.imageFinset (T.erase b) = M.imageFinset T := by
  classical
  ext y
  simp only [mem_imageFinset, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨_, hx⟩, hxy⟩
    exact ⟨x, hx, hxy⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, ⟨?_, hx⟩, hxy⟩
    intro hxb
    subst x
    simp [hb] at hxy

theorem imageFinset_card_add_one_le (M : PartialMatching V) (T : Finset V)
    (b : V) (hbin : b ∈ T) (hb : M.mate b = none) :
    (M.imageFinset T).card + 1 ≤ T.card := by
  have h := M.imageFinset_card_le (T.erase b)
  rw [M.imageFinset_erase_uncovered T b hb] at h
  have he := Finset.card_erase_add_one hbin
  omega

/-- The final matching-image pigeonhole step, with concrete finite sets. -/
theorem exists_remote (M : PartialMatching V) (A B C : Finset V)
    (b p q : V) (hbin : b ∈ B) (hb : M.mate b = none)
    (X : ℕ) (_hX : 2 ≤ X) (hA : A.card + 1 ≤ X) (hB : B.card + 1 ≤ X)
    (hC : 2 * X ≤ C.card) :
    ∃ w ∈ C, w ∉ A ∧ w ∉ M.imageFinset B ∧ w ≠ p ∧ w ≠ q := by
  classical
  have hi := M.imageFinset_card_add_one_le B b hbin hb
  let F := A ∪ M.imageFinset B ∪ {p,q}
  have hcard : F.card < C.card := by
    have h₁ := Finset.card_union_le A (M.imageFinset B)
    have h₂ := Finset.card_union_le (A ∪ M.imageFinset B) ({p,q} : Finset V)
    have h₃ : ({p,q} : Finset V).card ≤ 2 := by
      have h := Finset.card_insert_le p ({q} : Finset V)
      simpa using h
    change (A ∪ M.imageFinset B ∪ {p,q}).card < C.card
    omega
  obtain ⟨w, hwC, hwF⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨w, hwC, ?_⟩
  simpa [F, not_or, and_assoc, and_comm, and_left_comm] using hwF

noncomputable def coveredFinset [Fintype V] (M : PartialMatching V) : Finset V :=
  Finset.univ.filter M.Covered

omit [DecidableEq V] in
@[simp] theorem mem_coveredFinset [Fintype V] (M : PartialMatching V) (v : V) :
    v ∈ M.coveredFinset ↔ M.Covered v := by
  simp [coveredFinset]

theorem coveredFinset_insert [Fintype V] (M : PartialMatching V) (a b : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none) :
    (M.insert a b hab ha hb).coveredFinset =
      Insert.insert a (Insert.insert b M.coveredFinset) := by
  ext x
  simp [covered_insert]

theorem coveredFinset_insert_card [Fintype V] (M : PartialMatching V) (a b : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none) :
    (M.insert a b hab ha hb).coveredFinset.card = M.coveredFinset.card + 2 := by
  classical
  rw [coveredFinset_insert]
  have ha' : a ∉ M.coveredFinset := by simp [Covered, ha]
  have hb' : b ∉ M.coveredFinset := by simp [Covered, hb]
  rw [Finset.card_insert_of_notMem (by simp [hab, ha']),
    Finset.card_insert_of_notMem hb']

theorem coveredFinset_switch [Fintype V] (M : PartialMatching V) (a b w y : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) :
    (M.switch a b w y hab ha hb hwy).coveredFinset =
      Insert.insert a (Insert.insert b M.coveredFinset) := by
  ext x
  simp only [mem_coveredFinset, covered_switch, Finset.mem_insert]
  simp only [or_comm, or_assoc]

theorem coveredFinset_switch_card [Fintype V] (M : PartialMatching V) (a b w y : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) :
    (M.switch a b w y hab ha hb hwy).coveredFinset.card = M.coveredFinset.card + 2 := by
  classical
  rw [coveredFinset_switch]
  have ha' : a ∉ M.coveredFinset := by simp [Covered, ha]
  have hb' : b ∉ M.coveredFinset := by simp [Covered, hb]
  rw [Finset.card_insert_of_notMem (by simp [hab, ha']),
    Finset.card_insert_of_notMem hb']

end PSDHighGirth.Graph.PartialMatching

#print axioms PSDHighGirth.Graph.PartialMatching.imageFinset_card_add_one_le
#print axioms PSDHighGirth.Graph.PartialMatching.exists_remote
#print axioms PSDHighGirth.Graph.PartialMatching.coveredFinset_switch_card

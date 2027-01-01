import PSDHighGirth.CutParity
import PSDHighGirth.Expanders.FiniteDensity

set_option maxRecDepth 4000

namespace PSDHighGirth.Expanders
open scoped BigOperators

abbrev Vertices (l : ℕ) := Fin l × Bool
abbrev Edges (l : ℕ) := Fin 100 × Fin l
abbrev Permutations (l : ℕ) := Fin 100 → Equiv.Perm (Fin l)

variable {l : ℕ}

def leftEndpoint (e : Edges l) : Vertices l := (e.2,false)
def rightEndpoint (π : Permutations l) (e : Edges l) : Vertices l := (π e.1 e.2,true)

def leftSide (W : Finset (Vertices l)) : Finset (Fin l) :=
  Finset.univ.filter (fun x => (x,false) ∈ W)
def rightSide (W : Finset (Vertices l)) : Finset (Fin l) :=
  Finset.univ.filter (fun x => (x,true) ∈ W)

@[simp] lemma mem_leftSide (W : Finset (Vertices l)) (x : Fin l) :
    x ∈ leftSide W ↔ (x,false) ∈ W := by simp [leftSide]
@[simp] lemma mem_rightSide (W : Finset (Vertices l)) (x : Fin l) :
    x ∈ rightSide W ↔ (x,true) ∈ W := by simp [rightSide]

lemma sides_card (W : Finset (Vertices l)) :
    (leftSide W).card + (rightSide W).card = W.card := by
  let e : (leftSide W ⊕ rightSide W) ≃ W := {
    toFun := fun z => match z with
      | .inl x => ⟨(x.val,false),(mem_leftSide W x.val).mp x.property⟩
      | .inr x => ⟨(x.val,true),(mem_rightSide W x.val).mp x.property⟩
    invFun := fun z => if hb : z.val.2 = false then
      .inl ⟨z.val.1,(mem_leftSide W z.val.1).mpr (by
        have hz := z.property
        change (z.val.1,z.val.2) ∈ W at hz
        rw [hb] at hz
        exact hz)⟩
      else .inr ⟨z.val.1,(mem_rightSide W z.val.1).mpr (by
        have ht : z.val.2 = true := by cases h : z.val.2 <;> simp_all
        have hz := z.property
        change (z.val.1,z.val.2) ∈ W at hz
        rw [ht] at hz
        exact hz)⟩
    left_inv := by intro z; cases z <;> simp
    right_inv := by
      intro z
      apply Subtype.ext
      rcases z with ⟨⟨x,b⟩,hz⟩
      cases b <;> simp }
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_congr e

def sourcePositions (A : Finset (Fin l)) : Finset (Edges l) := Finset.univ.product A

@[simp] lemma mem_sourcePositions (A : Finset (Fin l)) (e : Edges l) :
    e ∈ sourcePositions A ↔ e.2 ∈ A := by simp [sourcePositions]

@[simp] lemma sourcePositions_card (A : Finset (Fin l)) :
    (sourcePositions A).card = 100*A.card := by simp [sourcePositions]

def edgePerm (π : Permutations l) : Equiv.Perm (Edges l) where
  toFun e := (e.1,π e.1 e.2)
  invFun e := (e.1,(π e.1).symm e.2)
  left_inv e := by simp
  right_inv e := by simp

def targetPositions (π : Permutations l) (B : Finset (Fin l)) : Finset (Edges l) :=
  (sourcePositions B).map (edgePerm π).symm.toEmbedding

@[simp] lemma mem_targetPositions (π : Permutations l) (B : Finset (Fin l)) (e : Edges l) :
    e ∈ targetPositions π B ↔ π e.1 e.2 ∈ B := by
  simp [targetPositions, Finset.mem_map_equiv, edgePerm]

@[simp] lemma targetPositions_card (π : Permutations l) (B : Finset (Fin l)) :
    (targetPositions π B).card = 100*B.card := by simp [targetPositions]

abbrev cut100 (π : Permutations l) (W : Finset (Vertices l)) :=
  CutParity.cut leftEndpoint (rightEndpoint π) W

lemma left_difference_subset_cut (π : Permutations l) (W : Finset (Vertices l)) :
    sourcePositions (leftSide W) \ targetPositions π (rightSide W) ⊆ cut100 π W := by
  intro e he
  simp only [Finset.mem_sdiff, mem_sourcePositions, mem_leftSide,
    mem_targetPositions, mem_rightSide] at he
  exact (CutParity.mem_cut _ _ _ _).mpr (Or.inl he)

lemma right_difference_subset_cut (π : Permutations l) (W : Finset (Vertices l)) :
    targetPositions π (rightSide W) \ sourcePositions (leftSide W) ⊆ cut100 π W := by
  intro e he
  simp only [Finset.mem_sdiff, mem_sourcePositions, mem_leftSide,
    mem_targetPositions, mem_rightSide] at he
  exact (CutParity.mem_cut _ _ _ _).mpr (Or.inr ⟨he.2,he.1⟩)

lemma sides_degree_le (π : Permutations l) (W : Finset (Vertices l)) :
    100*(leftSide W).card ≤ 100*(rightSide W).card + (cut100 π W).card ∧
    100*(rightSide W).card ≤ 100*(leftSide W).card + (cut100 π W).card := by
  have h1 := Finset.card_le_card_sdiff_add_card (s := sourcePositions (leftSide W))
    (t := targetPositions π (rightSide W))
  have h2 := Finset.card_le_card_sdiff_add_card (s := targetPositions π (rightSide W))
    (t := sourcePositions (leftSide W))
  have h3 := Finset.card_le_card (left_difference_subset_cut π W)
  have h4 := Finset.card_le_card (right_difference_subset_cut π W)
  simp only [sourcePositions_card, targetPositions_card] at h1 h2
  constructor <;> omega

lemma balanced_of_bad_cut (π : Permutations l) (W : Finset (Vertices l))
    (hbad : (cut100 π W).card < W.card) :
    W.card ≤ 3*(leftSide W).card ∧ W.card ≤ 3*(rightSide W).card ∧
      3*(rightSide W).card ≤ 2*W.card := by
  have hs := sides_card W
  have hd := sides_degree_le π W
  omega

lemma good_constraints_of_bad_cut (π : Permutations l) (W : Finset (Vertices l))
    (hbad : (cut100 π W).card < W.card) :
    ∃ E ∈ exceptionPatterns (sourcePositions (leftSide W)) W.card,
      ∀ e ∈ sourcePositions (leftSide W) \ E, π e.1 e.2 ∈ rightSide W := by
  let E := sourcePositions (leftSide W) \ targetPositions π (rightSide W)
  refine ⟨E, (mem_exceptionPatterns _ _ _).mpr ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
  · have hc := Finset.card_le_card (left_difference_subset_cut π W)
    exact (hc.trans hbad.le)
  · intro e he
    simp only [Finset.mem_sdiff] at he
    have hnot : ¬ (e ∈ sourcePositions (leftSide W) ∧ e ∉ targetPositions π (rightSide W)) :=
      fun h => he.2 (Finset.mem_sdiff.mpr h)
    exact (mem_targetPositions π (rightSide W) e).mp (by tauto)

lemma retained_positions_lower (W : Finset (Vertices l))
    (hbal : W.card ≤ 3*(leftSide W).card) (E : Finset (Edges l))
    (hE : E ∈ exceptionPatterns (sourcePositions (leftSide W)) W.card) :
    32*W.card ≤ (sourcePositions (leftSide W) \ E).card := by
  obtain ⟨hsub,hcard⟩ := (mem_exceptionPatterns _ _ _).mp hE
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [sourcePositions_card] at hc
  omega

#print axioms balanced_of_bad_cut
#print axioms retained_positions_lower

end PSDHighGirth.Expanders

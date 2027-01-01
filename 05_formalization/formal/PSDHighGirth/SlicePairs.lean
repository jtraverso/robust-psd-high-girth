import PSDHighGirth.LocalRestrictions
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

noncomputable section
namespace PSDHighGirth.LocalChannels

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev SubsetsOf (A : Finset V) (j : ℕ) := {P : Finset V // P ∈ A.powersetCard j}

lemma replace_disjoint (A P Q : Finset V) (hQ : Q ⊆ Aᶜ) : Disjoint (A\P) Q := by
  apply Finset.disjoint_left.mpr
  intro x hx hxQ
  exact (Finset.mem_compl.mp (hQ hxQ)) (Finset.mem_sdiff.mp hx).1

lemma replace_card (A P Q : Finset V) (hP : P ⊆ A) (hQ : Q ⊆ Aᶜ)
    (hc : P.card = Q.card) : ((A\P) ∪ Q).card = A.card := by
  rw [Finset.card_union_of_disjoint (replace_disjoint A P Q hQ), ← hc]
  exact Finset.card_sdiff_add_card_eq_card hP

lemma replace_removed (A P Q : Finset V) (hP : P ⊆ A) (hQ : Q ⊆ Aᶜ) :
    A \ ((A\P) ∪ Q) = P := by
  ext x
  have hpx : x ∈ P → x ∈ A := fun h => hP h
  have hqx : x ∈ Q → x ∉ A := fun h => Finset.mem_compl.mp (hQ h)
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

lemma replace_added (A P Q : Finset V) (hQ : Q ⊆ Aᶜ) :
    ((A\P) ∪ Q) \ A = Q := by
  ext x
  have hqx : x ∈ Q → x ∉ A := fun h => Finset.mem_compl.mp (hQ h)
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

lemma replace_recovers (A B : Finset V) : (A\(A\B)) ∪ (B\A) = B := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- A slice at distance j is determined by j removed and j added labels. -/
def distanceEquiv {w : ℕ} (A : Slice V w) (j : ℕ) :
    {B : Slice V w // (A.1\B.1).card = j} ≃ (SubsetsOf A.1 j × SubsetsOf A.1ᶜ j) where
  toFun B :=
    (⟨A.1\B.val.1, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,B.property⟩⟩,
     ⟨B.val.1\A.1, Finset.mem_powersetCard.mpr ⟨by
       intro x hx
       exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
       (Finset.card_sdiff_comm (B.val.property.trans A.property.symm)).trans B.property⟩⟩)
  invFun PQ := by
    obtain ⟨hP,hPc⟩ := Finset.mem_powersetCard.mp PQ.1.property
    obtain ⟨hQ,hQc⟩ := Finset.mem_powersetCard.mp PQ.2.property
    exact ⟨⟨(A.1\PQ.1.val) ∪ PQ.2.val,
      (replace_card _ _ _ hP hQ (hPc.trans hQc.symm)).trans A.property⟩,
      by rw [replace_removed _ _ _ hP hQ]; exact hPc⟩
  left_inv B := by
    apply Subtype.ext
    apply Subtype.ext
    exact replace_recovers _ _
  right_inv PQ := by
    apply Prod.ext
    · apply Subtype.ext
      exact replace_removed _ _ _ (Finset.mem_powersetCard.mp PQ.1.property).1
        (Finset.mem_powersetCard.mp PQ.2.property).1
    · apply Subtype.ext
      exact replace_added _ _ _ (Finset.mem_powersetCard.mp PQ.2.property).1

 theorem card_at_distance {w : ℕ} (A : Slice V w) (j : ℕ) :
    Fintype.card {B : Slice V w // (A.1\B.1).card = j} =
      w.choose j * (Fintype.card V-w).choose j := by
  classical
  rw [Fintype.card_congr (distanceEquiv A j), Fintype.card_prod]
  simp only [SubsetsOf, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_compl, A.property]

/-- The four membership cells of a pair of cuts. -/
def pairProfile (A B : Finset V) (v : V) : Bool × Bool := (decide (v ∈ A),decide (v ∈ B))

lemma profile_card_tt (A B : Finset V) :
    Fintype.card {v // pairProfile A B v = (true,true)} = (A ∩ B).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext v
  simp [pairProfile]

lemma profile_card_tf (A B : Finset V) :
    Fintype.card {v // pairProfile A B v = (true,false)} = (A \ B).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext v
  simp [pairProfile]

lemma profile_card_ft (A B : Finset V) :
    Fintype.card {v // pairProfile A B v = (false,true)} = (B \ A).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext v
  simp [pairProfile, and_comm]

lemma profile_card_ff (A B : Finset V) :
    Fintype.card {v // pairProfile A B v = (false,false)} = (A ∪ B)ᶜ.card := by
  rw [Fintype.card_subtype]
  congr 1
  ext v
  simp [pairProfile]

lemma pairProfile_card_eq (A B C D : Finset V) (hA : A.card = C.card)
    (hB : B.card = D.card) (hdis : (A\B).card = (C\D).card) (p : Bool × Bool) :
    Fintype.card {v // pairProfile A B v = p} =
      Fintype.card {v // pairProfile C D v = p} := by
  have hI : (A ∩ B).card = (C ∩ D).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter C D
    omega
  have hU : (A ∪ B).card = (C ∪ D).card := by
    have h1 := Finset.card_union_add_card_inter A B
    have h2 := Finset.card_union_add_card_inter C D
    omega
  have hR : (B\A).card = (D\C).card := by
    have h1 := Finset.card_sdiff_add_card_inter B A
    have h2 := Finset.card_sdiff_add_card_inter D C
    rw [Finset.inter_comm B A] at h1
    rw [Finset.inter_comm D C] at h2
    omega
  rcases p with ⟨p,q⟩
  cases p <;> cases q
  · rw [profile_card_ff, profile_card_ff, Finset.card_compl, Finset.card_compl, hU]
  · rw [profile_card_ft, profile_card_ft, hR]
  · rw [profile_card_tf, profile_card_tf, hdis]
  · rw [profile_card_tt, profile_card_tt, hI]

/-- Two ordered pairs of equal-size cuts belong to the same permutation orbit exactly
when their removed-set sizes agree. This direction supplies the concrete orbit map. -/
theorem pair_transitive {w : ℕ} (A B C D : Slice V w)
    (hdis : (A.1\B.1).card = (C.1\D.1).card) :
    ∃ σ : Equiv.Perm V, act σ A = C ∧ act σ B = D := by
  classical
  let e (p : Bool × Bool) : {v // pairProfile A.1 B.1 v = p} ≃
      {v // pairProfile C.1 D.1 v = p} :=
    Fintype.equivOfCardEq (pairProfile_card_eq A.1 B.1 C.1 D.1
      (A.property.trans C.property.symm) (B.property.trans D.property.symm) hdis p)
  let σ : Equiv.Perm V := Equiv.ofFiberEquiv e
  have he (v : V) : pairProfile C.1 D.1 (σ v) = pairProfile A.1 B.1 v :=
    Equiv.ofFiberEquiv_map e v
  have hA (v : V) : σ v ∈ C.1 ↔ v ∈ A.1 := by
    have h := congrArg Prod.fst (he v)
    simpa only [pairProfile, Prod.fst, decide_eq_decide] using h
  have hB (v : V) : σ v ∈ D.1 ↔ v ∈ B.1 := by
    have h := congrArg Prod.snd (he v)
    simpa only [pairProfile, Prod.snd, decide_eq_decide] using h
  refine ⟨σ, ?_, ?_⟩
  · apply Subtype.ext
    ext v
    rw [mem_act]
    simpa only [Equiv.apply_symm_apply] using (hA (σ.symm v)).symm
  · apply Subtype.ext
    ext v
    rw [mem_act]
    simpa only [Equiv.apply_symm_apply] using (hB (σ.symm v)).symm

#print axioms pair_transitive

#print axioms card_at_distance
end PSDHighGirth.LocalChannels

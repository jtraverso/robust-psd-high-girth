import PSDHighGirth.CellMatchings

namespace PSDHighGirth.CellMatchings

attribute [local instance] Classical.propDecidable

open scoped BigOperators
open InvolutionMatching LocalChannels OAI.PerfectMatchingPSD

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
variable {d h q n : ℕ}

def cellCut {w : I → ℕ} (a : ∀ i, Slice (CellVertex d h) (w i)) :
    Finset (I × CellVertex d h) :=
  Finset.univ.filter (fun v => v.2 ∈ (a v.1).1)

@[simp] lemma mem_cellCut {w : I → ℕ} (a : ∀ i, Slice (CellVertex d h) (w i))
    (v : I × CellVertex d h) : v ∈ cellCut a ↔ v.2 ∈ (a v.1).1 := by simp [cellCut]

theorem cellCut_card {w : I → ℕ} (a : ∀ i, Slice (CellVertex d h) (w i)) :
    (cellCut a).card = ∑ i, w i := by
  classical
  let e : {v // v ∈ cellCut a} ≃ (Σ i, {v // v ∈ (a i).1}) :=
    { toFun v := ⟨v.1.1,⟨v.1.2,(mem_cellCut a v.1).mp v.2⟩⟩
      invFun v := ⟨(v.1,v.2.1),(mem_cellCut a _).mpr v.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_coe, fun i => (a i).2]

lemma boundaryCount_set {V : Type*} [Fintype V] [DecidableEq V]
    (P : Pairing V) (U : Finset V) :
    boundaryCount P (fun v => decide (v ∈ U)) =
      Fintype.card {v // v ∈ U ∧ P.partner v ∉ U} := by
  classical
  simp only [boundaryCount, Fintype.card_subtype, Finset.card_filter,
    decide_eq_true_eq, decide_eq_false_iff_not]

abbrev SourceVertex (I : Type*) (d h q : ℕ) := (I × CellVertex d h) ⊕ (Fin q × Bool)

noncomputable def sourcePairing (φ : (I × Fin d) ≃ (E × Bool))
    (σ : I → Equiv.Perm (CellVertex d h)) (q : ℕ) : Pairing (SourceVertex I d h q) :=
  Pairing.sum (cellPairing φ σ) (Pairing.standard q)

def sourceCut {w : I → ℕ} (a : ∀ i, Slice (CellVertex d h) (w i)) (q : ℕ) :
    Finset (SourceVertex I d h q) := (cellCut a).image Sum.inl

theorem sourceCut_card {w : I → ℕ} (a : ∀ i, Slice (CellVertex d h) (w i)) (q : ℕ) :
    (sourceCut a q).card = ∑ i, w i := by
  rw [sourceCut, Finset.card_image_of_injective _ Sum.inl_injective, cellCut_card]

theorem source_boundary_count {w : I → ℕ}
    (φ : (I × Fin d) ≃ (E × Bool))
    (σ : I → Equiv.Perm (CellVertex d h))
    (a : ∀ i, Slice (CellVertex d h) (w i)) (y : I → Fin d → Bool)
    (hterminal : ∀ i j, σ i (Sum.inl j) ∈ (a i).1 ↔ y i j = true)
    (hinternal : ∀ i j, σ i (Sum.inr (j,false)) ∈ (a i).1 ↔
      σ i (Sum.inr (j,true)) ∈ (a i).1) (q : ℕ) :
    Fintype.card {v // v ∈ sourceCut a q ∧
      (sourcePairing φ σ q).partner v ∉ sourceCut a q} = disagreements φ y := by
  classical
  calc
    _ = Fintype.card {v // v ∈ cellCut a ∧
        (cellPairing φ σ).partner v ∉ cellCut a} :=
      Fintype.card_congr (Pairing.boundarySum (cellPairing φ σ) (Pairing.standard q) (cellCut a))
    _ = boundaryCount (cellPairing φ σ) (fun v => decide (v ∈ cellCut a)) :=
      (boundaryCount_set _ _).symm
    _ = _ := by
      apply cell_boundary_count
      · intro i j
        simp only [mem_cellCut]
        have ht := hterminal i j
        cases hy : y i j <;> simp_all
      · intro i j
        simp only [mem_cellCut]
        exact decide_eq_decide.mpr (hinternal i j)

noncomputable def realizingMatching
    (e : SourceVertex I d h q ≃ Fin n)
    (φ : (I × Fin d) ≃ (E × Bool))
    (σ : I → Equiv.Perm (CellVertex d h)) : PerfectMatching n :=
  (Pairing.transport e (sourcePairing φ σ q)).toPerfectMatching

noncomputable def realizingCut {w : I → ℕ}
    (e : SourceVertex I d h q ≃ Fin n)
    (a : ∀ i, Slice (CellVertex d h) (w i)) (hodd : Odd (∑ i, w i)) : OddCut n := by
  classical
  refine ⟨(sourceCut a q).image e, ?_⟩
  rw [Finset.card_image_of_injective _ e.injective, sourceCut_card]
  exact hodd

theorem matching_realization {w : I → ℕ}
    (e : SourceVertex I d h q ≃ Fin n)
    (φ : (I × Fin d) ≃ (E × Bool))
    (σ : I → Equiv.Perm (CellVertex d h))
    (a : ∀ i, Slice (CellVertex d h) (w i)) (hodd : Odd (∑ i, w i))
    (y : I → Fin d → Bool)
    (hterminal : ∀ i j, σ i (Sum.inl j) ∈ (a i).1 ↔ y i j = true)
    (hinternal : ∀ i j, σ i (Sum.inr (j,false)) ∈ (a i).1 ↔
      σ i (Sum.inr (j,true)) ∈ (a i).1) :
    crossingCount (realizingCut e a hodd).1 (realizingMatching e φ σ) = disagreements φ y := by
  classical
  rw [realizingMatching, Pairing.crossingCount_eq]
  calc
    _ = Fintype.card {v // v ∈ sourceCut a q ∧
        (sourcePairing φ σ q).partner v ∉ sourceCut a q} :=
      Fintype.card_congr (Pairing.boundaryTransport e (sourcePairing φ σ q) (sourceCut a q))
    _ = _ := source_boundary_count φ σ a y hterminal hinternal q

theorem channel_matching_realization {w g : I → ℕ}
    (e : SourceVertex I d h q ≃ Fin n)
    (φ : (I × Fin d) ≃ (E × Bool))
    (σ : I → Equiv.Perm (CellVertex d h))
    (a : ∀ i, Slice (CellVertex d h) (w i)) (hodd : Odd (∑ i, w i))
    (y : I → Fin d → Bool) (hw : ∀ i, weight (y i)+2*g i=w i)
    (ha : ∀ i, channel (y i) (hw i) (σ i) (a i) ≠ 0) :
    crossingCount (realizingCut e a hodd).1 (realizingMatching e φ σ) = disagreements φ y := by
  apply matching_realization e φ σ a hodd y
  · intro i
    exact (channel_support (y i) (hw i) (σ i) (a i) (ha i)).1
  · intro i
    exact (channel_support (y i) (hw i) (σ i) (a i) (ha i)).2

#print axioms channel_matching_realization
#print axioms realizingMatching

end PSDHighGirth.CellMatchings

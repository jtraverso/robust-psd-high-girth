import PSDHighGirth.LocalRestrictions
import PSDHighGirth.PairingTransport
import Mathlib.Data.Fintype.Sigma

/-! The matching realizing the local channels.  An equivalence from incidences
to oriented auxiliary edges allows parallel edges without identifying terminals. -/
namespace PSDHighGirth.CellMatchings

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open InvolutionMatching LocalChannels

variable {I E : Type*} {d h : ℕ}

def togglePairing (A : Type*) : Pairing (A × Bool) where
  partner v := (v.1, !v.2)
  involutive v := by simp
  no_fixed v he := by
    have h := congrArg Prod.snd he
    cases v.2 <;> simp_all

noncomputable def incidencePairing (φ : (I × Fin d) ≃ (E × Bool)) : Pairing (I × Fin d) :=
  Pairing.transport φ.symm (togglePairing E)

def cellDecompose : (I × CellVertex d h) ≃
    ((I × Fin d) ⊕ ((I × Fin h) × Bool)) where
  toFun v := match v.2 with
    | Sum.inl j => Sum.inl (v.1,j)
    | Sum.inr z => Sum.inr ((v.1,z.1),z.2)
  invFun v := match v with
    | Sum.inl z => (z.1,Sum.inl z.2)
    | Sum.inr z => (z.1.1,Sum.inr (z.1.2,z.2))
  left_inv v := by rcases v with ⟨i,v⟩; cases v <;> rfl
  right_inv v := by cases v <;> rfl

noncomputable def templatePairing (φ : (I × Fin d) ≃ (E × Bool)) :
    Pairing (I × CellVertex d h) :=
  Pairing.transport cellDecompose.symm
    (Pairing.sum (incidencePairing φ) (togglePairing (I × Fin h)))

def permuteCells (σ : I → Equiv.Perm (CellVertex d h)) :
    Equiv.Perm (I × CellVertex d h) where
  toFun v := (v.1,σ v.1 v.2)
  invFun v := (v.1,(σ v.1).symm v.2)
  left_inv v := by simp
  right_inv v := by simp

noncomputable def cellPairing (φ : (I × Fin d) ≃ (E × Bool))
    (σ : I → Equiv.Perm (CellVertex d h)) : Pairing (I × CellVertex d h) :=
  Pairing.transport (permuteCells σ) (templatePairing φ)

lemma templatePairing_terminal (φ : (I × Fin d) ≃ (E × Bool)) (p : I × Fin d) :
    (templatePairing (h := h) φ).partner (p.1,Sum.inl p.2) =
      ((incidencePairing φ).partner p |>.1,
        Sum.inl ((incidencePairing φ).partner p |>.2)) := by
  rfl

lemma templatePairing_internal (φ : (I × Fin d) ≃ (E × Bool))
    (i : I) (j : Fin h) (b : Bool) :
    (templatePairing φ).partner (i,Sum.inr (j,b)) = (i,Sum.inr (j,!b)) := rfl

lemma cellPairing_terminal (φ : (I × Fin d) ≃ (E × Bool))
    (σ : I → Equiv.Perm (CellVertex d h)) (p : I × Fin d) :
    (cellPairing φ σ).partner (p.1,σ p.1 (Sum.inl p.2)) =
      let q := (incidencePairing φ).partner p
      (q.1,σ q.1 (Sum.inl q.2)) := by
  change permuteCells σ ((templatePairing φ).partner
    (p.1,(σ p.1).symm (σ p.1 (Sum.inl p.2)))) = _
  rw [Equiv.symm_apply_apply, templatePairing_terminal]
  rfl

lemma cellPairing_internal (φ : (I × Fin d) ≃ (E × Bool))
    (σ : I → Equiv.Perm (CellVertex d h)) (i : I) (j : Fin h) (b : Bool) :
    (cellPairing φ σ).partner (i,σ i (Sum.inr (j,b))) =
      (i,σ i (Sum.inr (j,!b))) := by
  change permuteCells σ ((templatePairing φ).partner
    (i,(σ i).symm (σ i (Sum.inr (j,b))))) = _
  rw [Equiv.symm_apply_apply, templatePairing_internal]
  rfl

noncomputable def boundaryCount {V : Type*} [Fintype V]
    (P : Pairing V) (B : V → Bool) : ℕ :=
  ∑ v, if B v = true ∧ B (P.partner v) = false then 1 else 0

noncomputable def disagreements [Fintype E] (φ : (I × Fin d) ≃ (E × Bool))
    (y : I → Fin d → Bool) : ℕ :=
  ∑ e, if y (φ.symm (e,false)).1 (φ.symm (e,false)).2 ≠
    y (φ.symm (e,true)).1 (φ.symm (e,true)).2 then 1 else 0

lemma incidence_boundary_count [Fintype I] [Fintype E]
    (φ : (I × Fin d) ≃ (E × Bool)) (y : I → Fin d → Bool) :
    boundaryCount (incidencePairing φ) (fun p => y p.1 p.2) = disagreements φ y := by
  classical
  unfold boundaryCount
  have he : (∑ p, if y p.1 p.2 = true ∧
      y ((incidencePairing φ).partner p).1 ((incidencePairing φ).partner p).2 = false
      then 1 else 0) =
      ∑ q : E × Bool, if y (φ.symm q).1 (φ.symm q).2 = true ∧
      y ((incidencePairing φ).partner (φ.symm q)).1
        ((incidencePairing φ).partner (φ.symm q)).2 = false then 1 else 0 :=
    (Fintype.sum_equiv φ.symm _ _ (by intro q; rfl)).symm
  rw [he]
  simp only [incidencePairing, Pairing.transport, Equiv.symm_symm,
    Equiv.apply_symm_apply, togglePairing]
  rw [Fintype.sum_prod_type]
  unfold disagreements
  apply Finset.sum_congr rfl
  intro e _
  simp only [Fintype.sum_bool]
  cases h₀ : y (φ.symm (e,false)).1 (φ.symm (e,false)).2 <;>
    cases h₁ : y (φ.symm (e,true)).1 (φ.symm (e,true)).2 <;> simp [h₀,h₁]

theorem cell_boundary_count [Fintype I] [Fintype E]
    (φ : (I × Fin d) ≃ (E × Bool))
    (σ : I → Equiv.Perm (CellVertex d h))
    (B : I × CellVertex d h → Bool) (y : I → Fin d → Bool)
    (hterminal : ∀ i j, B (i,σ i (Sum.inl j)) = y i j)
    (hinternal : ∀ i j, B (i,σ i (Sum.inr (j,false))) =
      B (i,σ i (Sum.inr (j,true)))) :
    boundaryCount (cellPairing φ σ) B = disagreements φ y := by
  classical
  unfold boundaryCount
  have he : (∑ v, if B v = true ∧ B ((cellPairing φ σ).partner v) = false then 1 else 0) =
      ∑ v, if B (permuteCells σ v) = true ∧
        B ((cellPairing φ σ).partner (permuteCells σ v)) = false then 1 else 0 :=
    (Fintype.sum_equiv (permuteCells σ) _ _ (by intro v; rfl)).symm
  rw [he, Fintype.sum_prod_type]
  change (∑ i, ∑ v : CellVertex d h,
    if B (i,σ i v) = true ∧ B ((cellPairing φ σ).partner (i,σ i v)) = false
      then 1 else 0) = _
  simp only [Fintype.sum_sum_type]
  have hz (i : I) : (∑ z : Fin h × Bool,
      if B (i,σ i (Sum.inr z)) = true ∧
        B ((cellPairing φ σ).partner (i,σ i (Sum.inr z))) = false then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨j,b⟩ _
    rw [cellPairing_internal]
    have hb := hinternal i j
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;>
      rw [hb] <;> cases B (i,σ i (Sum.inr (j,true))) <;> simp
  calc
    _ = ∑ i, ∑ j : Fin d, if y i j = true ∧
        y ((incidencePairing φ).partner (i,j)).1
          ((incidencePairing φ).partner (i,j)).2 = false then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hz, add_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [cellPairing_terminal φ σ (i,j)]
      simp only [hterminal]
    _ = boundaryCount (incidencePairing φ) (fun p => y p.1 p.2) := by
      unfold boundaryCount
      rw [Fintype.sum_prod_type]
    _ = _ := incidence_boundary_count φ y

#print axioms cellPairing
#print axioms cell_boundary_count

end PSDHighGirth.CellMatchings

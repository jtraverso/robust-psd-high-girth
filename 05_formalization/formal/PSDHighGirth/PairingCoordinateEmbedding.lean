import PSDHighGirth.Selectors.CoreAffineIso
import PSDHighGirth.HostCompletionFace

/-! Coordinate comparison between ordered-pair incidence matrices on an induced
vertex subset and the actual edge coordinates of a finite ambient graph. -/
noncomputable section
namespace PSDHighGirth.PairingCoordinates
open OAI.PerfectMatchingPSD InvolutionMatching Selectors.CoreAffineIso
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V W : Type*} {n : ℕ}

def extension (e : (V ⊕ W) ≃ Fin n) :
    (V → V → ℝ) →ₗ[ℝ] (Edge n → ℝ) where
  toFun a f := match e.symm f.1.1,e.symm f.1.2 with
    | Sum.inl x,Sum.inl y => a x y
    | _,_ => 0
  map_add' a b := by
    funext f
    cases hx : e.symm f.1.1 <;> cases hy : e.symm f.1.2 <;> simp [hx,hy]
  map_smul' c a := by
    funext f
    cases hx : e.symm f.1.1 <;> cases hy : e.symm f.1.2 <;> simp [hx,hy]

def restriction (e : (V ⊕ W) ≃ Fin n) :
    (Edge n → ℝ) →ₗ[ℝ] (V → V → ℝ) where
  toFun a x y :=
    if h : e (Sum.inl x)<e (Sum.inl y) then a ⟨(e (Sum.inl x),e (Sum.inl y)),h⟩
    else if h : e (Sum.inl y)<e (Sum.inl x) then a ⟨(e (Sum.inl y),e (Sum.inl x)),h⟩ else 0
  map_add' a b := by
    funext x y
    by_cases h₁ : e (Sum.inl x)<e (Sum.inl y) <;>
      by_cases h₂ : e (Sum.inl y)<e (Sum.inl x) <;> simp [h₁,h₂]
  map_smul' c a := by
    funext x y
    by_cases h₁ : e (Sum.inl x)<e (Sum.inl y) <;>
      by_cases h₂ : e (Sum.inl y)<e (Sum.inl x) <;> simp [h₁,h₂]

lemma pairingMatrix_symm (P : Pairing V) (x y : V) : pairingMatrix P x y=pairingMatrix P y x := by
  have h : P.partner x=y ↔ P.partner y=x := by
    constructor
    · intro h
      rw [← h,P.partner_partner]
    · intro h
      rw [← h,P.partner_partner]
  simp only [pairingMatrix,h]

theorem graphPairingPolytope_symmetric {G : SimpleGraph V} {a : V → V → ℝ}
    (ha : a∈graphPairingPolytope G) : ∀ x y,a x y=a y x := by
  apply convexHull_min (t:={a : V → V → ℝ | ∀ x y,a x y=a y x}) ?_ ?_ ha
  · rintro a ⟨P,_,rfl⟩ x y
    exact pairingMatrix_symm P x y
  · intro a ha b hb s t _ _ _ x y
    simp only [Pi.add_apply,Pi.smul_apply,ha x y,hb x y]

theorem graphPairingPolytope_diagonal {G : SimpleGraph V} {a : V → V → ℝ}
    (ha : a∈graphPairingPolytope G) : ∀ x,a x x=0 := by
  apply convexHull_min (t:={a : V → V → ℝ | ∀ x,a x x=0}) ?_ ?_ ha
  · rintro a ⟨P,_,rfl⟩ x
    simp [pairingMatrix,P.no_fixed x]
  · intro a ha b hb s t _ _ _ x
    simp only [Pi.add_apply,Pi.smul_apply,ha x,hb x,smul_zero,add_zero]

theorem restriction_extension (e : (V ⊕ W) ≃ Fin n) (a : V → V → ℝ)
    (hsymm : ∀ x y,a x y=a y x) (hdiag : ∀ x,a x x=0) :
    restriction e (extension e a)=a := by
  funext x y
  change (if h : e (Sum.inl x)<e (Sum.inl y) then _
    else if h : e (Sum.inl y)<e (Sum.inl x) then _ else 0)=a x y
  split_ifs with h₁ h₂
  · simp [extension]
  · simpa [extension] using hsymm y x
  · have he : e (Sum.inl x)=e (Sum.inl y) := le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
    have hxy : x=y := Sum.inl_injective (e.injective he)
    subst y
    exact (hdiag x).symm

theorem restriction_extension_on_polytope (e : (V ⊕ W) ≃ Fin n)
    {G : SimpleGraph V} {a : V → V → ℝ} (ha : a∈graphPairingPolytope G) :
    restriction e (extension e a)=a :=
  restriction_extension e a (graphPairingPolytope_symmetric ha) (graphPairingPolytope_diagonal ha)

lemma extension_pairing_apply (e : (V ⊕ W) ≃ Fin n) (P : Pairing V) (f : Edge n) :
    extension e (pairingMatrix P) f=
      if ∃ x y : V,e (Sum.inl x)=f.1.1 ∧ e (Sum.inl y)=f.1.2 ∧ P.partner x=y
      then 1 else 0 := by
  cases hx : e.symm f.1.1 with
  | inr x =>
    have hno : ¬∃ x y : V,e (Sum.inl x)=f.1.1 ∧ e (Sum.inl y)=f.1.2 ∧ P.partner x=y := by
      rintro ⟨x,y,hx',hy',hp⟩
      have hh := congrArg e.symm hx'
      simp only [Equiv.symm_apply_apply,hx] at hh
      cases hh
    rw [if_neg hno]
    simp [extension,hx]
  | inl x =>
    cases hy : e.symm f.1.2 with
    | inr y =>
      have hno : ¬∃ x y : V,e (Sum.inl x)=f.1.1 ∧ e (Sum.inl y)=f.1.2 ∧ P.partner x=y := by
        rintro ⟨x,y,hx',hy',hp⟩
        have hh := congrArg e.symm hy'
        simp only [Equiv.symm_apply_apply,hy] at hh
        cases hh
      rw [if_neg hno]
      simp [extension,hx,hy]
    | inl y =>
      have he : (∃ x' y' : V,e (Sum.inl x')=f.1.1 ∧ e (Sum.inl y')=f.1.2 ∧
          P.partner x'=y') ↔ P.partner x=y := by
        constructor
        · rintro ⟨x',y',hx',hy',hp⟩
          have hxx : x'=x := by simpa [hx] using congrArg e.symm hx'
          have hyy : y'=y := by simpa [hy] using congrArg e.symm hy'
          simpa [hxx,hyy] using hp
        · intro hp
          exact ⟨x,y,by simpa [hx] using e.apply_symm_apply f.1.1,
            by simpa [hy] using e.apply_symm_apply f.1.2,hp⟩
      rw [he]
      simp [extension,hx,hy,pairingMatrix]

#print axioms restriction_extension_on_polytope
#print axioms extension_pairing_apply

end PSDHighGirth.PairingCoordinates

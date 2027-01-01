import PSDHighGirth.InvolutionMatching
import Mathlib.Data.Fintype.Sum

/-! Disjoint unions and exact boundary preservation for concrete pairings. -/
namespace PSDHighGirth.InvolutionMatching.Pairing
variable {V W U : Type*}

def sum (P : Pairing V) (Q : Pairing W) : Pairing (V ⊕ W) where
  partner := Sum.map P.partner Q.partner
  involutive x := by cases x <;> simp
  no_fixed x := by
    cases x with
    | inl v => simpa using P.no_fixed v
    | inr w => simpa using Q.no_fixed w

section Boundary
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

lemma mem_image_equiv (e : V ≃ W) (S : Finset V) (w : W) :
    w ∈ S.image e ↔ e.symm w ∈ S := by
  constructor
  · rintro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    simpa using hv
  · intro h
    exact Finset.mem_image.mpr ⟨e.symm w, h, e.apply_symm_apply w⟩

noncomputable def boundaryTransport (e : V ≃ W) (P : Pairing V) (S : Finset V) :
    {w : W // w ∈ S.image e ∧ (transport e P).partner w ∉ S.image e} ≃
      {v : V // v ∈ S ∧ P.partner v ∉ S} where
  toFun w := ⟨e.symm w.1, by
    simpa only [mem_image_equiv, transport, e.symm_apply_apply] using w.2⟩
  invFun v := ⟨e v.1, by
    simpa only [mem_image_equiv, transport, e.symm_apply_apply] using v.2⟩
  left_inv w := Subtype.ext (e.apply_symm_apply w.1)
  right_inv v := Subtype.ext (e.symm_apply_apply v.1)

def boundarySum (P : Pairing V) (Q : Pairing W) (S : Finset V) :
    {x : V ⊕ W // x ∈ S.image Sum.inl ∧ (sum P Q).partner x ∉ S.image Sum.inl} ≃
      {v : V // v ∈ S ∧ P.partner v ∉ S} where
  toFun x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | inl v => exact ⟨v, by simpa [sum, Finset.mem_image] using hx⟩
    | inr w => simp at hx
  invFun v := ⟨Sum.inl v.1, by simpa [sum, Finset.mem_image] using v.2⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | inl v => rfl
    | inr w => simp at hx
  right_inv _ := rfl

end Boundary
end PSDHighGirth.InvolutionMatching.Pairing

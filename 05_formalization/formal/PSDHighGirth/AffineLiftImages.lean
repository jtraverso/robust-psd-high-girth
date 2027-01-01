import PSDHighGirth.AffineLiftTransfer

namespace PSDHighGirth
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem HasAffinePSDLift.image {K : Set V} {q : ℕ}
    (h : HasAffinePSDLift K q) (f : V →ᵃ[ℝ] W) : HasAffinePSDLift (f '' K) q := by
  obtain ⟨L,T,hT⟩ := h
  refine ⟨L,f.comp T,?_⟩
  rw [← hT, Set.image_image]
  rfl

theorem HasAffinePSDLift.of_affineEquiv {K : Set V} {q : ℕ} (f : V ≃ᵃ[ℝ] W) :
    HasAffinePSDLift (f '' K) q ↔ HasAffinePSDLift K q := by
  constructor
  · intro h
    have hh := h.image f.symm.toAffineMap
    have he : f.symm.toAffineMap '' (f '' K) = K := by
      ext x
      constructor
      · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
        change f.symm (f z) ∈ K
        rwa [AffineEquiv.symm_apply_apply]
      · intro hx
        exact ⟨f x,⟨x,hx,rfl⟩,f.symm_apply_apply x⟩
    exact he ▸ hh
  · intro h
    exact h.image f.toAffineMap

end PSDHighGirth

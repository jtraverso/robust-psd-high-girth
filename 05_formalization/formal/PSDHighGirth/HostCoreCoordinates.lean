import PSDHighGirth.PairingCoordinateEmbedding

noncomputable section
namespace PSDHighGirth.HostCoreCoordinates
open OAI.PerfectMatchingPSD InvolutionMatching Selectors Selectors.CoreAffineIso
  Graph Parameters HostEmbedding MatchingPolytope HostCompletionFace
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def completedPairing (n g : ℕ) (hg : 1≤g)
    (P : Pairing (CoreVertex n (selectorSpacing g))) : Pairing (Fin (hostSize n g)) :=
  Pairing.transport (hostEquiv n g) (Pairing.sum P (cyclePairing (even_exterior_order g hg)))

lemma completedPairing_preserves_core (n g : ℕ) (hg : 1≤g)
    (P : Pairing (CoreVertex n (selectorSpacing g))) (v : Fin (hostSize n g)) :
    v∈coreVertices n g ↔ (completedPairing n g hg P).partner v∈coreVertices n g := by
  obtain ⟨x,rfl⟩ := (hostEquiv n g).surjective v
  cases x with
  | inl x => simp [completedPairing,Pairing.transport,Pairing.sum]
  | inr x => simp [completedPairing,Pairing.transport,Pairing.sum]

/-- The actual edge matching induced by a native core pairing. -/
def corePart (n g : ℕ) (hg : 1≤g) (P : Pairing (CoreVertex n (selectorSpacing g))) :
    Finset (Edge (hostSize n g)) :=
  exteriorPart (coreVertices n g)ᶜ (completedPairing n g hg P)

lemma corePart_mem (n g : ℕ) (hg : 1≤g) (P : Pairing (CoreVertex n (selectorSpacing g)))
    (f : Edge (hostSize n g)) :
    f∈corePart n g hg P ↔ ∃ x y : CoreVertex n (selectorSpacing g),
      hostEquiv n g (Sum.inl x)=f.1.1 ∧ hostEquiv n g (Sum.inl y)=f.1.2 ∧ P.partner x=y := by
  simp only [corePart,exteriorPart,Finset.mem_filter,Finset.mem_compl,not_not,
    Pairing.mem_toPerfectMatching]
  constructor
  · rintro ⟨hp,h₁,h₂⟩
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h₁
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp h₂
    refine ⟨x,y,hx,hy,?_⟩
    rw [← hx,← hy] at hp
    simpa [completedPairing,Pairing.transport,Pairing.sum] using hp
  · rintro ⟨x,y,hx,hy,hp⟩
    refine ⟨?_,?_,?_⟩
    · rw [← hx,← hy]
      simpa [completedPairing,Pairing.transport,Pairing.sum] using hp
    · rw [← hx]
      exact inl_mem_coreVertices n g x
    · rw [← hy]
      exact inl_mem_coreVertices n g y

theorem corePart_perfect (n g : ℕ) (hg : 1≤g)
    (P : Pairing (CoreVertex n (selectorSpacing g)))
    (hP : ∀ x,(coreGraph n (selectorSpacing g)).Adj x (P.partner x)) :
    CorePerfect (coreVertices n g) (coreEdges n g) (corePart n g hg P) := by
  constructor
  · intro f hf
    obtain ⟨x,y,hx,hy,hp⟩ := (corePart_mem n g hg P f).mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,y,hx,hy,hp ▸ hP x⟩
  · intro v hv
    have hcomp : ∀ v : Fin (hostSize n g),
        v∈(coreVertices n g)ᶜ ↔ (completedPairing n g hg P).partner v∈(coreVertices n g)ᶜ := by
      intro v
      simp only [Finset.mem_compl]
      exact not_congr (completedPairing_preserves_core n g hg P v)
    have h := exteriorPart_perfect (coreVertices n g)ᶜ (completedPairing n g hg P) hcomp v
    simpa [corePart,hv] using h

theorem extension_pairing_incidence (n g : ℕ) (hg : 1≤g)
    (P : Pairing (CoreVertex n (selectorSpacing g))) :
    PairingCoordinates.extension (hostEquiv n g) (pairingMatrix P)=incidence (corePart n g hg P) := by
  funext f
  rw [PairingCoordinates.extension_pairing_apply]
  simp only [incidence,corePart_mem]
  split_ifs <;> rfl

theorem extension_graphPairingPolytope_subset (n g : ℕ) (hg : 1≤g) :
    PairingCoordinates.extension (hostEquiv n g) '' graphPairingPolytope
      (coreGraph n (selectorSpacing g)) ⊆ embeddedCorePolytope n g := by
  unfold graphPairingPolytope embeddedCorePolytope corePerfectPolytope
  rw [LinearMap.image_convexHull]
  apply convexHull_mono
  rintro a ⟨b,⟨P,hP,rfl⟩,rfl⟩
  exact ⟨corePart n g hg P,corePart_perfect n g hg P hP,
    (extension_pairing_incidence n g hg P).symm⟩

#print axioms extension_graphPairingPolytope_subset

end PSDHighGirth.HostCoreCoordinates

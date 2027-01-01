import PSDHighGirth.HostCoreCoordinates
import PSDHighGirth.HostCorePairing
import PSDHighGirth.CompleteMatchingCoordinates
import PSDHighGirth.HostCompletionFaceProperties
import PSDHighGirth.GraphReindex

/-! A complete coordinate-level isomorphism from PM(K_n) to the exposed face of
the full matching polytope of the cubic high-girth host. -/
noncomputable section
namespace PSDHighGirth.CompleteGraphHostFace
open OAI.PerfectMatchingPSD InvolutionMatching Selectors Selectors.CoreAffineIso
  Graph Parameters HostEmbedding MatchingPolytope HostCompletionFace
  HostCoreCoordinates CompleteMatchingCoordinates
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem extension_image_core (n g : ℕ) (hg : 1≤g) :
    PairingCoordinates.extension (hostEquiv n g) '' graphPairingPolytope
      (coreGraph n (selectorSpacing g))=embeddedCorePolytope n g := by
  apply Set.Subset.antisymm (extension_graphPairingPolytope_subset n g hg)
  apply convexHull_min ?_ ?_
  · rintro a ⟨M,hM,rfl⟩
    obtain ⟨P,hP,he⟩ := HostCorePairing.exists_pairing_of_corePerfect n g M hM
    exact ⟨pairingMatrix P,subset_convexHull ℝ _ ⟨P,hP,rfl⟩,he⟩
  · exact (convex_convexHull ℝ _).linear_image _

def baseToCore (n g : ℕ) (hn : 2≤n) :
    (Edge n → ℝ) →ₗ[ℝ] (Edge (hostSize n g) → ℝ) :=
  (PairingCoordinates.extension (hostEquiv n g)).comp
    ((embedding hn).comp (toMatrix n))

def coreToBase (n g : ℕ) (hn : 2≤n) :
    (Edge (hostSize n g) → ℝ) →ₗ[ℝ] (Edge n → ℝ) :=
  (toEdge n).comp ((projection hn).comp (PairingCoordinates.restriction (hostEquiv n g)))

theorem baseToCore_image (n g : ℕ) (hn : 2≤n) (hg : 4≤g) :
    baseToCore n g hn '' perfectMatchingPolytope n=embeddedCorePolytope n g := by
  change (fun x => PairingCoordinates.extension (hostEquiv n g) (embedding hn (toMatrix n x))) '' _=_
  rw [← Set.image_image (f:=toMatrix n) (g:=fun a => PairingCoordinates.extension (hostEquiv n g)
    (embedding hn a)),toMatrix_image]
  rw [← Set.image_image (f:=embedding hn) (g:=PairingCoordinates.extension (hostEquiv n g)),
    image_base_eq_core hn (spacing_pos hg),extension_image_core n g (by omega)]

theorem coreToBase_baseToCore (n g : ℕ) (hn : 2≤n) (hg : 4≤g)
    {x : Edge n → ℝ} (hx : x∈perfectMatchingPolytope n) :
    coreToBase n g hn (baseToCore n g hn x)=x := by
  have hm : toMatrix n x∈pairingPolytope (Fin n) := by
    rw [← toMatrix_image]
    exact ⟨x,hx,rfl⟩
  have hc : embedding (t:=selectorSpacing g) hn (toMatrix n x)∈
      graphPairingPolytope (coreGraph n (selectorSpacing g)) := by
    rw [← image_base_eq_core hn (spacing_pos hg)]
    exact ⟨toMatrix n x,hm,rfl⟩
  change toEdge n (projection hn (PairingCoordinates.restriction (hostEquiv n g)
    (PairingCoordinates.extension (hostEquiv n g) (embedding hn (toMatrix n x)))))=x
  rw [PairingCoordinates.restriction_extension_on_polytope _ hc,left_inverse hn hm,toEdge_toMatrix]

def faceEmbedding (n g : ℕ) (hn : 2≤n) (hg : 1≤g) (M : PerfectMatching n) :
    (Edge n → ℝ) →ᵃ[ℝ] (Edge (hostSize n g) → ℝ) :=
  (completionTranslation (reservoirEdges n g hn hg M)).toAffineMap.comp (baseToCore n g hn).toAffineMap

def faceProjection (n g : ℕ) (hn : 2≤n) (hg : 1≤g) (M : PerfectMatching n) :
    (Edge (hostSize n g) → ℝ) →ᵃ[ℝ] (Edge n → ℝ) :=
  (coreToBase n g hn).toAffineMap.comp
    (completionTranslation (reservoirEdges n g hn hg M)).symm.toAffineMap

theorem faceEmbedding_image (n g : ℕ) (hn : 2≤n) (hg : 4≤g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g (by omega)≤H)
    (M : PerfectMatching n) :
    faceEmbedding n g hn (by omega) M '' perfectMatchingPolytope n=
      polytope (finiteHost H) ∩ {x | keptWeight (coreEdges n g ∪
        reservoirEdges n g hn (by omega) M) x=(hostSize n g : ℝ)/2} := by
  change (fun x => completionTranslation (reservoirEdges n g hn (by omega) M)
    (baseToCore n g hn x)) '' _=_
  rw [← Set.image_image (f:=baseToCore n g hn),baseToCore_image n g hn hg]
  exact host_completion_face n g hn (by omega) a b H hH M

theorem face_left_inverse (n g : ℕ) (hn : 2≤n) (hg : 4≤g) (M : PerfectMatching n)
    {x : Edge n → ℝ} (hx : x∈perfectMatchingPolytope n) :
    faceProjection n g hn (by omega) M (faceEmbedding n g hn (by omega) M x)=x := by
  change coreToBase n g hn ((completionTranslation (reservoirEdges n g hn (by omega) M)).symm
    (completionTranslation (reservoirEdges n g hn (by omega) M) (baseToCore n g hn x)))=x
  rw [AffineEquiv.symm_apply_apply]
  exact coreToBase_baseToCore n g hn hg hx

/-- The usual edge-coordinate perfect-matching polytope of K_n is affinely
isomorphic to a concrete nonempty proper exposed face of the host matching
polytope. The two affine maps are supplied explicitly and verified on both sets. -/
theorem complete_graph_host_face_isomorphism (n g : ℕ) (hn : 2≤n) (hg : 4≤g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g (by omega)≤H)
    (M : PerfectMatching n) :
    let F := polytope (finiteHost H) ∩ {x | keptWeight (coreEdges n g ∪
      reservoirEdges n g hn (by omega) M) x=(hostSize n g : ℝ)/2}
    faceEmbedding n g hn (by omega) M '' perfectMatchingPolytope n=F ∧
    (∀ x∈perfectMatchingPolytope n,
      faceProjection n g hn (by omega) M (faceEmbedding n g hn (by omega) M x)=x) ∧
    (∀ y∈F,faceEmbedding n g hn (by omega) M (faceProjection n g hn (by omega) M y)=y) ∧
    (∀ y∈polytope (finiteHost H),keptWeight (coreEdges n g ∪
      reservoirEdges n g hn (by omega) M) y≤(hostSize n g : ℝ)/2) ∧
    F.Nonempty ∧ (0 : Edge (hostSize n g) → ℝ)∈polytope (finiteHost H) ∧
      (0 : Edge (hostSize n g) → ℝ)∉F := by
  let F := polytope (finiteHost H) ∩ {x | keptWeight (coreEdges n g ∪
    reservoirEdges n g hn (by omega) M) x=(hostSize n g : ℝ)/2}
  have himg := faceEmbedding_image n g hn hg a b H hH M
  refine ⟨himg,fun x hx => face_left_inverse n g hn hg M hx,?_,
    fun y hy => keptWeight_polytope_bound _ _ hy,
    host_completion_face_nonempty n g hn (by omega) a b H hH M,
    (host_completion_face_proper n g hn (by omega) H M).1,?_⟩
  · intro y hy
    rw [← himg] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [face_left_inverse n g hn hg M hx]
  · intro hzero
    exact (host_completion_face_proper n g hn (by omega) H M).2 hzero.2

/-- Structural universality with all inputs discharged: every even complete-graph
perfect-matching polytope occurs as a proper exposed face of a cubic graph with
any prescribed girth, retaining connectivity after every vertex deletion. -/
theorem exists_cubic_host_face (n g : ℕ) (hn : 4≤n) (heven : Even n) (hg : 4≤g) :
    ∃ H : SimpleGraph (Fin (hostSize n g)),
      (∀ v,H.degree v=3) ∧ GirthAtLeast H g ∧
      (∀ v,(H.induce {x | x≠v}).Connected) ∧
      ∃ (L : (Edge (hostSize n g) → ℝ) →ₗ[ℝ] ℝ)
        (E : (Edge n → ℝ) →ᵃ[ℝ] (Edge (hostSize n g) → ℝ))
        (R : (Edge (hostSize n g) → ℝ) →ᵃ[ℝ] (Edge n → ℝ)),
        E '' perfectMatchingPolytope n=polytope H ∩ {x | L x=(hostSize n g : ℝ)/2} ∧
        (∀ x∈perfectMatchingPolytope n,R (E x)=x) ∧
        (∀ y∈polytope H ∩ {x | L x=(hostSize n g : ℝ)/2},E (R y)=y) ∧
        (∀ y∈polytope H,L y≤(hostSize n g : ℝ)/2) ∧
        (polytope H ∩ {x | L x=(hostSize n g : ℝ)/2}).Nonempty ∧
        (0 : Edge (hostSize n g) → ℝ)∈polytope H ∧
        (0 : Edge (hostSize n g) → ℝ)∉polytope H ∩ {x | L x=(hostSize n g : ℝ)/2} := by
  obtain ⟨a,b,H,_,hprotected,hdegree,hgirth,hdeleted⟩ :=
    exists_high_girth_cubic_family n g hn heven hg
  have hn2 : 2≤n := by omega
  let M : PerfectMatching n := Classical.choice (perfectMatching_nonempty heven)
  refine ⟨finiteHost H,?_,?_,?_,keptWeight (coreEdges n g ∪
    reservoirEdges n g hn2 (by omega) M),faceEmbedding n g hn2 (by omega) M,
    faceProjection n g hn2 (by omega) M,?_⟩
  · intro v
    have hd := degree_comap_equiv (hostEquiv n g).symm H v
    have hc := hdegree ((hostEquiv n g).symm v)
    simp only [← SimpleGraph.ncard_neighborSet] at hd hc ⊢
    exact hd.trans hc
  · exact girthAtLeast_comap_equiv (hostEquiv n g).symm H hgirth
  · exact deleted_connected_comap_equiv (hostEquiv n g).symm H hdeleted
  · exact complete_graph_host_face_isomorphism n g hn2 hg a b H hprotected M

#print axioms complete_graph_host_face_isomorphism
#print axioms exists_cubic_host_face

end PSDHighGirth.CompleteGraphHostFace

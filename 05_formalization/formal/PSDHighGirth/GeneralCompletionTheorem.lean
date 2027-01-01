import PSDHighGirth.GeneralCoreCoordinates
import PSDHighGirth.Graph.AdditiveCompletion
import PSDHighGirth.GraphReindex
import PSDHighGirth.PerfectMatchingFace
import PSDHighGirth.HostCompletionFaceProperties

/-! The fully composed additive-completion lemma for an arbitrary finite core G.
All kept edges and exterior matching edges are constructed from G and its fresh
cycle. The source polytope is the actual pairing polytope of G. -/

noncomputable section
namespace PSDHighGirth.GeneralCompletion
open OAI.PerfectMatchingPSD InvolutionMatching Graph MatchingPolytope
open Selectors.CoreAffineIso GeneralCoreCoordinates
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def liftedPairing {N : ℕ} (e : (V ⊕ W) ≃ Fin N) (P : Pairing V) (Q : Pairing W) :
    Pairing (Fin N) := Pairing.transport e (Pairing.sum P Q)

private lemma inl_mem_core {N : ℕ} (e : (V ⊕ W) ≃ Fin N) (x : V) :
    e (Sum.inl x) ∈ coreVertices e :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

private lemma inr_not_mem_core {N : ℕ} (e : (V ⊕ W) ≃ Fin N) (x : W) :
    e (Sum.inr x) ∉ coreVertices e := by
  intro h
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp h
  have hh := e.injective hy
  cases hh

theorem liftedPairing_preserves_core {N : ℕ} (e : (V ⊕ W) ≃ Fin N)
    (P : Pairing V) (Q : Pairing W) (v : Fin N) :
    v ∈ coreVertices e ↔ (liftedPairing e P Q).partner v ∈ coreVertices e := by
  obtain ⟨x,rfl⟩ := e.surjective v
  cases x with
  | inl x => simp [liftedPairing,Pairing.transport,Pairing.sum,inl_mem_core]
  | inr x => simp [liftedPairing,Pairing.transport,Pairing.sum,inr_not_mem_core]

def exteriorMatching {N : ℕ} (e : (V ⊕ W) ≃ Fin N) (P : Pairing V) (Q : Pairing W) :
    Finset (Edge N) := exteriorPart (coreVertices e) (liftedPairing e P Q)

theorem exteriorMatching_perfect {N : ℕ} (e : (V ⊕ W) ≃ Fin N)
    (P : Pairing V) (Q : Pairing W) : ExteriorPerfect (coreVertices e) (exteriorMatching e P Q) :=
  exteriorPart_perfect _ _ (liftedPairing_preserves_core e P Q)

theorem coreEdges_supported {N : ℕ} (e : (V ⊕ W) ≃ Fin N) (G : SimpleGraph V)
    (H : SimpleGraph (V ⊕ W))
    (hG : ∀ x y, G.Adj x y → H.Adj (Sum.inl x) (Sum.inl y)) :
    ∀ f ∈ coreEdges e G, (H.comap e.symm).Adj f.1.1 f.1.2 := by
  intro f hf
  obtain ⟨x,y,hx,hy,hxy⟩ := (Finset.mem_filter.mp hf).2
  change H.Adj (e.symm f.1.1) (e.symm f.1.2)
  rw [← hx,← hy,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact hG x y hxy

theorem liftedPairing_supported {N : ℕ} (e : (V ⊕ W) ≃ Fin N)
    (H : SimpleGraph (V ⊕ W)) (P : Pairing V) (Q : Pairing W)
    (hP : ∀ x, H.Adj (Sum.inl x) (Sum.inl (P.partner x)))
    (hQ : ∀ x, H.Adj (Sum.inr x) (Sum.inr (Q.partner x))) :
    ∀ f ∈ (liftedPairing e P Q).toPerfectMatching.1,
      (H.comap e.symm).Adj f.1.1 f.1.2 := by
  intro f hf
  have hp := (Pairing.mem_toPerfectMatching (liftedPairing e P Q) f).mp hf
  have hadj : ∀ x, H.Adj x ((Pairing.sum P Q).partner x) := by
    intro x
    cases x with
    | inl x => exact hP x
    | inr x => exact hQ x
  change H.Adj (e.symm f.1.1) (e.symm f.1.2)
  rw [← hp]
  simpa only [liftedPairing,Pairing.transport,Equiv.symm_apply_apply] using hadj (e.symm f.1.1)

theorem exteriorMatching_supported {N : ℕ} (e : (V ⊕ W) ≃ Fin N)
    (H : SimpleGraph (V ⊕ W)) (P : Pairing V) (Q : Pairing W)
    (hP : ∀ x, H.Adj (Sum.inl x) (Sum.inl (P.partner x)))
    (hQ : ∀ x, H.Adj (Sum.inr x) (Sum.inr (Q.partner x))) :
    ∀ f ∈ exteriorMatching e P Q, (H.comap e.symm).Adj f.1.1 f.1.2 := by
  intro f hf
  exact liftedPairing_supported e H P Q hP hQ f (Finset.mem_filter.mp hf).1

def hostOrder (V : Type*) [Fintype V] (g : ℕ) := Fintype.card V+2^g

def generalHostEquiv (V : Type*) [Fintype V] (g : ℕ) :
    (V ⊕ Fin (2^g)) ≃ Fin (hostOrder V g) :=
  Fintype.equivFinOfCardEq (by simp [hostOrder])

def reservoirPairing (g : ℕ) (hg : 1≤g) : Pairing (Fin (2^g)) :=
  cyclePairing (HostEmbedding.even_exterior_order g hg)

theorem protected_connected (G : SimpleGraph V) (a b : V) (g : ℕ) (hg : 4≤g)
    (hG : G.Connected) : (exteriorProtectedGraph G a b g (by omega)).Connected := by
  let B := exteriorProtectedGraph G a b g (show 1≤g by omega)
  let f : G →g B := ⟨Sum.inl,fun h => Or.inl (Or.inl h)⟩
  let h : SimpleGraph.cycleGraph (2^g) →g B := ⟨Sum.inr,fun h => Or.inl (Or.inl h)⟩
  have hm : 3≤2^g := by have hp := Nat.lt_two_pow_self (n:=g); omega
  exact connected_of_two_images f h hG (cycleGraph_connected_of_three_le _ hm)
    (by intro z; cases z with
        | inl x => exact Or.inl ⟨x,rfl⟩
        | inr x => exact Or.inr ⟨x,rfl⟩)
    a (exteriorPortZero g) (twoBridgeGraph_first_adj _ _ _ _ _ _)

def faceEmbedding {N : ℕ} (e : (V ⊕ W) ≃ Fin N) (P₀ : Finset (Edge N)) :
    (V → V → ℝ) →ᵃ[ℝ] (Edge N → ℝ) :=
  (completionTranslation P₀).toAffineMap.comp (PairingCoordinates.extension e).toAffineMap

def faceProjection {N : ℕ} (e : (V ⊕ W) ≃ Fin N) (P₀ : Finset (Edge N)) :
    (Edge N → ℝ) →ᵃ[ℝ] (V → V → ℝ) :=
  (PairingCoordinates.restriction e).toAffineMap.comp (completionTranslation P₀).symm.toAffineMap

theorem face_left_inverse {N : ℕ} (e : (V ⊕ W) ≃ Fin N) (G : SimpleGraph V)
    (P₀ : Finset (Edge N)) {x : V → V → ℝ} (hx : x ∈ graphPairingPolytope G) :
    faceProjection e P₀ (faceEmbedding e P₀ x)=x := by
  change PairingCoordinates.restriction e ((completionTranslation P₀).symm
    (completionTranslation P₀ (PairingCoordinates.extension e x))) = x
  rw [AffineEquiv.symm_apply_apply]
  exact PairingCoordinates.restriction_extension_on_polytope e hx

theorem face_image {N : ℕ} (e : (V ⊕ W) ≃ Fin N) (G : SimpleGraph V)
    (H : SimpleGraph (V ⊕ W)) (P : Pairing V) (Q : Pairing W)
    (hP : ∀ x,G.Adj x (P.partner x))
    (hG : ∀ x y,G.Adj x y → H.Adj (Sum.inl x) (Sum.inl y))
    (hQ : ∀ x,H.Adj (Sum.inr x) (Sum.inr (Q.partner x))) :
    faceEmbedding e (exteriorMatching e P Q) '' graphPairingPolytope G =
      polytope (H.comap e.symm) ∩
        {x | keptWeight (coreEdges e G ∪ exteriorMatching e P Q) x=(N:ℝ)/2} := by
  change (fun x => completionTranslation (exteriorMatching e P Q)
    (PairingCoordinates.extension e x)) '' graphPairingPolytope G = _
  rw [← Set.image_image (f:=PairingCoordinates.extension e)
    (g:=completionTranslation (exteriorMatching e P Q)),
    extension_graphPairingPolytope_eq e G Q]
  exact completion_face_affine_image (H.comap e.symm) _ _ _ (coreEdges_inside e G)
    (exteriorMatching_perfect e P Q) (coreEdges_supported e G H hG)
    (exteriorMatching_supported e H P Q (fun x => hG x _ (hP x)) hQ)

theorem every_pairing_extends {N : ℕ} (e : (V ⊕ W) ≃ Fin N) (G : SimpleGraph V)
    (H : SimpleGraph (V ⊕ W)) (P : Pairing V) (Q : Pairing W)
    (hP : ∀ x,G.Adj x (P.partner x))
    (hG : ∀ x y,G.Adj x y → H.Adj (Sum.inl x) (Sum.inl y))
    (hQ : ∀ x,H.Adj (Sum.inr x) (Sum.inr (Q.partner x)))
    (P' : Pairing V) (hP' : ∀ x,G.Adj x (P'.partner x)) :
    ∃ M : PerfectMatching N,
      (∀ f∈M.1,(H.comap e.symm).Adj f.1.1 f.1.2) ∧
      incidence M.1 = PairingCoordinates.extension e (pairingMatrix P') +
        incidence (exteriorMatching e P Q) := by
  let M₀ := corePart e Q P'
  have hM₀ : CorePerfect (coreVertices e) (coreEdges e G) M₀ := corePart_perfect e G Q P' hP'
  let P₀ := exteriorMatching e P Q
  have hP₀ : ExteriorPerfect (coreVertices e) P₀ := exteriorMatching_perfect e P Q
  let M : PerfectMatching N := ⟨M₀ ∪ P₀,add_exterior_perfect (coreEdges_inside e G) hP₀ hM₀⟩
  refine ⟨M,?_,?_⟩
  · intro f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact coreEdges_supported e G H hG f (hM₀.1 hf)
    · exact exteriorMatching_supported e H P Q (fun x => hG x _ (hP x)) hQ f hf
  · change incidence (M₀ ∪ P₀) = _
    rw [incidence_union_disjoint ((core_exterior_disjoint (coreEdges_inside e G) hP₀).mono_left hM₀.1)]
    congr 1
    exact (extension_pairing_incidence e Q P').symm

/-- R04 Lemma 2.1 for every finite core graph. The source is the actual
perfect-pairing polytope of G; the host, its kept edges, its fixed exterior
matching, and both inverse affine maps are constructed in the proof. -/
theorem exists_general_completion (G : SimpleGraph V) (g : ℕ) (hg : 4≤g)
    (hEven : Even (Fintype.card V))
    (hdeg : ∀ v,G.degree v=2 ∨ G.degree v=3)
    (hGirth : GirthAtLeast G g) (hConn : G.Connected)
    (hDeleted : ∀ v,(G.induce {x | x≠v}).Connected)
    (hports : ∃ a b : V,a≠b ∧ G.degree a=2 ∧ G.degree b=2)
    (hPM : ∃ P : Pairing V,∀ x,G.Adj x (P.partner x)) :
    ∃ H : SimpleGraph (Fin (hostOrder V g)),
      (∀ v,H.degree v=3) ∧ GirthAtLeast H g ∧ H.Connected ∧
      (∀ v,(H.induce {x | x≠v}).Connected) ∧
      (∀ x y,G.Adj x y → H.Adj (generalHostEquiv V g (Sum.inl x))
        (generalHostEquiv V g (Sum.inl y))) ∧
      ∃ (P₀ : Finset (Edge (hostOrder V g)))
        (E : (V → V → ℝ) →ᵃ[ℝ] (Edge (hostOrder V g) → ℝ))
        (R : (Edge (hostOrder V g) → ℝ) →ᵃ[ℝ] (V → V → ℝ)),
        ExteriorPerfect (coreVertices (generalHostEquiv V g)) P₀ ∧
        (∀ f∈P₀,H.Adj f.1.1 f.1.2) ∧
        (∀ P : Pairing V,(∀ x,G.Adj x (P.partner x)) →
          ∃ M : PerfectMatching (hostOrder V g),
            (∀ f∈M.1,H.Adj f.1.1 f.1.2) ∧
            incidence M.1=PairingCoordinates.extension (generalHostEquiv V g) (pairingMatrix P)+incidence P₀) ∧
        E '' graphPairingPolytope G = polytope H ∩
          {x | keptWeight (coreEdges (generalHostEquiv V g) G ∪ P₀) x=(hostOrder V g:ℝ)/2} ∧
        E '' graphPairingPolytope G = graphPerfectPolytope H ∩
          {x | keptWeight (coreEdges (generalHostEquiv V g) G ∪ P₀) x=(hostOrder V g:ℝ)/2} ∧
        (∀ x∈graphPairingPolytope G,R (E x)=x) ∧
        (∀ y∈polytope H ∩
          {x | keptWeight (coreEdges (generalHostEquiv V g) G ∪ P₀) x=(hostOrder V g:ℝ)/2}, E (R y)=y) ∧
        (∀ y∈polytope H,keptWeight (coreEdges (generalHostEquiv V g) G ∪ P₀) y≤(hostOrder V g:ℝ)/2) ∧
        (polytope H ∩
          {x | keptWeight (coreEdges (generalHostEquiv V g) G ∪ P₀) x=(hostOrder V g:ℝ)/2}).Nonempty ∧
        (0 : Edge (hostOrder V g) → ℝ)∈polytope H ∧
        (0 : Edge (hostOrder V g) → ℝ)∉polytope H ∩
          {x | keptWeight (coreEdges (generalHostEquiv V g) G ∪ P₀) x=(hostOrder V g:ℝ)/2} := by
  obtain ⟨a,b,hab,ha,hb⟩ := hports
  obtain ⟨P,hP⟩ := hPM
  obtain ⟨H,hH,hdegree,hgirth,hdeleted⟩ := exists_additive_cubic_completion G a b g hg hab
    (by simpa only [← SimpleGraph.ncard_neighborSet] using ha)
    (by simpa only [← SimpleGraph.ncard_neighborSet] using hb)
    (by intro v; simpa only [← SimpleGraph.ncard_neighborSet] using hdeg v)
    hEven hGirth hConn hDeleted
  let e := generalHostEquiv V g
  let Q := reservoirPairing g (show 1≤g by omega)
  let J := H.comap e.symm
  let P₀ := exteriorMatching e P Q
  let E := faceEmbedding e P₀
  let R := faceProjection e P₀
  have hG : ∀ x y,G.Adj x y → H.Adj (Sum.inl x) (Sum.inl y) := by
    intro x y h
    exact hH (Or.inl (Or.inl h))
  have hQ : ∀ x,H.Adj (Sum.inr x) (Sum.inr (Q.partner x)) := by
    intro x
    apply hH
    exact Or.inl (Or.inl (cyclePairing_adj (HostEmbedding.even_exterior_order g (by omega)) x))
  have himg : E '' graphPairingPolytope G = polytope J ∩
      {x | keptWeight (coreEdges e G ∪ P₀) x=(hostOrder V g:ℝ)/2} :=
    face_image e G H P Q hP hG hQ
  have hleft : ∀ x∈graphPairingPolytope G,R (E x)=x :=
    fun x hx => face_left_inverse e G P₀ hx
  refine ⟨J,?_,?_,?_,?_,?_,?_⟩
  · intro v
    have hd := degree_comap_equiv e.symm H v
    have hc := hdegree (e.symm v)
    simp only [← SimpleGraph.ncard_neighborSet] at hd hc ⊢
    exact hd.trans hc
  · exact girthAtLeast_comap_equiv e.symm H hgirth
  · have hconnected := (protected_connected G a b g hg hConn).mono hH
    let f : H →g J := {
      toFun := e
      map_rel' := by intro x y h; simpa [J] using h }
    exact hconnected.map f e.surjective
  · exact deleted_connected_comap_equiv e.symm H hdeleted
  · intro x y h
    change H.Adj (e.symm (e (Sum.inl x))) (e.symm (e (Sum.inl y)))
    simpa only [Equiv.symm_apply_apply] using hG x y h
  · refine ⟨P₀,E,R,exteriorMatching_perfect e P Q,
      exteriorMatching_supported e H P Q (fun x => hG x _ (hP x)) hQ,
      ?_,himg,?_,hleft,?_,?_,?_,HostCompletionFace.zero_mem_matchingPolytope J,?_⟩
    · intro P' hP'
      exact every_pairing_extends e G H P Q hP hG hQ P' hP'
    · exact himg.trans (kept_perfect_face_eq J _)
    · intro y hy
      rw [← himg] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      rw [hleft x hx]
    · intro y hy
      exact keptWeight_polytope_bound J _ hy
    · have hx : pairingMatrix P ∈ graphPairingPolytope G :=
        subset_convexHull ℝ _ ⟨P,hP,rfl⟩
      exact ⟨E (pairingMatrix P),himg ▸ Set.mem_image_of_mem E hx⟩
    · intro hz
      have he := hz.2
      change keptWeight (coreEdges e G ∪ P₀) 0=(hostOrder V g:ℝ)/2 at he
      rw [map_zero] at he
      have hpos : (0:ℝ)<hostOrder V g := by unfold hostOrder; positivity
      linarith

#print axioms exists_general_completion

end PSDHighGirth.GeneralCompletion

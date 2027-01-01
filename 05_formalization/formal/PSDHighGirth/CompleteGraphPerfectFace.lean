import PSDHighGirth.CompleteGraphHostFace
import PSDHighGirth.PerfectMatchingFace

noncomputable section
namespace PSDHighGirth.CompleteGraphHostFace
open OAI.PerfectMatchingPSD InvolutionMatching Selectors Selectors.CoreAffineIso
  Graph Parameters HostEmbedding MatchingPolytope HostCompletionFace
  HostCoreCoordinates CompleteMatchingCoordinates
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem faceEmbedding_perfect_image (n g : ℕ) (hn : 2≤n) (hg : 4≤g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g (by omega)≤H)
    (M : PerfectMatching n) :
    faceEmbedding n g hn (by omega) M '' perfectMatchingPolytope n=
      graphPerfectPolytope (finiteHost H) ∩ {x | keptWeight (coreEdges n g ∪
        reservoirEdges n g hn (by omega) M) x=(hostSize n g : ℝ)/2} :=
  (faceEmbedding_image n g hn hg a b H hH M).trans (kept_perfect_face_eq _ _)

/-- The same two maps identify PM(K_n) with a nonempty exposed face of PM(H). -/
theorem complete_graph_perfect_host_face_isomorphism (n g : ℕ) (hn : 2≤n) (hg : 4≤g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g (by omega)≤H)
    (M : PerfectMatching n) :
    let F := graphPerfectPolytope (finiteHost H) ∩ {x | keptWeight (coreEdges n g ∪
      reservoirEdges n g hn (by omega) M) x=(hostSize n g : ℝ)/2}
    faceEmbedding n g hn (by omega) M '' perfectMatchingPolytope n=F ∧
    (∀ x∈perfectMatchingPolytope n,
      faceProjection n g hn (by omega) M (faceEmbedding n g hn (by omega) M x)=x) ∧
    (∀ y∈F,faceEmbedding n g hn (by omega) M (faceProjection n g hn (by omega) M y)=y) ∧
    (∀ y∈graphPerfectPolytope (finiteHost H),keptWeight (coreEdges n g ∪
      reservoirEdges n g hn (by omega) M) y≤(hostSize n g : ℝ)/2) ∧
    F.Nonempty := by
  have himg := faceEmbedding_perfect_image n g hn hg a b H hH M
  refine ⟨himg,fun x hx => face_left_inverse n g hn hg M hx,?_,
    fun y hy => keptWeight_graphPerfectPolytope_bound _ _ hy,?_⟩
  · intro y hy
    rw [← himg] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [face_left_inverse n g hn hg M hx]
  · rw [← kept_perfect_face_eq]
    exact host_completion_face_nonempty n g hn (by omega) a b H hH M

/-- A single cubic host has the two exact face realizations, with no structural
input beyond the even source order and prescribed girth. Properness is asserted
for the full matching-polytope face; the PM face is nonempty and exposed. -/
theorem exists_cubic_host_both_faces (n g : ℕ) (hn : 4≤n) (heven : Even n) (hg : 4≤g) :
    ∃ H : SimpleGraph (Fin (hostSize n g)),
      (∀ v,H.degree v=3) ∧ GirthAtLeast H g ∧
      (∀ v,(H.induce {x | x≠v}).Connected) ∧
      ∃ (L : (Edge (hostSize n g) → ℝ) →ₗ[ℝ] ℝ)
        (E : (Edge n → ℝ) →ᵃ[ℝ] (Edge (hostSize n g) → ℝ))
        (R : (Edge (hostSize n g) → ℝ) →ᵃ[ℝ] (Edge n → ℝ)),
        E '' perfectMatchingPolytope n=polytope H ∩ {x | L x=(hostSize n g : ℝ)/2} ∧
        E '' perfectMatchingPolytope n=graphPerfectPolytope H ∩ {x | L x=(hostSize n g : ℝ)/2} ∧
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
  · have hfull := complete_graph_host_face_isomorphism n g hn2 hg a b H hprotected M
    exact ⟨hfull.1,faceEmbedding_perfect_image n g hn2 hg a b H hprotected M,hfull.2⟩

#print axioms complete_graph_perfect_host_face_isomorphism
#print axioms exists_cubic_host_both_faces

end PSDHighGirth.CompleteGraphHostFace

import PSDHighGirth.CompletionAffineIso

noncomputable section
namespace PSDHighGirth.HostCompletionFace
open OAI.PerfectMatchingPSD InvolutionMatching Selectors Graph Parameters HostEmbedding MatchingPolytope

lemma reservoirEdges_independent (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (M M' : PerfectMatching n) : reservoirEdges n g hn hg M = reservoirEdges n g hn hg M' := by
  classical
  have hp (v : Fin (hostSize n g)) (hv : v ∉ coreVertices n g) :
      (transportedPairing n g hn hg M).partner v = (transportedPairing n g hn hg M').partner v := by
    obtain ⟨x,rfl⟩ := (hostEquiv n g).surjective v
    cases x with
    | inl x => exact False.elim (hv (inl_mem_coreVertices n g x))
    | inr x => simp [transportedPairing,Pairing.transport,nativePairing,Pairing.sum]
  ext e
  simp only [reservoirEdges,exteriorPart,Finset.mem_filter,Pairing.mem_toPerfectMatching]
  by_cases he : e.1.1 ∈ coreVertices n g
  · simp [he]
  · rw [hp e.1.1 he]

lemma hostMatching_kept (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (M : PerfectMatching n) :
    (hostMatching n g hn hg M).1 ⊆ coreEdges n g ∪ reservoirEdges n g hn hg M := by
  classical
  intro e he
  have hp : (transportedPairing n g hn hg M).partner e.1.1=e.1.2 :=
    ((transportedPairing n g hn hg M).mem_toPerfectMatching e).mp he
  obtain ⟨v,hv⟩ := (hostEquiv n g).surjective e.1.1
  have hy : e.1.2 = hostEquiv n g ((nativePairing n g hn hg M).partner v) := by
    rw [← hp,← hv]
    simp [transportedPairing,Pairing.transport]
  apply Finset.mem_union.mpr
  cases v with
  | inl x =>
    left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,x,(corePairing hn (toPairing M)).partner x,hv,?_,?_⟩
    · simpa only [nativePairing,Pairing.sum,Sum.map_inl] using hy.symm
    · exact corePairing_adjacent hn (toPairing M) x
  | inr x =>
    right
    apply Finset.mem_filter.mpr
    refine ⟨he,?_,?_⟩
    · rw [← hv]
      exact inr_not_mem_coreVertices n g x
    · rw [hy]
      simp only [nativePairing,Pairing.sum,Sum.map_inr,inr_not_mem_coreVertices,not_false_eq_true]

 theorem host_completion_face_nonempty (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g hg ≤ H)
    (M : PerfectMatching n) :
    (polytope (finiteHost H) ∩ {x | keptWeight (coreEdges n g ∪ reservoirEdges n g hn hg M) x =
      (hostSize n g:ℝ)/2}).Nonempty := by
  let P := hostMatching n g hn hg M
  have hp : IsMatching P.1 := fun v => (P.2 v).le
  refine ⟨incidence P.1,?_,?_⟩
  · exact incidence_mem_polytope (finiteHost H) P.1
      ⟨hp,hostMatching_edges n g hn hg a b H hH M⟩
  · exact (keptWeight_eq_iff _ P.1 hp).mpr ⟨P.2,hostMatching_kept n g hn hg M⟩

lemma zero_mem_matchingPolytope {n : ℕ} (G : SimpleGraph (Fin n)) :
    (0 : Edge n → ℝ) ∈ polytope G := by
  have hM : IsGraphMatching G ∅ := by
    constructor
    · intro v; simp
    · intro e he; simp at he
  have he : incidence (∅ : Finset (Edge n)) = (0 : Edge n → ℝ) := by
    funext e
    simp [incidence]
  rw [← he]
  exact incidence_mem_polytope G ∅ hM

lemma host_completion_face_proper (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (H : SimpleGraph (HostVertex n g)) (M : PerfectMatching n) :
    (0 : Edge (hostSize n g) → ℝ) ∈ polytope (finiteHost H) ∧
    (0 : Edge (hostSize n g) → ℝ) ∉
      {x | keptWeight (coreEdges n g ∪ reservoirEdges n g hn hg M) x = (hostSize n g:ℝ)/2} := by
  refine ⟨zero_mem_matchingPolytope _,?_⟩
  intro h
  change keptWeight _ 0 = _ at h
  rw [map_zero] at h
  have hnpos : (0:ℝ) < hostSize n g := by
    have hnat : 0 < hostSize n g := by dsimp [hostSize]; positivity
    exact_mod_cast hnat
  linarith

#print axioms reservoirEdges_independent
#print axioms host_completion_face_nonempty
#print axioms host_completion_face_proper
end PSDHighGirth.HostCompletionFace

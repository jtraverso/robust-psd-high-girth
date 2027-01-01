import PSDHighGirth.CompletionFace
import PSDHighGirth.HostEmbedding

noncomputable section
namespace PSDHighGirth.MatchingPolytope
open OAI.PerfectMatchingPSD InvolutionMatching

/-- The part of a pairing strictly outside the selected core. -/
def exteriorPart {n : ℕ} (S : Finset (Fin n)) (P : Pairing (Fin n)) : Finset (Edge n) := by
  classical
  exact P.toPerfectMatching.1.filter (fun e => e.1.1 ∉ S ∧ e.1.2 ∉ S)

lemma exteriorPart_perfect {n : ℕ} (S : Finset (Fin n)) (P : Pairing (Fin n))
    (hS : ∀ v, v ∈ S ↔ P.partner v ∈ S) : ExteriorPerfect S (exteriorPart S P) := by
  classical
  intro v
  by_cases hv : v ∈ S
  · rw [if_pos hv]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    simp only [incident, exteriorPart, Finset.mem_filter] at he
    rcases he.2 with h | h
    · exact he.1.2.1 (h ▸ hv)
    · exact he.1.2.2 (h ▸ hv)
  · rw [if_neg hv]
    have heq : incident (exteriorPart S P) v = incident P.toPerfectMatching.1 v := by
      ext e
      simp only [incident, exteriorPart, Finset.mem_filter]
      constructor
      · tauto
      · rintro ⟨he,hev⟩
        have hp := (P.mem_toPerfectMatching e).mp he
        have hiff : e.1.1 ∈ S ↔ e.1.2 ∈ S := by simpa only [hp] using hS e.1.1
        refine ⟨⟨he,?_⟩,hev⟩
        rcases hev with rfl | rfl <;> tauto
    rw [heq]
    exact P.toPerfectMatching.2 v

end PSDHighGirth.MatchingPolytope

namespace PSDHighGirth.HostCompletionFace
open OAI.PerfectMatchingPSD InvolutionMatching Selectors Graph Parameters HostEmbedding MatchingPolytope

/-- The actual core vertices, reindexed to the finite host vertex set. -/
def coreVertices (n g : ℕ) : Finset (Fin (hostSize n g)) := by
  classical
  exact Finset.univ.image (fun x : CoreVertex n (selectorSpacing g) => hostEquiv n g (Sum.inl x))

@[simp] lemma inl_mem_coreVertices (n g : ℕ) (x : CoreVertex n (selectorSpacing g)) :
    hostEquiv n g (Sum.inl x) ∈ coreVertices n g := by
  classical
  exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

@[simp] lemma inr_not_mem_coreVertices (n g : ℕ) (x : Fin (2^g)) :
    hostEquiv n g (Sum.inr x) ∉ coreVertices n g := by
  classical
  intro hx
  obtain ⟨y,_,he⟩ := Finset.mem_image.mp hx
  have hh := (hostEquiv n g).injective he
  cases hh

lemma coreVertices_card (n g : ℕ) : (coreVertices n g).card = coreOrder n g := by
  classical
  have hi : Function.Injective (fun x : CoreVertex n (selectorSpacing g) =>
      hostEquiv n g (Sum.inl x)) := fun x y h => Sum.inl_injective ((hostEquiv n g).injective h)
  rw [coreVertices, Finset.card_image_of_injective _ hi, Finset.card_univ, core_order]
  rfl

/-- Exactly the edges of the selector core, in host coordinates. -/
def coreEdges (n g : ℕ) : Finset (Edge (hostSize n g)) := by
  classical
  exact Finset.univ.filter (fun e => ∃ x y : CoreVertex n (selectorSpacing g),
    hostEquiv n g (Sum.inl x)=e.1.1 ∧ hostEquiv n g (Sum.inl y)=e.1.2 ∧
      (coreGraph n (selectorSpacing g)).Adj x y)

lemma coreEdges_inside (n g : ℕ) : EdgesInside (coreVertices n g) (coreEdges n g) := by
  classical
  intro e he
  obtain ⟨x,y,hx,hy,_⟩ := (Finset.mem_filter.mp he).2
  rw [← hx,← hy]
  exact ⟨inl_mem_coreVertices n g x,inl_mem_coreVertices n g y⟩

lemma coreEdges_adjacent (n g : ℕ) (hg : 1 ≤ g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g hg ≤ H)
    (e : Edge (hostSize n g)) (he : e ∈ coreEdges n g) :
    (finiteHost H).Adj e.1.1 e.1.2 := by
  classical
  obtain ⟨x,y,hx,hy,hxy⟩ := (Finset.mem_filter.mp he).2
  change H.Adj ((hostEquiv n g).symm e.1.1) ((hostEquiv n g).symm e.1.2)
  rw [← hx,← hy, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hH (Or.inl (Or.inl hxy))

def transportedPairing (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g) (M : PerfectMatching n) :
    Pairing (Fin (hostSize n g)) :=
  Pairing.transport (hostEquiv n g) (nativePairing n g hn hg M)

lemma transportedPairing_preserves_core (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (M : PerfectMatching n) (v : Fin (hostSize n g)) :
    v ∈ coreVertices n g ↔ (transportedPairing n g hn hg M).partner v ∈ coreVertices n g := by
  obtain ⟨x,rfl⟩ := (hostEquiv n g).surjective v
  cases x with
  | inl x => simp [transportedPairing, Pairing.transport, nativePairing, Pairing.sum]
  | inr x => simp [transportedPairing, Pairing.transport, nativePairing, Pairing.sum]

/-- A fixed perfect matching of the exterior cycle; the core part is discarded. -/
def reservoirEdges (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g) (M : PerfectMatching n) :
    Finset (Edge (hostSize n g)) := exteriorPart (coreVertices n g) (transportedPairing n g hn hg M)

lemma reservoirEdges_perfect (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g) (M : PerfectMatching n) :
    ExteriorPerfect (coreVertices n g) (reservoirEdges n g hn hg M) :=
  exteriorPart_perfect _ _ (transportedPairing_preserves_core n g hn hg M)

lemma reservoirEdges_adjacent (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g hg ≤ H)
    (M : PerfectMatching n) (e : Edge (hostSize n g))
    (he : e ∈ reservoirEdges n g hn hg M) : (finiteHost H).Adj e.1.1 e.1.2 := by
  have hmem := (Finset.mem_filter.mp he).1
  exact hostMatching_edges n g hn hg a b H hH M e hmem

/-- The core perfect-matching polytope embedded by zero exterior coordinates. -/
def embeddedCorePolytope (n g : ℕ) : Set (Edge (hostSize n g) → ℝ) :=
  corePerfectPolytope (coreVertices n g) (coreEdges n g)

/-- The exact affine face in the actual cubic completion. All degree, support and
perfect-matching facts are discharged by the concrete core and cycle construction. -/
theorem host_completion_face (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g hg ≤ H)
    (M : PerfectMatching n) :
    (completionTranslation (reservoirEdges n g hn hg M)) '' embeddedCorePolytope n g =
      polytope (finiteHost H) ∩ {x | keptWeight (coreEdges n g ∪ reservoirEdges n g hn hg M) x =
        (hostSize n g:ℝ)/2} := by
  exact completion_face_affine_image (finiteHost H) _ _ _ (coreEdges_inside n g)
    (reservoirEdges_perfect n g hn hg M) (coreEdges_adjacent n g hg a b H hH)
    (reservoirEdges_adjacent n g hn hg a b H hH M)

#print axioms host_completion_face
end PSDHighGirth.HostCompletionFace

import PSDHighGirth.HostCompletionFace

noncomputable section
namespace PSDHighGirth.MatchingPolytope
open OAI.PerfectMatchingPSD

/-- Restriction to the actual core edge coordinates. -/
def edgeRestriction {n : ℕ} (F : Finset (Edge n)) : (Edge n → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun x e := x e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Zero extension from the actual core edge coordinates. -/
def edgeExtension {n : ℕ} (F : Finset (Edge n)) : (F → ℝ) →ₗ[ℝ] (Edge n → ℝ) := by
  classical
  exact {
    toFun := fun x e => if he : e ∈ F then x ⟨e,he⟩ else 0
    map_add' := by intro x y; funext e; by_cases he : e ∈ F <;> simp [he]
    map_smul' := by intro a x; funext e; by_cases he : e ∈ F <;> simp [he] }

@[simp] lemma restriction_extension {n : ℕ} (F : Finset (Edge n)) (x : F → ℝ) :
    edgeRestriction F (edgeExtension F x) = x := by
  classical
  funext e
  simp [edgeRestriction,edgeExtension,e.property]

lemma corePerfectPolytope_supported {n : ℕ} (S : Finset (Fin n)) (F : Finset (Edge n))
    {x : Edge n → ℝ} (hx : x ∈ corePerfectPolytope S F) : ∀ e ∉ F, x e=0 := by
  classical
  apply convexHull_min (t := {x : Edge n → ℝ | ∀ e ∉ F, x e=0}) ?_ ?_ hx
  · rintro x ⟨M,hM,rfl⟩ e he
    have hne : e ∉ M := fun h => he (hM.1 h)
    simp [incidence,hne]
  · intro x hx y hy a b _ _ _ e he
    simp only [Pi.add_apply, Pi.smul_apply, hx e he, hy e he, smul_zero, add_zero]

lemma extension_restriction_on_core {n : ℕ} (S : Finset (Fin n)) (F : Finset (Edge n))
    {x : Edge n → ℝ} (hx : x ∈ corePerfectPolytope S F) :
    edgeExtension F (edgeRestriction F x) = x := by
  classical
  funext e
  by_cases he : e ∈ F
  · simp [edgeExtension,edgeRestriction,he]
  · simp [edgeExtension,he,corePerfectPolytope_supported S F hx e he]

/-- Perfect matchings expressed only on the core edge set F. -/
def intrinsicCorePolytope {n : ℕ} (S : Finset (Fin n)) (F : Finset (Edge n)) : Set (F → ℝ) :=
  convexHull ℝ {x | ∃ M, CorePerfect S F M ∧ edgeRestriction F (incidence M)=x}

lemma intrinsicCore_eq_restriction {n : ℕ} (S : Finset (Fin n)) (F : Finset (Edge n)) :
    intrinsicCorePolytope S F = edgeRestriction F '' corePerfectPolytope S F := by
  unfold intrinsicCorePolytope corePerfectPolytope
  change _ = (edgeRestriction F).toAffineMap '' convexHull ℝ _
  rw [(edgeRestriction F).toAffineMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨M,hM,rfl⟩
    exact ⟨incidence M,⟨M,hM,rfl⟩,rfl⟩
  · rintro ⟨y,⟨M,hM,rfl⟩,he⟩
    exact ⟨M,hM,he⟩

lemma extension_intrinsicCore {n : ℕ} (S : Finset (Fin n)) (F : Finset (Edge n)) :
    edgeExtension F '' intrinsicCorePolytope S F = corePerfectPolytope S F := by
  rw [intrinsicCore_eq_restriction, Set.image_image]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [Function.comp_apply, extension_restriction_on_core S F hy] using hy
  · intro hx
    exact ⟨x,hx,extension_restriction_on_core S F hx⟩

/-- The affine embedding x ↦ zeroExtension(x)+χ(P0). -/
def completionEmbedding {n : ℕ} (F P : Finset (Edge n)) :
    (F → ℝ) →ᵃ[ℝ] (Edge n → ℝ) :=
  (completionTranslation P).toAffineMap.comp (edgeExtension F).toAffineMap

/-- The affine inverse on the exposed face. -/
def completionProjection {n : ℕ} (F P : Finset (Edge n)) :
    (Edge n → ℝ) →ᵃ[ℝ] (F → ℝ) :=
  (edgeRestriction F).toAffineMap.comp (completionTranslation P).symm.toAffineMap

lemma completion_left_inverse {n : ℕ} (F P : Finset (Edge n)) (x : F → ℝ) :
    completionProjection F P (completionEmbedding F P x)=x := by
  change edgeRestriction F ((completionTranslation P).symm
    (completionTranslation P (edgeExtension F x))) = x
  rw [AffineEquiv.symm_apply_apply, restriction_extension]

 theorem completion_affine_isomorphism {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (F P : Finset (Edge n))
    (hF : EdgesInside S F) (hP : ExteriorPerfect S P)
    (hFG : ∀ e ∈ F, G.Adj e.1.1 e.1.2)
    (hPG : ∀ e ∈ P, G.Adj e.1.1 e.1.2) :
    completionEmbedding F P '' intrinsicCorePolytope S F =
      polytope G ∩ {x | keptWeight (F ∪ P) x = (n:ℝ)/2} ∧
    (∀ x, completionProjection F P (completionEmbedding F P x)=x) ∧
    (∀ y ∈ polytope G ∩ {x | keptWeight (F ∪ P) x = (n:ℝ)/2},
      completionEmbedding F P (completionProjection F P y)=y) := by
  have himg : completionEmbedding F P '' intrinsicCorePolytope S F =
      polytope G ∩ {x | keptWeight (F ∪ P) x = (n:ℝ)/2} := by
    change (fun x => completionTranslation P (edgeExtension F x)) '' intrinsicCorePolytope S F = _
    rw [← Set.image_image (f := edgeExtension F) (g := completionTranslation P),
      extension_intrinsicCore]
    exact completion_face_affine_image G S F P hF hP hFG hPG
  refine ⟨himg,completion_left_inverse F P,?_⟩
  intro y hy
  rw [← himg] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [completion_left_inverse]

end PSDHighGirth.MatchingPolytope

namespace PSDHighGirth.HostCompletionFace
open OAI.PerfectMatchingPSD InvolutionMatching Selectors Graph Parameters HostEmbedding MatchingPolytope

/-- Concrete affine isomorphism from the core PM polytope to the supporting face
of the full matching polytope of its cubic completion. -/
theorem host_completion_affine_isomorphism (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g hg ≤ H)
    (M : PerfectMatching n) :
    let F := coreEdges n g
    let P := reservoirEdges n g hn hg M
    completionEmbedding F P '' intrinsicCorePolytope (coreVertices n g) F =
      polytope (finiteHost H) ∩ {x | keptWeight (F ∪ P) x = (hostSize n g:ℝ)/2} ∧
    (∀ x, completionProjection F P (completionEmbedding F P x)=x) ∧
    (∀ y ∈ polytope (finiteHost H) ∩ {x | keptWeight (F ∪ P) x = (hostSize n g:ℝ)/2},
      completionEmbedding F P (completionProjection F P y)=y) := by
  exact completion_affine_isomorphism (finiteHost H) _ _ _ (coreEdges_inside n g)
    (reservoirEdges_perfect n g hn hg M) (coreEdges_adjacent n g hg a b H hH)
    (reservoirEdges_adjacent n g hn hg a b H hH M)

#print axioms host_completion_affine_isomorphism
end PSDHighGirth.HostCompletionFace

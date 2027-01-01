import PSDHighGirth.PairingCoordinateEmbedding

/-! The usual perfect-matching polytope of the complete graph, in one real
coordinate per edge, and its exact linear equivalence with pairing matrices. -/
noncomputable section
namespace PSDHighGirth.CompleteMatchingCoordinates
open OAI.PerfectMatchingPSD InvolutionMatching Selectors.CoreAffineIso
  MatchingPolytope PairingCoordinates
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def perfectMatchingPolytope (n : ℕ) : Set (Edge n → ℝ) :=
  convexHull ℝ {x | ∃ M : PerfectMatching n,incidence M.1=x}

def toEdge (n : ℕ) : (Fin n → Fin n → ℝ) →ₗ[ℝ] (Edge n → ℝ) :=
  extension (Equiv.sumEmpty (Fin n) Empty)

def toMatrix (n : ℕ) : (Edge n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) :=
  restriction (Equiv.sumEmpty (Fin n) Empty)

lemma toEdge_pairing {n : ℕ} (P : Pairing (Fin n)) :
    toEdge n (pairingMatrix P)=incidence P.toPerfectMatching.1 := by
  funext f
  simp [toEdge,extension,Equiv.sumEmpty,pairingMatrix,incidence,Pairing.mem_toPerfectMatching]

lemma pairingPolytope_symm {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : a∈pairingPolytope (Fin n)) : ∀ u v,a u v=a v u := by
  apply convexHull_min (t:={a : Fin n → Fin n → ℝ | ∀ u v,a u v=a v u}) ?_ ?_ ha
  · rintro a ⟨P,rfl⟩ u v
    exact pairingMatrix_symm P u v
  · intro a ha b hb s t _ _ _ u v
    simp only [Pi.add_apply,Pi.smul_apply,ha u v,hb u v]

lemma toMatrix_toEdge {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : a∈pairingPolytope (Fin n)) : toMatrix n (toEdge n a)=a :=
  restriction_extension _ a (pairingPolytope_symm ha) (pairingPolytope_diagonal ha)

lemma toEdge_toMatrix {n : ℕ} (a : Edge n → ℝ) : toEdge n (toMatrix n a)=a := by
  funext f
  simp [toEdge,toMatrix,extension,restriction,Equiv.sumEmpty,f.2]

theorem toEdge_image (n : ℕ) :
    toEdge n '' pairingPolytope (Fin n)=perfectMatchingPolytope n := by
  unfold pairingPolytope perfectMatchingPolytope
  rw [LinearMap.image_convexHull]
  congr 1
  ext a
  constructor
  · rintro ⟨b,⟨P,rfl⟩,rfl⟩
    exact ⟨P.toPerfectMatching,(toEdge_pairing P).symm⟩
  · rintro ⟨M,rfl⟩
    refine ⟨pairingMatrix (toPairing M),⟨toPairing M,rfl⟩,?_⟩
    rw [toEdge_pairing,toPerfectMatching_toPairing]

theorem toMatrix_image (n : ℕ) :
    toMatrix n '' perfectMatchingPolytope n=pairingPolytope (Fin n) := by
  rw [← toEdge_image,Set.image_image]
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    simpa only [Function.comp_apply,toMatrix_toEdge hb] using hb
  · intro ha
    exact ⟨a,ha,toMatrix_toEdge ha⟩

theorem complete_matching_coordinate_isomorphism (n : ℕ) :
    toMatrix n '' perfectMatchingPolytope n=pairingPolytope (Fin n) ∧
    (∀ a,toEdge n (toMatrix n a)=a) ∧
    (∀ b∈pairingPolytope (Fin n),toMatrix n (toEdge n b)=b) :=
  ⟨toMatrix_image n,toEdge_toMatrix,fun b hb => toMatrix_toEdge hb⟩

#print axioms complete_matching_coordinate_isomorphism

end PSDHighGirth.CompleteMatchingCoordinates

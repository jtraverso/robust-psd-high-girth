import PSDHighGirth.PaperIICorollaries
import PSDHighGirth.AffineLiftImages

/-! Transport of genuine affine PSD lifts and multiplicative approximations from
the intrinsic graph-edge space used by Paper II to ordered-pair coordinates. -/
namespace PSDHighGirth.PaperII
open OAI.PerfectMatchingPSD

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem intrinsic_matching_approximation {K : Set (G.edgeSet → ℝ)} {q : ℕ} (ε : ℝ)
    (hlift : HasAffinePSDLift K q)
    (hinner : _root_.MatchingPolytope.matchingPolytope G ⊆ K)
    (houter : K ⊆ (fun x => (1 + ε) • x) '' _root_.MatchingPolytope.matchingPolytope G) :
    HasAffinePSDLift (extendEdges G '' K) q ∧
    MatchingPolytope.polytope G ⊆ extendEdges G '' K ∧
    extendEdges G '' K ⊆
      (fun x : Edge n → ℝ => (1 + ε) • x) '' MatchingPolytope.polytope G := by
  refine ⟨hlift.image (extendEdges G).toAffineMap, ?_, ?_⟩
  · rw [← extend_matchingPolytope G]
    exact Set.image_mono hinner
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := houter hy
    refine ⟨extendEdges G z, ?_, ?_⟩
    · rw [← extend_matchingPolytope G]
      exact ⟨z, hz, rfl⟩
    · exact ((extendEdges G).map_smul (1 + ε) z).symm

theorem intrinsic_powered_approximation {g : ℕ} (hg : 4 ≤ g)
    (hG : Graph.GirthAtLeast G g) (r : ℝ) (hr : 2 ≤ r)
    {K : Set (G.edgeSet → ℝ)} {q : ℕ} (ε : ℝ)
    (hlift : HasAffinePSDLift K q)
    (hinner : convexHull ℝ (PSDEdmonds.powerVectors G r) ⊆ K)
    (houter : K ⊆ (fun x => (1 + ε) • x) ''
      convexHull ℝ (PSDEdmonds.powerVectors G r)) :
    HasAffinePSDLift (extendEdges G '' K) q ∧
    MatchingPolytope.polytope G ⊆ extendEdges G '' K ∧
    extendEdges G '' K ⊆
      (fun x : Edge n → ℝ => (1 + ε) • x) '' MatchingPolytope.polytope G := by
  have htriangle : PSDEdmonds.NoTriangle G :=
    fun _ _ _ hab hbc => Graph.no_triangle_of_girth hg hG hab hbc
  rw [PSDEdmonds.power_convexHull_eq_matchingPolytope G htriangle r hr] at hinner houter
  exact intrinsic_matching_approximation G ε hlift hinner houter

/-- Any rank lower bound proved in the common ordered-pair space therefore applies
to the original intrinsic edge-coordinate approximation, with the same PSD order. -/
theorem intrinsic_lower_bound_transfer {g : ℕ} (hg : 4 ≤ g)
    (hG : Graph.GirthAtLeast G g) (r : ℝ) (hr : 2 ≤ r) (ε : ℝ) (L : ℝ)
    (hbound : ∀ (K' : Set (Edge n → ℝ)) (q : ℕ), HasAffinePSDLift K' q →
      MatchingPolytope.polytope G ⊆ K' →
      K' ⊆ (fun x => (1 + ε) • x) '' MatchingPolytope.polytope G → L ≤ (q : ℝ))
    {K : Set (G.edgeSet → ℝ)} {q : ℕ} (hlift : HasAffinePSDLift K q)
    (hinner : convexHull ℝ (PSDEdmonds.powerVectors G r) ⊆ K)
    (houter : K ⊆ (fun x => (1 + ε) • x) ''
      convexHull ℝ (PSDEdmonds.powerVectors G r)) : L ≤ (q : ℝ) := by
  obtain ⟨hL, hI, hO⟩ := intrinsic_powered_approximation G hg hG r hr ε hlift hinner houter
  exact hbound (extendEdges G '' K) q hL hI hO

#print axioms intrinsic_matching_approximation
#print axioms intrinsic_powered_approximation
#print axioms intrinsic_lower_bound_transfer
end PSDHighGirth.PaperII

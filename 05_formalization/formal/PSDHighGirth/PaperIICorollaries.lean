import PSDHighGirth.PaperII
import PSDHighGirth.DegreeRelaxation
import PSDHighGirth.Graph.CubicCounts

namespace PSDHighGirth.PaperII
open OAI.PerfectMatchingPSD

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The degree LP, embedded in the same coordinates as the full matching polytope. -/
noncomputable def orderedDegreePolytope : Set (Edge n → ℝ) :=
  extendEdges G '' DegreeRelaxation.degreePolytope G

theorem orderedDegree_eq_affineConstraints : orderedDegreePolytope G =
    extendEdges G '' {x | ∀ i : G.edgeSet ⊕ Fin n,
      0 ≤ DegreeRelaxation.degreeConstraint G i x} := by
  rw [orderedDegreePolytope, DegreeRelaxation.degreePolytope_eq_constraints]

theorem ordered_degree_sandwich {g : ℕ} (hg : 2 ≤ g) (hG : Graph.GirthAtLeast G g) :
    MatchingPolytope.polytope G ⊆ orderedDegreePolytope G ∧
    orderedDegreePolytope G ⊆
      (fun x : Edge n → ℝ => (1 + 1 / ((g : ℝ) - 1)) • x) ''
        MatchingPolytope.polytope G := by
  constructor
  · intro x hx
    rw [← extend_matchingPolytope G] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, DegreeRelaxation.matching_subset_degree G hy, rfl⟩
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := DegreeRelaxation.degree_subset_scaled_matching G hg hG hy
    refine ⟨extendEdges G z, ?_, ?_⟩
    · rw [← extend_matchingPolytope G]
      exact ⟨z, hz, rfl⟩
    · change (1 + 1 / ((g : ℝ) - 1)) • extendEdges G z = extendEdges G y
      rw [← map_smul]
      exact congrArg (extendEdges G) hzy

/-- The powered-PSD identification and the coarse linear LP approximation hold
simultaneously on every cubic graph in the constructed high-girth family. -/
theorem cubic_power_and_degree_relaxation {g : ℕ} (hg : 4 ≤ g)
    (hG : Graph.GirthAtLeast G g) (hdegree : ∀ v, G.degree v = 3)
    (r : ℝ) (hr : 2 ≤ r) :
    convexHull ℝ (matrixPowerVectors G r) = MatchingPolytope.polytope G ∧
    MatchingPolytope.polytope G ⊆ orderedDegreePolytope G ∧
    orderedDegreePolytope G ⊆
      (fun x : Edge n → ℝ => (1 + 1 / ((g : ℝ) - 1)) • x) ''
        MatchingPolytope.polytope G ∧
    (1 : ℝ) / ((g : ℝ) - 1) ≤ 2 / (g : ℝ) ∧
    2 * Fintype.card (G.edgeSet ⊕ Fin n) = 5 * n := by
  have h2 : 2 ≤ g := by omega
  have hs := ordered_degree_sandwich G h2 hG
  refine ⟨matrix_power_convexHull_eq G hg hG r hr, hs.1, hs.2,
    DegreeRelaxation.relative_error_le_two_div h2, ?_⟩
  simpa only [Fintype.card_fin] using Graph.cubic_degree_constraint_count G hdegree

#print axioms ordered_degree_sandwich
#print axioms cubic_power_and_degree_relaxation
end PSDHighGirth.PaperII

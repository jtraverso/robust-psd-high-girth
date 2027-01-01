import PSDHighGirth.MatchingFace

/-! The kept-edge face is simultaneously an exposed face of the full matching
polytope and of the perfect-matching polytope of the same graph. -/

namespace PSDHighGirth.MatchingPolytope
open OAI.PerfectMatchingPSD

noncomputable def graphPerfectPolytope {n : ℕ} (G : SimpleGraph (Fin n)) :
    Set (Edge n → ℝ) :=
  convexHull ℝ {x | ∃ M : Finset (Edge n),
    IsGraphMatching G M ∧ IsPerfectMatching M ∧ incidence M=x}

theorem graphPerfectPolytope_subset {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphPerfectPolytope G ⊆ polytope G := by
  apply convexHull_mono
  rintro x ⟨M,hM,hperfect,rfl⟩
  exact ⟨M,hM,rfl⟩

theorem kept_perfect_face_eq {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Edge n)) :
    polytope G ∩ {x | keptWeight F x=(n:ℝ)/2} =
      graphPerfectPolytope G ∩ {x | keptWeight F x=(n:ℝ)/2} := by
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨?_,hx.2⟩
    rw [kept_edges_face] at hx
    apply convexHull_mono ?_ hx
    rintro y ⟨M,hM,hperfect,hkeep,rfl⟩
    exact ⟨M,hM,hperfect,rfl⟩
  · intro x hx
    exact ⟨graphPerfectPolytope_subset G hx.1,hx.2⟩

theorem graphPerfectPolytope_cardinality_face {n : ℕ} (G : SimpleGraph (Fin n)) :
    polytope G ∩ {x | keptWeight Finset.univ x=(n:ℝ)/2} = graphPerfectPolytope G := by
  rw [kept_edges_face]
  unfold graphPerfectPolytope
  congr 1
  ext x
  constructor
  · rintro ⟨M,hM,hperfect,hkeep,rfl⟩
    exact ⟨M,hM,hperfect,rfl⟩
  · rintro ⟨M,hM,hperfect,rfl⟩
    exact ⟨M,hM,hperfect,Finset.subset_univ _,rfl⟩

theorem keptWeight_graphPerfectPolytope_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Edge n)) {x : Edge n → ℝ} (hx : x ∈ graphPerfectPolytope G) :
    keptWeight F x ≤ (n:ℝ)/2 :=
  keptWeight_polytope_bound G F (graphPerfectPolytope_subset G hx)

#print axioms kept_perfect_face_eq
#print axioms graphPerfectPolytope_cardinality_face

end PSDHighGirth.MatchingPolytope

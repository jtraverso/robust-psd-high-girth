import PSDHighGirth.Graph.Augmentation
import PSDHighGirth.Graph.DegreeParity

namespace PSDHighGirth.Graph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

namespace PartialMatching

/-- Each augmentation covers two more vertices. Induction on half the remaining
deficit proves global termination, rather than assuming a completed matching. -/
theorem complete_by_augmentation (B : SimpleGraph V)
    (g : ℕ) (hg : 4 ≤ g) (C : Finset V) (p q : V)
    (hB : ∀ v, B.degree v = 2 ∨ B.degree v = 3)
    (hC : C.card = 2 ^ g)
    (hCdeg : ∀ w ∈ C, w ≠ p → w ≠ q → B.degree w = 2) (k : ℕ) :
    ∀ M : PartialMatching V,
      Disjoint B M.toSimpleGraph →
      (∀ v, M.Covered v → B.degree v = 2) →
      GirthAtLeast (B ⊔ M.toSimpleGraph) g →
      M.coveredFinset.card + 2 * k = (degreeTwoFinset B).card →
      ∃ R : PartialMatching V,
        Disjoint B R.toSimpleGraph ∧
        (∀ v, R.Covered v → B.degree v = 2) ∧
        GirthAtLeast (B ⊔ R.toSimpleGraph) g ∧
        R.coveredFinset.card = (degreeTwoFinset B).card := by
  induction k with
  | zero =>
      intro M hdisj hsupp hgirth hcard
      exact ⟨M, hdisj, hsupp, hgirth, by simpa using hcard⟩
  | succ k ih =>
      intro M hdisj hsupp hgirth hcard
      obtain ⟨a, b, hab, haB, hbB, ha, hb⟩ :=
        M.exists_two_uncovered_of_card B hsupp (by omega)
      obtain ⟨M', hdisj', hsupp', hgirth', hcard'⟩ :=
        M.exists_safe_augmentation B g hg C p q a b hB hC hCdeg hdisj hsupp hgirth
          ha hb hab haB hbB
      exact ih M' hdisj' hsupp' hgirth' (by omega)

theorem cubic_of_full_coverage (M : PartialMatching V) (B : SimpleGraph V)
    (hB : ∀ v, B.degree v = 2 ∨ B.degree v = 3)
    (hdisj : Disjoint B M.toSimpleGraph)
    (hsupport : ∀ v, M.Covered v → B.degree v = 2)
    (hcard : M.coveredFinset.card = (degreeTwoFinset B).card) :
    ∀ v, (B ⊔ M.toSimpleGraph).degree v = 3 := by
  have heq : M.coveredFinset = degreeTwoFinset B :=
    Finset.eq_of_subset_of_card_le (M.coveredFinset_subset_degreeTwoFinset B hsupport) hcard.ge
  intro v
  rw [M.protected_union_degree B hdisj]
  cases hm : M.mate v with
  | none =>
      rw [M.degree_of_uncovered hm, Nat.add_zero]
      rcases hB v with hv | hv
      · have hvM : M.Covered v := (M.mem_coveredFinset v).mp
          (by rw [heq]; exact (mem_degreeTwoFinset B v).mpr hv)
        obtain ⟨w, hw⟩ := hvM
        simp [hm] at hw
      · exact hv
  | some w => rw [hsupport v ⟨w,hm⟩, M.degree_of_mate hm]

end PartialMatching

/-- A graph of degrees two and three with an exponentially sized reservoir admits
a cubic supergraph on the same vertex type. All newly added edges form a matching.
The proof constructs safe augmentations and terminates by finite induction. -/
theorem exists_cubic_extension_of_reservoir (B : SimpleGraph V)
    (g : ℕ) (hg : 4 ≤ g) (C : Finset V) (p q : V)
    (hB : ∀ v, B.degree v = 2 ∨ B.degree v = 3)
    (hN : Even (Fintype.card V)) (hBgirth : GirthAtLeast B g)
    (hC : C.card = 2 ^ g)
    (hCdeg : ∀ w ∈ C, w ≠ p → w ≠ q → B.degree w = 2) :
    ∃ R : PartialMatching V,
      Disjoint B R.toSimpleGraph ∧
      (∀ v, (B ⊔ R.toSimpleGraph).degree v = 3) ∧
      GirthAtLeast (B ⊔ R.toSimpleGraph) g ∧
      (∀ v, R.Covered v ↔ B.degree v = 2) := by
  classical
  obtain ⟨k, hk⟩ := degreeTwoFinset_card_even B hB hN
  obtain ⟨R, hdisj, hsupp, hgirth, hcard⟩ :=
    PartialMatching.complete_by_augmentation B g hg C p q hB hC hCdeg k PartialMatching.empty
      (by simp)
      (by intro v hv; obtain ⟨w, hw⟩ := hv; simp at hw)
      (by simpa using hBgirth)
      (by simp only [PartialMatching.empty_coveredFinset, Finset.card_empty]; omega)
  refine ⟨R, hdisj, R.cubic_of_full_coverage B hB hdisj hsupp hcard, hgirth, ?_⟩
  have heq : R.coveredFinset = degreeTwoFinset B :=
    Finset.eq_of_subset_of_card_le (R.coveredFinset_subset_degreeTwoFinset B hsupp) hcard.ge
  intro v
  rw [← R.mem_coveredFinset, heq, mem_degreeTwoFinset]

/-- The completion also preserves connectivity after deleting any vertex, because
every protected edge is retained throughout the augmentation process. -/
theorem exists_cubic_two_connected_extension_of_reservoir (B : SimpleGraph V)
    (g : ℕ) (hg : 4 ≤ g) (C : Finset V) (p q : V)
    (hB : ∀ v, B.degree v = 2 ∨ B.degree v = 3)
    (hN : Even (Fintype.card V)) (hBgirth : GirthAtLeast B g)
    (hC : C.card = 2 ^ g)
    (hCdeg : ∀ w ∈ C, w ≠ p → w ≠ q → B.degree w = 2)
    (hconn : ∀ v : V, (B.induce {x | x ≠ v}).Connected) :
    ∃ H : SimpleGraph V,
      B ≤ H ∧ (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
      (∀ v : V, (H.induce {x | x ≠ v}).Connected) := by
  obtain ⟨R, _hdisj, hdeg, hgirth, _hsupp⟩ :=
    exists_cubic_extension_of_reservoir B g hg C p q hB hN hBgirth hC hCdeg
  exact ⟨B ⊔ R.toSimpleGraph, le_sup_left,
    (by intro v; simpa only [← SimpleGraph.ncard_neighborSet] using hdeg v), hgirth,
    R.preserves_vertex_deleted_connectivity B hconn⟩

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.PartialMatching.complete_by_augmentation
#print axioms PSDHighGirth.Graph.exists_cubic_extension_of_reservoir
#print axioms PSDHighGirth.Graph.exists_cubic_two_connected_extension_of_reservoir

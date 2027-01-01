import PSDHighGirth.Graph.ProtectedInvariant
import PSDHighGirth.Graph.RemoteVertex
import PSDHighGirth.Graph.EdgeGirth

namespace PSDHighGirth.Graph.PartialMatching

open SimpleGraph

universe u
variable {V : Type u}

theorem protected_insert_subgraph (M : PartialMatching V) (B : SimpleGraph V)
    (a w : V) (haw : a ≠ w) (ha : M.mate a = none) (hw : M.mate w = none) :
    B ⊔ (M.insert a w haw ha hw).toSimpleGraph ≤
      (B ⊔ M.toSimpleGraph) ⊔ SimpleGraph.edge a w := by
  classical
  intro x z hxz
  rcases hxz with hB | hM
  · exact Or.inl (Or.inl hB)
  · change (M.insert a w haw ha hw).mate x = some z at hM
    by_cases hxa : x = a
    · subst x
      rw [M.insert_mate_left a w haw ha hw] at hM
      have hz := Option.some.inj hM
      subst z
      exact Or.inr ((SimpleGraph.edge_adj a w a w).mpr ⟨Or.inl ⟨rfl,rfl⟩, haw⟩)
    · by_cases hxw : x = w
      · subst x
        rw [M.insert_mate_right a w haw ha hw] at hM
        have hz := Option.some.inj hM
        subst z
        exact Or.inr ((SimpleGraph.edge_adj a w w a).mpr ⟨Or.inr ⟨rfl,rfl⟩, haw.symm⟩)
      · rw [M.insert_mate_other a w haw ha hw hxa hxw] at hM
        exact Or.inl (Or.inr hM)

theorem protected_switch_subgraph (M : PartialMatching V) (B : SimpleGraph V)
    (a b w y : V) (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) (hdisj : Disjoint B M.toSimpleGraph) :
    B ⊔ (M.switch a b w y hab ha hb hwy).toSimpleGraph ≤
      (((B ⊔ M.toSimpleGraph).deleteEdges {s(w, y)}) ⊔ SimpleGraph.edge a w) ⊔
        SimpleGraph.edge b y := by
  classical
  have haw := (M.uncovered_ne_endpoint ha hwy).1
  have hby := (M.uncovered_ne_endpoint hb hwy).2
  have hnBwy : ¬B.Adj w y := fun h => SimpleGraph.disjoint_left.mp hdisj w y h hwy
  intro x z hxz
  rcases hxz with hB | hM
  · apply Or.inl; apply Or.inl
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨Or.inl hB, ?_⟩
    change s(x,z) ≠ s(w,y)
    intro heq
    have he : s(w,y) ∈ B.edgeSet := by rw [← heq]; exact hB
    exact hnBwy he
  · change (M.switch a b w y hab ha hb hwy).mate x = some z at hM
    by_cases hxa : x = a
    · subst x
      rw [M.switch_mate_left a b w y hab ha hb hwy] at hM
      have hz := Option.some.inj hM
      subst z
      exact Or.inl (Or.inr ((SimpleGraph.edge_adj a w a w).mpr ⟨Or.inl ⟨rfl,rfl⟩, haw⟩))
    · by_cases hxb : x = b
      · subst x
        rw [M.switch_mate_second a b w y hab ha hb hwy] at hM
        have hz := Option.some.inj hM
        subst z
        exact Or.inr ((SimpleGraph.edge_adj b y b y).mpr ⟨Or.inl ⟨rfl,rfl⟩, hby⟩)
      · by_cases hxw : x = w
        · subst x
          rw [M.switch_mate_old_left a b w y hab ha hb hwy] at hM
          have hz := Option.some.inj hM
          subst z
          exact Or.inl (Or.inr ((SimpleGraph.edge_adj a w w a).mpr ⟨Or.inr ⟨rfl,rfl⟩, haw.symm⟩))
        · by_cases hxy : x = y
          · subst x
            rw [M.switch_mate_old_right a b w y hab ha hb hwy] at hM
            have hz := Option.some.inj hM
            subst z
            exact Or.inr ((SimpleGraph.edge_adj b y y b).mpr ⟨Or.inr ⟨rfl,rfl⟩, hby.symm⟩)
          · rw [M.switch_mate_other a b w y hab ha hb hwy hxa hxb hxw hxy] at hM
            apply Or.inl; apply Or.inl
            apply SimpleGraph.deleteEdges_adj.mpr
            refine ⟨Or.inr hM, ?_⟩
            simp only [Set.mem_singleton_iff, Sym2.eq_iff]
            rintro (⟨hx, _⟩ | ⟨hx, _⟩)
            · exact hxw hx
            · exact hxy hx

variable [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

/-- A concrete safe augmentation exists whenever two protected-degree-two
vertices remain uncovered and the reservoir has exactly 2^g vertices. -/
theorem exists_safe_augmentation (M : PartialMatching V) (B : SimpleGraph V)
    (g : ℕ) (hg : 4 ≤ g) (C : Finset V) (p q a b : V)
    (hB : ∀ v, B.degree v = 2 ∨ B.degree v = 3)
    (hC : C.card = 2 ^ g)
    (hCdeg : ∀ w ∈ C, w ≠ p → w ≠ q → B.degree w = 2)
    (hdisj : Disjoint B M.toSimpleGraph)
    (hsupport : ∀ v, M.Covered v → B.degree v = 2)
    (hgirth : GirthAtLeast (B ⊔ M.toSimpleGraph) g)
    (ha : M.mate a = none) (hb : M.mate b = none) (hab : a ≠ b)
    (haB : B.degree a = 2) (hbB : B.degree b = 2) :
    ∃ M' : PartialMatching V,
      Disjoint B M'.toSimpleGraph ∧
      (∀ v, M'.Covered v → B.degree v = 2) ∧
      GirthAtLeast (B ⊔ M'.toSimpleGraph) g ∧
      M'.coveredFinset.card = M.coveredFinset.card + 2 := by
  classical
  let J := B ⊔ M.toSimpleGraph
  have hdeg : ∀ v, J.degree v ≤ 3 := by
    intro v
    rcases M.protected_union_degree_two_or_three B hB hdisj hsupport v with h | h
    · change (B ⊔ M.toSimpleGraph).degree v ≤ 3
      omega
    · change (B ⊔ M.toSimpleGraph).degree v ≤ 3
      omega
  have haJ : J.degree a ≤ 2 := by
    have heq := (M.protected_union_deficient_iff B hdisj hsupport a).mpr ⟨haB, ha⟩
    change (B ⊔ M.toSimpleGraph).degree a ≤ 2
    omega
  have hbJ : J.degree b ≤ 2 := by
    have heq := (M.protected_union_deficient_iff B hdisj hsupport b).mpr ⟨hbB, hb⟩
    change (B ⊔ M.toSimpleGraph).degree b ≤ 2
    omega
  obtain ⟨w, hwC, hawFar, hbyFar, hwp, hwq⟩ :=
    exists_remote_vertex J M a b p q C g hg
      (by intro v; simpa only [← SimpleGraph.ncard_neighborSet] using hdeg v)
      (by simpa only [← SimpleGraph.ncard_neighborSet] using haJ)
      (by simpa only [← SimpleGraph.ncard_neighborSet] using hbJ) hb hC
  have haw : a ≠ w := ne_of_walk_bound (by omega) hawFar
  have hnawJ : ¬J.Adj a w := not_adj_of_walk_bound (by omega) hawFar
  have hnawB : ¬B.Adj a w := fun h => hnawJ (Or.inl h)
  have hwB : B.degree w = 2 := hCdeg w hwC hwp hwq
  cases hw : M.mate w with
  | none =>
      refine ⟨M.insert a w haw ha hw, M.insert_disjoint_protected B a w haw ha hw hdisj hnawB,
        ?_, ?_, M.coveredFinset_insert_card a w haw ha hw⟩
      · intro v hv
        rcases (M.covered_insert a w haw ha hw v).mp hv with rfl | rfl | hv
        · exact haB
        · exact hwB
        · exact hsupport v hv
      · exact girthAtLeast_mono (M.protected_insert_subgraph B a w haw ha hw)
          (girthAtLeast_add_edge hgirth hnawJ hawFar)
  | some y =>
      have hbyF := hbyFar y hw
      have hnbyJ : ¬J.Adj b y := not_adj_of_walk_bound (by omega) hbyF
      have hnbyB : ¬B.Adj b y := fun h => hnbyJ (Or.inl h)
      refine ⟨M.switch a b w y hab ha hb hw,
        M.switch_disjoint_protected B a b w y hab ha hb hw hdisj hnawB hnbyB,
        ?_, ?_, M.coveredFinset_switch_card a b w y hab ha hb hw⟩
      · intro v hv
        rcases (M.covered_switch a b w y hab ha hb hw v).mp hv with hv | rfl | rfl
        · exact hsupport v hv
        · exact haB
        · exact hbB
      · exact girthAtLeast_mono (M.protected_switch_subgraph B a b w y hab ha hb hw hdisj)
          (girthAtLeast_switch_edges hg hgirth (Or.inr hw) hawFar hbyF)

end PSDHighGirth.Graph.PartialMatching

#print axioms PSDHighGirth.Graph.PartialMatching.protected_switch_subgraph
#print axioms PSDHighGirth.Graph.PartialMatching.exists_safe_augmentation

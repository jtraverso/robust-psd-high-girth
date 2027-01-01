import PSDHighGirth.Graph.MatchingGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace PSDHighGirth.Graph.PartialMatching

universe u
variable {V : Type u}

theorem insert_disjoint_protected (M : PartialMatching V) (B : SimpleGraph V)
    (a w : V) (haw : a ≠ w) (ha : M.mate a = none) (hw : M.mate w = none)
    (hdisj : Disjoint B M.toSimpleGraph) (hnew : ¬B.Adj a w) :
    Disjoint B (M.insert a w haw ha hw).toSimpleGraph := by
  classical
  apply SimpleGraph.disjoint_left.mpr
  intro x z hB hxz
  change (M.insert a w haw ha hw).mate x = some z at hxz
  by_cases hxa : x = a
  · subst x
    rw [M.insert_mate_left a w haw ha hw] at hxz
    have hwz := Option.some.inj hxz
    subst z
    exact hnew hB
  · by_cases hxw : x = w
    · subst x
      rw [M.insert_mate_right a w haw ha hw] at hxz
      have haz := Option.some.inj hxz
      subst z
      exact hnew hB.symm
    · rw [M.insert_mate_other a w haw ha hw hxa hxw] at hxz
      exact SimpleGraph.disjoint_left.mp hdisj x z hB hxz

theorem switch_disjoint_protected (M : PartialMatching V) (B : SimpleGraph V)
    (a b w y : V) (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) (hdisj : Disjoint B M.toSimpleGraph)
    (haw : ¬B.Adj a w) (hby : ¬B.Adj b y) :
    Disjoint B (M.switch a b w y hab ha hb hwy).toSimpleGraph := by
  classical
  apply SimpleGraph.disjoint_left.mpr
  intro x z hB hxz
  change (M.switch a b w y hab ha hb hwy).mate x = some z at hxz
  by_cases hxa : x = a
  · subst x
    rw [M.switch_mate_left a b w y hab ha hb hwy] at hxz
    have hz := Option.some.inj hxz
    subst z
    exact haw hB
  · by_cases hxb : x = b
    · subst x
      rw [M.switch_mate_second a b w y hab ha hb hwy] at hxz
      have hz := Option.some.inj hxz
      subst z
      exact hby hB
    · by_cases hxw : x = w
      · subst x
        rw [M.switch_mate_old_left a b w y hab ha hb hwy] at hxz
        have hz := Option.some.inj hxz
        subst z
        exact haw hB.symm
      · by_cases hxy : x = y
        · subst x
          rw [M.switch_mate_old_right a b w y hab ha hb hwy] at hxz
          have hz := Option.some.inj hxz
          subst z
          exact hby hB.symm
        · rw [M.switch_mate_other a b w y hab ha hb hwy hxa hxb hxw hxy] at hxz
          exact SimpleGraph.disjoint_left.mp hdisj x z hB hxz

theorem preserves_vertex_deleted_connectivity (M : PartialMatching V) (B : SimpleGraph V)
    (hB : ∀ v : V, (B.induce {x | x ≠ v}).Connected) :
    ∀ v : V, ((B ⊔ M.toSimpleGraph).induce {x | x ≠ v}).Connected := by
  intro v
  apply SimpleGraph.Connected.mono (G := B.induce {x | x ≠ v}) ?_ (hB v)
  intro x y hxy
  exact Or.inl hxy

end PSDHighGirth.Graph.PartialMatching

#print axioms PSDHighGirth.Graph.PartialMatching.switch_disjoint_protected
#print axioms PSDHighGirth.Graph.PartialMatching.preserves_vertex_deleted_connectivity

import PSDHighGirth.Graph.CompletionSteps
import PSDHighGirth.Graph.HighGirthFamily
import PSDHighGirth.Selectors.CoreCount

set_option backward.isDefEq.respectTransparency false

namespace PSDHighGirth.Graph
open SimpleGraph Selectors Parameters
attribute [local instance] Classical.propDecidable

theorem core_degreeTwo_deficit {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    (degreeTwoFinset (coreGraph n (selectorSpacing g))).card = deficit n g := by
  have ht : 0 < selectorSpacing g := spacing_pos hg
  have h := degree_two_vertices_count hn ht
  simpa only [degreeTwoFinset, deficit, coreOrder, selectorLength,
    ← SimpleGraph.ncard_neighborSet] using h

theorem core_completion_steps {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    completionSteps (coreGraph n (selectorSpacing g)) g = (deficit n g + 2 ^ g - 4) / 2 := by
  rw [completionSteps, core_degreeTwo_deficit hn hg]

/-- The exact advertised trace for the actual uniformly spaced selector core. -/
theorem selector_completion_trace (n g : ℕ) (hn : 4 ≤ n) (heven : Even n) (hg : 4 ≤ g) :
    ∃ (a b : CoreVertex n (selectorSpacing g)), a ≠ b ∧
    ∃ F : Fin ((deficit n g + 2 ^ g - 4) / 2 + 1) → PartialMatching (HostVertex n g),
      F 0 = PartialMatching.empty ∧
      (∀ i, PartialMatching.CompletionInvariant
        (exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g (by omega)) g (F i)) ∧
      (∀ i : Fin ((deficit n g + 2 ^ g - 4) / 2),
        PartialMatching.AugmentationStep (F i.castSucc) (F i.succ)) ∧
      (∀ i, (F i).coveredFinset.card = 2 * i.val) ∧
      (∀ v, ((exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g (by omega)) ⊔
        (F (Fin.last ((deficit n g + 2 ^ g - 4) / 2))).toSimpleGraph).degree v = 3) := by
  have ht : 0 < selectorSpacing g := spacing_pos hg
  obtain ⟨a, b, hab, ha, hb⟩ := two_distinct_degree_two hn ht
  have hdeg := core_degree_two_or_three hn ht
  have hGirth : GirthAtLeast (coreGraph n (selectorSpacing g)) g := by
    intro v p hp
    exact (girth_le_spacing hg).trans (core_girth ht v p hp)
  have htrace := exterior_completion_trace (coreGraph n (selectorSpacing g)) a b g hg hab
    (by simpa only [← SimpleGraph.ncard_neighborSet] using ha)
    (by simpa only [← SimpleGraph.ncard_neighborSet] using hb)
    (by intro v; simpa only [← SimpleGraph.ncard_neighborSet] using hdeg v)
    (core_order_even heven) hGirth
  rw [core_completion_steps hn hg] at htrace
  exact ⟨a, b, hab, htrace⟩

#print axioms core_completion_steps
#print axioms selector_completion_trace
end PSDHighGirth.Graph

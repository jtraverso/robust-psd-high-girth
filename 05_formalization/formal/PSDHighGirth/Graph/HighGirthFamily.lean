import PSDHighGirth.Graph.AdditiveCompletion
import PSDHighGirth.Selectors.CoreGirth
import PSDHighGirth.Selectors.CoreConnectivity
import PSDHighGirth.ParameterBounds

namespace PSDHighGirth.Graph

open SimpleGraph Selectors Parameters
attribute [local instance] Classical.propDecidable

abbrev HostVertex (n g : ℕ) := CoreVertex n (selectorSpacing g) ⊕ Fin (2 ^ g)

theorem host_order (n g : ℕ) :
    Fintype.card (HostVertex n g) = coreOrder n g + 2 ^ g := by
  rw [Fintype.card_sum, Fintype.card_fin, core_order]
  rfl

/-- The fully instantiated cubic, vertex-two-connected, high-girth selector family.
The host exists for every even source order n≥4 and every target girth g≥4. -/
theorem exists_high_girth_cubic_family (n g : ℕ) (hn : 4 ≤ n) (heven : Even n) (hg : 4 ≤ g) :
    ∃ (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g)),
      a ≠ b ∧
      exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g (by omega) ≤ H ∧
      (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
      (∀ v, (H.induce {x | x ≠ v}).Connected) := by
  classical
  have ht : 0 < selectorSpacing g := spacing_pos hg
  obtain ⟨a, b, hab, ha, hb⟩ := two_distinct_degree_two hn ht
  have hdeg : ∀ v, (coreGraph n (selectorSpacing g)).degree v = 2 ∨
      (coreGraph n (selectorSpacing g)).degree v = 3 := core_degree_two_or_three hn ht
  have hGirth : GirthAtLeast (coreGraph n (selectorSpacing g)) g := by
    intro v p hp
    exact (girth_le_spacing hg).trans (core_girth ht v p hp)
  obtain ⟨H, hBH, hCubic, hHostGirth, hDeleted⟩ :=
    exists_additive_cubic_completion (coreGraph n (selectorSpacing g)) a b g hg hab
      (by simpa only [← SimpleGraph.ncard_neighborSet] using ha)
      (by simpa only [← SimpleGraph.ncard_neighborSet] using hb)
      (by intro v; simpa only [← SimpleGraph.ncard_neighborSet] using hdeg v)
      (core_order_even heven) hGirth (core_connected hn ht)
      (core_connected_after_delete (by omega))
  exact ⟨a, b, H, hab, hBH, hCubic, hHostGirth, hDeleted⟩

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.host_order
#print axioms PSDHighGirth.Graph.exists_high_girth_cubic_family

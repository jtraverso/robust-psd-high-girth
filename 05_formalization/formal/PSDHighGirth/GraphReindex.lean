import PSDHighGirth.Graph.HighGirthFamily

/-! Reindexing preserves all geometric guarantees of the actual host. -/
namespace PSDHighGirth.Graph
open SimpleGraph
variable {V W : Type*}
attribute [local instance] Classical.propDecidable

theorem girthAtLeast_comap_equiv (e : W ≃ V) (G : SimpleGraph V) {g : ℕ}
    (hG : GirthAtLeast G g) : GirthAtLeast (G.comap e) g := by
  intro w p hp
  let φ := SimpleGraph.Iso.comap e G
  have h := hG (e w) (p.map φ.toHom) (hp.map φ.injective)
  have hlen : (p.map φ.toHom).length = p.length := SimpleGraph.Walk.length_map φ.toHom p
  exact hlen ▸ h

theorem degree_comap_equiv [Fintype V] [Fintype W]
    (e : W ≃ V) (G : SimpleGraph V) (w : W) : (G.comap e).degree w = G.degree (e w) := by
  classical
  exact (SimpleGraph.Iso.degree_eq (SimpleGraph.Iso.comap e G) w).symm

theorem deleted_connected_comap_equiv (e : W ≃ V) (G : SimpleGraph V)
    (hG : ∀ v, (G.induce {x | x ≠ v}).Connected) (w : W) :
    ((G.comap e).induce {x | x ≠ w}).Connected := by
  let φ := SimpleGraph.Iso.comap e G
  have hb : Set.BijOn φ {x | x ≠ w} {x | x ≠ e w} := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro x hx h
      exact hx (e.injective h)
    · intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      intro h
      have hh := congrArg e h
      exact hv (by simpa using hh)
  exact (φ.induce hb).connected_iff.mpr (hG (e w))

end PSDHighGirth.Graph

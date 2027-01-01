import PSDHighGirth.Graph.EdgeGirth
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option backward.isDefEq.respectTransparency false

namespace PSDHighGirth.Graph
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem no_triangle_of_girth {g : ℕ} (hg : 4 ≤ g) (hG : GirthAtLeast G g)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) : ¬G.Adj c a := by
  intro hca
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have hp : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · simp [p, Walk.isPath_def, hbc.ne, hca.ne, hab.ne.symm]
    · simp [p]
  have h := hG a p hp
  simp only [p, Walk.length_cons, Walk.length_nil] at h
  omega

theorem cycle_length_le_card [Fintype V] {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) : p.length ≤ Fintype.card V := by
  have h := hp.isPath_tail.length_lt
  have hl := p.length_tail_add_one hp.not_nil
  omega

theorem small_induce_acyclic [Fintype V] [DecidableEq V] {g : ℕ}
    (hG : GirthAtLeast G g) (S : Finset V) (hS : S.card < g) :
    (G.induce (S : Set V)).IsAcyclic := by
  intro v p hp
  let f := (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom
  have hinj : Function.Injective f := Subtype.val_injective
  have hlo := hG v.1 (p.map f) (hp.map hinj)
  have hhi := cycle_length_le_card hp
  have hlen : (p.map f).length = p.length := SimpleGraph.Walk.length_map f p
  rw [hlen] at hlo
  have hc : Fintype.card (S : Set V) = S.card := by
    exact Fintype.card_ofFinset S (by simp)
  rw [hc] at hhi
  omega

#print axioms no_triangle_of_girth
#print axioms small_induce_acyclic
end PSDHighGirth.Graph

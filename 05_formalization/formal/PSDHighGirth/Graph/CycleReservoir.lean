import PSDHighGirth.Graph.EdgeGirth
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace PSDHighGirth.Graph

open SimpleGraph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

/-- Every cycle in a connected graph of degree two visits all vertices. -/
theorem cycle_hamiltonian_of_connected_degree_two (G : SimpleGraph V)
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v = 2)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) : p.IsHamiltonianCycle := by
  classical
  have hcyc : G.IsCycles := by
    intro x _
    simpa only [SimpleGraph.ncard_neighborSet] using hdeg x
  have hprop : ∀ {x y : V}, G.Walk x y → x ∈ p.toSubgraph.verts → y ∈ p.toSubgraph.verts := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons x z y hxz q ih =>
        intro hx
        apply ih
        exact p.toSubgraph.edge_vert
          ((hp.adj_toSubgraph_iff_of_isCycles hcyc hx z).mpr hxz).symm
  have hmem : ∀ x, x ∈ p.support := by
    intro x
    obtain ⟨q⟩ := hconn.preconnected v x
    exact p.mem_verts_toSubgraph.mp (hprop q p.start_mem_verts_toSubgraph)
  refine ⟨hp, hp.isPath_tail.isHamiltonian_of_mem ?_⟩
  intro x
  by_cases hx : x = v
  · subst x
    exact p.tail.end_mem_support
  · have hm := hmem x
    rw [← p.cons_support_tail hp.not_nil] at hm
    exact (List.mem_cons.mp hm).resolve_left hx

theorem girthAtLeast_of_connected_degree_two (G : SimpleGraph V)
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v = 2) :
    GirthAtLeast G (Fintype.card V) := by
  intro v p hp
  exact (cycle_hamiltonian_of_connected_degree_two G hconn hdeg p hp).length_eq.ge

omit [Fintype V] in
/-- Removing any vertex from a Hamiltonian cycle leaves a spanning path. -/
theorem vertex_deleted_connected_of_hamiltonian_cycle (G : SimpleGraph V)
    {u : V} (p : G.Walk u u) (hp : p.IsHamiltonianCycle) (v : V) :
    (G.induce {x | x ≠ v}).Connected := by
  classical
  let c := p.rotate v (hp.mem_support v)
  have hc : c.IsHamiltonianCycle := (Walk.isHamiltonianCycle_rotate _).mpr hp
  have htail : ¬c.tail.Nil := by
    intro h
    have hz := h.length_eq_zero
    have hlen := hc.isCycle.three_le_length
    simp only [Walk.length_tail] at hz
    omega
  have hsplit := c.tail.support_dropLast_concat htail
  have hnodup := hc.isHamiltonian_tail.isPath.support_nodup
  rw [← hsplit] at hnodup
  have hvnot : v ∉ c.tail.dropLast.support := by
    exact List.disjoint_singleton.mp hnodup.disjoint
  have heq : {x | x ∈ c.tail.dropLast.support} = {x | x ≠ v} := by
    ext x
    constructor
    · intro hx he
      subst x
      exact hvnot hx
    · intro hx
      have hm := hc.isHamiltonian_tail.mem_support x
      rw [← hsplit, List.mem_append, List.mem_singleton] at hm
      exact hm.resolve_right hx
  rw [← heq]
  exact c.tail.dropLast.connected_induce_support

theorem cycleGraph_girthAtLeast (n : ℕ) :
    GirthAtLeast (SimpleGraph.cycleGraph (n + 3)) (n + 3) := by
  have hc : (SimpleGraph.cycleGraph (n + 3)).Connected := cycleGraph_connected
  have hd : ∀ v, (SimpleGraph.cycleGraph (n + 3)).degree v = 2 :=
    fun v => by simpa only [← SimpleGraph.ncard_neighborSet] using
      (cycleGraph_degree_three_le (v := v))
  have h := girthAtLeast_of_connected_degree_two _ hc
    (fun v => by simpa only [← SimpleGraph.ncard_neighborSet] using hd v)
  simpa only [Fintype.card_fin] using h

theorem cycleGraph_vertex_deleted_connected (n : ℕ) (v : Fin (n + 3)) :
    ((SimpleGraph.cycleGraph (n + 3)).induce {x | x ≠ v}).Connected := by
  have hham : (SimpleGraph.cycleGraph.cycle n).IsHamiltonianCycle :=
    (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr
      ⟨cycleGraph.isCycle_cycle, by simp only [cycleGraph.length_cycle, Fintype.card_fin]⟩
  exact vertex_deleted_connected_of_hamiltonian_cycle _ _ hham v

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.cycleGraph_girthAtLeast
#print axioms PSDHighGirth.Graph.cycleGraph_vertex_deleted_connected

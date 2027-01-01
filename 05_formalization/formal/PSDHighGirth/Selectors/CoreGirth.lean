import PSDHighGirth.Selectors.CoreConnectivity
import PSDHighGirth.Graph.EdgeGirth

namespace PSDHighGirth.Selectors
open SimpleGraph

/-- Every retained vertex has two distinct retained neighbors. Cycle supports have this property. -/
def HasTwoNeighbors {n t : ℕ} (S : Finset (CoreVertex n t)) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ (coreGraph n t).Adj x y ∧ (coreGraph n t).Adj x z

def selectorBlock {n t : ℕ} (S : Finset (CoreVertex n t)) (u : Fin n) : Finset (CoreVertex n t) :=
  S.filter (fun x => x.1 = u)

 theorem external_neighbor_unique {n t : ℕ} (ht : 0 < t) {x y z : CoreVertex n t}
    (hy : (externalLayer n t).Adj x y) (hz : (externalLayer n t).Adj x z) : y = z := by
  have hc : ((externalLayer n t).neighborFinset x).card ≤ 1 := external_degree_le_one ht x
  exact Finset.card_le_one.mp hc y (by simpa only [SimpleGraph.mem_neighborFinset] using hy)
    z (by simpa only [SimpleGraph.mem_neighborFinset] using hz)

 theorem external_coordinate_dvd {n t : ℕ} {x y : CoreVertex n t}
    (h : (externalLayer n t).Adj x y) : 2*t ∣ x.2.val := by
  refine ⟨OddPathMatching.otherRank x.1 y.1, ?_⟩
  simpa only [Nat.mul_assoc] using h.2.1

 theorem extreme_neighbors {n t : ℕ} (ht : 0 < t) {S : Finset (CoreVertex n t)}
    (hS : HasTwoNeighbors S) {x : CoreVertex n t} (hx : x ∈ S)
    (huniq : ∀ y ∈ S, ∀ z ∈ S,
      (pathLayer n t).Adj x y → (pathLayer n t).Adj x z → y = z) :
    ∃ y ∈ S, ∃ z ∈ S, (externalLayer n t).Adj x y ∧ (pathLayer n t).Adj x z := by
  obtain ⟨y, hyS, z, hzS, hne, hy, hz⟩ := hS x hx
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact False.elim (hne (huniq y hyS z hzS hy hz))
  · exact ⟨z, hzS, y, hyS, hz, hy⟩
  · exact ⟨y, hyS, z, hzS, hy, hz⟩
  · exact False.elim (hne (external_neighbor_unique ht hy hz))

 theorem minimum_neighbors {n t : ℕ} (ht : 0 < t) {S : Finset (CoreVertex n t)}
    (hS : HasTwoNeighbors S) {x : CoreVertex n t} (hx : x ∈ S)
    (hmin : ∀ y ∈ S, y.1 = x.1 → x.2.val ≤ y.2.val) :
    ∃ y ∈ S, ∃ z ∈ S, (externalLayer n t).Adj x y ∧
      z.1 = x.1 ∧ z.2.val = x.2.val+1 := by
  have hup : ∀ z ∈ S, (pathLayer n t).Adj x z → z.2.val = x.2.val+1 := by
    intro z hz hp
    have hm := hmin z hz hp.1.symm
    rcases hp.2 with h | h <;> omega
  obtain ⟨y, hyS, z, hzS, hy, hz⟩ := extreme_neighbors ht hS hx (by
    intro a ha b hb hpa hpb
    apply Prod.ext
    · exact hpa.1.symm.trans hpb.1
    · exact Fin.ext ((hup a ha hpa).trans (hup b hb hpb).symm))
  exact ⟨y, hyS, z, hzS, hy, hz.1.symm, hup z hzS hz⟩

 theorem maximum_neighbors {n t : ℕ} (ht : 0 < t) {S : Finset (CoreVertex n t)}
    (hS : HasTwoNeighbors S) {x : CoreVertex n t} (hx : x ∈ S)
    (hmax : ∀ y ∈ S, y.1 = x.1 → y.2.val ≤ x.2.val) :
    ∃ y ∈ S, ∃ z ∈ S, (externalLayer n t).Adj x y ∧
      z.1 = x.1 ∧ z.2.val+1 = x.2.val := by
  have hdown : ∀ z ∈ S, (pathLayer n t).Adj x z → z.2.val+1 = x.2.val := by
    intro z hz hp
    have hm := hmax z hz hp.1.symm
    rcases hp.2 with h | h <;> omega
  obtain ⟨y, hyS, z, hzS, hy, hz⟩ := extreme_neighbors ht hS hx (by
    intro a ha b hb hpa hpb
    apply Prod.ext
    · exact hpa.1.symm.trans hpb.1
    · apply Fin.ext
      have h₁ := hdown a ha hpa
      have h₂ := hdown b hb hpb
      omega)
  exact ⟨y, hyS, z, hzS, hy, hz.1.symm, hdown z hzS hz⟩

 theorem successor_of_not_port {n t : ℕ} {S : Finset (CoreVertex n t)}
    (hS : HasTwoNeighbors S) {x : CoreVertex n t} (hx : x ∈ S)
    (hp : ¬ 2*t ∣ x.2.val) :
    ∃ y ∈ S, y.1 = x.1 ∧ y.2.val = x.2.val+1 := by
  obtain ⟨y, hyS, z, hzS, hne, hy, hz⟩ := hS x hx
  have hyP : (pathLayer n t).Adj x y := hy.resolve_right (fun he => hp (external_coordinate_dvd he))
  have hzP : (pathLayer n t).Adj x z := hz.resolve_right (fun he => hp (external_coordinate_dvd he))
  have hvne : y.2.val ≠ z.2.val := by
    intro he
    apply hne
    apply Prod.ext
    · exact hyP.1.symm.trans hzP.1
    · exact Fin.ext he
  have hs : y.2.val = x.2.val+1 ∨ z.2.val = x.2.val+1 := by
    rcases hyP.2 with hy' | hy' <;> rcases hzP.2 with hz' | hz' <;> omega
  rcases hs with hs | hs
  · exact ⟨y, hyS, hyP.1.symm, hs⟩
  · exact ⟨z, hzS, hzP.1.symm, hs⟩

/-- From the smallest retained position, the next `2*t` positions are all retained. -/
 theorem minimum_interval {n t : ℕ} (ht : 0 < t) {S : Finset (CoreVertex n t)}
    (hS : HasTwoNeighbors S) {x : CoreVertex n t} (hx : x ∈ S)
    (hmin : ∀ y ∈ S, y.1 = x.1 → x.2.val ≤ y.2.val) :
    ∀ k, k ≤ 2*t → ∃ y ∈ S, y.1 = x.1 ∧ y.2.val = x.2.val+k := by
  obtain ⟨a, _, b, hb, hea, hbf, hbv⟩ := minimum_neighbors ht hS hx hmin
  have hdiv := external_coordinate_dvd hea
  intro k
  induction k with
  | zero => intro _; exact ⟨x, hx, rfl, by omega⟩
  | succ k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst k
      exact ⟨b, hb, hbf, by simpa using hbv⟩
    obtain ⟨y, hyS, hyf, hyv⟩ := ih (by omega)
    have hnot : ¬ 2*t ∣ y.2.val := by
      intro hd
      rw [hyv] at hd
      have hkd : 2*t ∣ k := (Nat.dvd_add_iff_right hdiv).mpr hd
      have hh := Nat.le_of_dvd (by omega : 0 < k) hkd
      omega
    obtain ⟨z, hzS, hzf, hzv⟩ := successor_of_not_port hS hyS hnot
    exact ⟨z, hzS, hzf.trans hyf, by omega⟩

 theorem selectorBlock_card_lower {n t : ℕ} (ht : 0 < t) {S : Finset (CoreVertex n t)}
    (hS : HasTwoNeighbors S) (u : Fin n) (hu : (selectorBlock S u).Nonempty) :
    2*t+1 ≤ (selectorBlock S u).card := by
  classical
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (selectorBlock S u) (fun z => z.2.val) hu
  have hxS := (Finset.mem_filter.mp hx).1
  have hxf := (Finset.mem_filter.mp hx).2
  have hpref := minimum_interval ht hS hxS (by
    intro y hy hyf
    exact hmin y (Finset.mem_filter.mpr ⟨hy, hyf.trans hxf⟩))
  let f : Fin (2*t+1) → {z // z ∈ selectorBlock S u} := fun i =>
    let y := Classical.choose (hpref i.val (by omega))
    let hy := Classical.choose_spec (hpref i.val (by omega))
    ⟨y, Finset.mem_filter.mpr ⟨hy.1, hy.2.1.trans hxf⟩⟩
  have hf : Function.Injective f := by
    intro i j he
    have hi := (Classical.choose_spec (hpref i.val (by omega))).2.2
    have hj := (Classical.choose_spec (hpref j.val (by omega))).2.2
    have hh := congrArg (fun z : {z // z ∈ selectorBlock S u} => z.val.2.val) he
    change (Classical.choose (hpref i.val (by omega))).2.val =
      (Classical.choose (hpref j.val (by omega))).2.val at hh
    apply Fin.ext
    omega
  simpa using Fintype.card_le_of_injective f hf

/-- A nonempty two-neighbor set meets at least three different selectors. -/
 theorem exists_three_selector_blocks {n t : ℕ} (ht : 0 < t) {S : Finset (CoreVertex n t)}
    (hS : HasTwoNeighbors S) (hne : S.Nonempty) :
    ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (selectorBlock S u).Nonempty ∧ (selectorBlock S v).Nonempty ∧ (selectorBlock S w).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hblock : (selectorBlock S x₀.1).Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (selectorBlock S x₀.1) (fun z => z.2.val) hblock
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (selectorBlock S x₀.1) (fun z => z.2.val) hblock
  have hxS := (Finset.mem_filter.mp hx).1
  have hxf := (Finset.mem_filter.mp hx).2
  have hzS := (Finset.mem_filter.mp hz).1
  have hzf := (Finset.mem_filter.mp hz).2
  obtain ⟨v, hvS, a, haS, hxv, haf, hav⟩ := minimum_neighbors ht hS hxS (by
    intro y hy hyf
    exact hmin y (Finset.mem_filter.mpr ⟨hy, hyf.trans hxf⟩))
  obtain ⟨w, hwS, _, _, hzw, _, _⟩ := maximum_neighbors ht hS hzS (by
    intro y hy hyf
    exact hmax y (Finset.mem_filter.mpr ⟨hy, hyf.trans hzf⟩))
  have hax := hmax a (Finset.mem_filter.mpr ⟨haS, haf.trans hxf⟩)
  have hcoord : x.2.val < z.2.val := by omega
  have hvw : v.1 ≠ w.1 := by
    intro he
    have hpos : x.2.val = z.2.val := by
      rw [hxv.2.1, hzw.2.1, hxf, hzf, he]
    omega
  refine ⟨x₀.1, v.1, w.1, ?_, ?_, hvw, hblock,
    ⟨v, Finset.mem_filter.mpr ⟨hvS, rfl⟩⟩, ⟨w, Finset.mem_filter.mpr ⟨hwS, rfl⟩⟩⟩
  · intro he
    exact hxv.1 (hxf.trans he)
  · intro he
    exact hzw.1 (hzf.trans he)

 theorem selectorBlock_disjoint {n t : ℕ} (S : Finset (CoreVertex n t))
    {u v : Fin n} (huv : u ≠ v) : Disjoint (selectorBlock S u) (selectorBlock S v) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact huv ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

/-- Every finite nonempty subgraph with minimum degree two has at least `6*t+3` vertices. -/
 theorem two_neighbors_card_lower {n t : ℕ} (ht : 0 < t) {S : Finset (CoreVertex n t)}
    (hS : HasTwoNeighbors S) (hne : S.Nonempty) : 6*t+3 ≤ S.card := by
  obtain ⟨u, v, w, huv, huw, hvw, hu, hv, hw⟩ := exists_three_selector_blocks ht hS hne
  have h₁ := selectorBlock_card_lower ht hS u hu
  have h₂ := selectorBlock_card_lower ht hS v hv
  have h₃ := selectorBlock_card_lower ht hS w hw
  have hd₁ := selectorBlock_disjoint S huv
  have hd₂ : Disjoint (selectorBlock S u ∪ selectorBlock S v) (selectorBlock S w) :=
    Finset.disjoint_union_left.mpr ⟨selectorBlock_disjoint S huw, selectorBlock_disjoint S hvw⟩
  have hsub : (selectorBlock S u ∪ selectorBlock S v) ∪ selectorBlock S w ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁] at hc
  omega

/-- The concrete selector graph has the exact requested girth lower bound. -/
 theorem core_girth {n t : ℕ} (ht : 0 < t) : Graph.GirthAtLeast (coreGraph n t) (6*t+3) := by
  intro v p hp
  let S : Finset (CoreVertex n t) := p.support.tail.toFinset
  have hmem : ∀ x, x ∈ S ↔ x ∈ p.support := by
    intro x
    change x ∈ p.support.tail.toFinset ↔ x ∈ p.support
    rw [List.mem_toFinset, p.mem_support_iff]
    constructor
    · exact Or.inr
    · rintro (rfl | hx)
      · exact p.end_mem_tail_support hp.not_nil
      · exact hx
  have hSne : S.Nonempty := ⟨v, (hmem v).mpr p.start_mem_support⟩
  have htwo : HasTwoNeighbors S := by
    intro x hx
    have hc := hp.ncard_neighborSet_toSubgraph_eq_two ((hmem x).mp hx)
    obtain ⟨y, z, hyz, he⟩ := Set.ncard_eq_two.mp hc
    have hy : p.toSubgraph.Adj x y := by
      change y ∈ p.toSubgraph.neighborSet x
      rw [he]
      simp
    have hz : p.toSubgraph.Adj x z := by
      change z ∈ p.toSubgraph.neighborSet x
      rw [he]
      simp
    refine ⟨y, ?_, z, ?_, hyz, hy.adj_sub, hz.adj_sub⟩
    · apply (hmem y).mpr
      exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy.symm)
    · apply (hmem z).mpr
      exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hz.symm)
  have hcard : S.card = p.length := by
    change p.support.tail.toFinset.card = p.length
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, p.length_support]
    omega
  simpa only [hcard] using two_neighbors_card_lower ht htwo hSne

#print axioms selectorBlock_card_lower
#print axioms two_neighbors_card_lower
#print axioms core_girth

end PSDHighGirth.Selectors

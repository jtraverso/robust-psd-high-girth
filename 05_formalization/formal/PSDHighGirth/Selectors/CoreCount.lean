import PSDHighGirth.Selectors.CoreGraph
import Mathlib.Data.Fintype.Card

namespace PSDHighGirth.Selectors
open SimpleGraph

 theorem core_degree_three_iff {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) (x : CoreVertex n t) :
    (coreGraph n t).degree x = 3 ↔
      ∃ j, 0 < j ∧ j < n-2 ∧ x.2.val = 2*(t*j) := by
  constructor
  · intro hd
    have h₀ : x.2.val ≠ 0 := by
      intro he
      have hx : x = (x.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext he)
      have htwo := core_degree_zero hn ht x.1
      rw [hx] at hd
      omega
    have hl : x.2.val ≠ lastIndex n t := by
      intro he
      have hx : x = (x.1, ⟨lastIndex n t, by omega⟩) := Prod.ext rfl (Fin.ext he)
      have htwo := core_degree_last hn ht x.1
      rw [hx] at hd
      omega
    rw [core_degree_add, path_degree_interior x h₀ hl, external_degree_eq (by omega) ht] at hd
    have hp : ∃ j, j ≤ n-2 ∧ x.2.val = 2*(t*j) := by
      by_contra h
      simp [h] at hd
    obtain ⟨j, hj, he⟩ := hp
    refine ⟨j, ?_, ?_, he⟩
    · by_contra h
      have : j = 0 := by omega
      subst j
      simp only [Nat.mul_zero] at he
      exact h₀ he
    · by_contra h
      have : j = n-2 := by omega
      subst j
      exact hl he
  · rintro ⟨j, hj, hjn, he⟩
    have h₀ : x.2.val ≠ 0 := by
      rw [he]
      exact Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.mul_pos ht hj))
    have hlt : x.2.val < lastIndex n t := by
      rw [he]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hjn ht) (by omega)
    have hp : ∃ j, j ≤ n-2 ∧ x.2.val = 2*(t*j) := ⟨j, by omega, he⟩
    rw [core_degree_add, path_degree_interior x h₀ (Nat.ne_of_lt hlt), external_degree_eq (by omega) ht]
    simp only [hp, ↓reduceIte]

/-- Enumerate the internal ports by their selector and rank `1,...,n-3`. -/
def internalPortEmbedding (n t : ℕ) (hn : 4 ≤ n) (ht : 0 < t) :
    (Fin n × Fin (n-3)) ↪ CoreVertex n t where
  toFun x := (x.1, ⟨2*(t*(x.2.val+1)), by
    have hj := x.2.isLt
    have hm := Nat.mul_le_mul_left (2*t) (by omega : x.2.val+1 ≤ n-2)
    simpa only [Nat.mul_assoc] using Nat.lt_succ_of_le hm⟩)
  inj' := by
    intro x y he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg (fun z : CoreVertex n t => z.2.val) he
    change 2*(t*(x.2.val+1)) = 2*(t*(y.2.val+1)) at h₂
    have hj := Nat.eq_of_mul_eq_mul_left ht
      (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h₂)
    apply Prod.ext
    · exact h₁
    · exact Fin.ext (by omega)

def internalPorts (n t : ℕ) (hn : 4 ≤ n) (ht : 0 < t) : Finset (CoreVertex n t) :=
  Finset.univ.map (internalPortEmbedding n t hn ht)

 theorem internalPorts_card (n t : ℕ) (hn : 4 ≤ n) (ht : 0 < t) :
    (internalPorts n t hn ht).card = n*(n-3) := by
  simp [internalPorts]

 theorem mem_internalPorts_iff {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) (x : CoreVertex n t) :
    x ∈ internalPorts n t hn ht ↔ ∃ j, 0 < j ∧ j < n-2 ∧ x.2.val = 2*(t*j) := by
  constructor
  · intro hx
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx
    have hyj := y.2.isLt
    refine ⟨y.2.val+1, by omega, by omega, ?_⟩
    have he := congrArg (fun z : CoreVertex n t => z.2.val) hy
    exact he.symm
  · rintro ⟨j, hj, hjn, he⟩
    let y : Fin n × Fin (n-3) := (x.1, ⟨j-1, by omega⟩)
    refine Finset.mem_map.mpr ⟨y, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change 2*(t*(j-1+1)) = x.2.val
      rw [Nat.sub_add_cancel hj]
      exact he.symm

 theorem degree_three_vertices_count {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) :
    (Finset.univ.filter (fun x : CoreVertex n t => (coreGraph n t).degree x = 3)).card = n*(n-3) := by
  have he : Finset.univ.filter (fun x : CoreVertex n t => (coreGraph n t).degree x = 3) =
      internalPorts n t hn ht := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [core_degree_three_iff hn ht, mem_internalPorts_iff hn ht]
  rw [he, internalPorts_card]

/-- The deficit is counted from actual graph degrees, not an assumed formula. -/
 theorem degree_two_vertices_count {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) :
    (Finset.univ.filter (fun x : CoreVertex n t => (coreGraph n t).degree x = 2)).card =
      n*(2*t*(n-2)+1) - n*(n-3) := by
  have he : Finset.univ.filter (fun x : CoreVertex n t => (coreGraph n t).degree x = 2) =
      (internalPorts n t hn ht)ᶜ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    rw [mem_internalPorts_iff hn ht, ← core_degree_three_iff hn ht]
    have hd := core_degree_two_or_three hn ht x
    omega
  rw [he, Finset.card_compl, core_order, internalPorts_card]

 theorem degree_two_count_even {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) (hne : Even n) :
    Even ((Finset.univ.filter (fun x : CoreVertex n t => (coreGraph n t).degree x = 2)).card) := by
  rw [degree_two_vertices_count hn ht, ← Nat.mul_sub_left_distrib]
  exact hne.mul_right _

#print axioms core_order
#print axioms core_order_even
#print axioms core_degree_two_or_three
#print axioms two_distinct_degree_two
#print axioms degree_three_vertices_count
#print axioms degree_two_vertices_count
#print axioms degree_two_count_even

end PSDHighGirth.Selectors

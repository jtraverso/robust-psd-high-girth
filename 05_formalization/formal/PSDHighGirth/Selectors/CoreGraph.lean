import PSDHighGirth.Selectors.CompleteGraphPorts
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace PSDHighGirth.Selectors
open OddPathMatching SimpleGraph

abbrev lastIndex (n t : ℕ) := 2 * (t * (n - 2))
abbrev CoreVertex (n t : ℕ) := Fin n × Fin (lastIndex n t + 1)

/-- Internal consecutive edges of each selector path. -/
def pathLayer (n t : ℕ) : SimpleGraph (CoreVertex n t) where
  Adj x y := x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)
  symm := ⟨by intro x y h; exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by intro x h; rcases h.2 with h | h <;> omega⟩

/-- The unique inter-selector edge for every edge of the complete base graph. -/
def externalLayer (n t : ℕ) : SimpleGraph (CoreVertex n t) where
  Adj x y := x.1 ≠ y.1 ∧
    x.2.val = 2 * (t * otherRank x.1 y.1) ∧
    y.2.val = 2 * (t * otherRank y.1 x.1)
  symm := ⟨by intro x y h; exact ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

/-- The finite simple selector core, with actual vertices and edges. -/
def coreGraph (n t : ℕ) : SimpleGraph (CoreVertex n t) := pathLayer n t ⊔ externalLayer n t

instance (n t : ℕ) : DecidableRel (pathLayer n t).Adj := by
  intro x y
  change Decidable (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val))
  infer_instance
instance (n t : ℕ) : DecidableRel (externalLayer n t).Adj := by
  intro x y
  change Decidable (x.1 ≠ y.1 ∧ x.2.val = 2 * (t * otherRank x.1 y.1) ∧
    y.2.val = 2 * (t * otherRank y.1 x.1))
  infer_instance
instance (n t : ℕ) : DecidableRel (coreGraph n t).Adj := by
  unfold coreGraph
  infer_instance

 theorem core_order (n t : ℕ) : Fintype.card (CoreVertex n t) = n * (2*t*(n-2)+1) := by
  simp only [CoreVertex, Fintype.card_prod, Fintype.card_fin]
  unfold lastIndex
  ring

 theorem core_order_even {n t : ℕ} (hn : Even n) : Even (Fintype.card (CoreVertex n t)) := by
  rw [core_order]
  exact hn.mul_right _

 theorem lastIndex_pos {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) : 0 < lastIndex n t := by
  exact Nat.mul_pos (by omega) (Nat.mul_pos ht (by omega))

 theorem otherRank_surjective {n : ℕ} (hn : 2 ≤ n) (u : Fin n) (j : ℕ) (hj : j ≤ n-2) :
    ∃ v : Fin n, u ≠ v ∧ otherRank u v = j := by
  by_cases h : j < u.val
  · refine ⟨⟨j, by omega⟩, ?_, ?_⟩
    · intro he
      have hh := congrArg Fin.val he
      dsimp only at hh
      omega
    · simp [otherRank, h]
  · refine ⟨⟨j+1, by omega⟩, ?_, ?_⟩
    · intro he
      have hh := congrArg Fin.val he
      dsimp only at hh
      omega
    · simp [otherRank, show ¬ j+1 < u.val by omega]

 theorem path_degree_zero {n t : ℕ} (hl : 0 < lastIndex n t) (u : Fin n) :
    (pathLayer n t).degree (u, ⟨0, by omega⟩) = 1 := by
  let y : CoreVertex n t := (u, ⟨1, by omega⟩)
  have he : (pathLayer n t).neighborFinset (u, ⟨0, by omega⟩) = {y} := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    change (u = z.1 ∧ (0+1 = z.2.val ∨ z.2.val+1 = 0)) ↔ z = y
    constructor
    · intro h
      apply Prod.ext h.1.symm
      apply Fin.ext
      change z.2.val = 1
      omega
    · intro h
      subst z
      exact ⟨rfl, Or.inl rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
  simp

 theorem path_degree_last {n t : ℕ} (hl : 0 < lastIndex n t) (u : Fin n) :
    (pathLayer n t).degree (u, ⟨lastIndex n t, by omega⟩) = 1 := by
  let y : CoreVertex n t := (u, ⟨lastIndex n t - 1, by omega⟩)
  have he : (pathLayer n t).neighborFinset (u, ⟨lastIndex n t, by omega⟩) = {y} := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    change (u = z.1 ∧ (lastIndex n t+1 = z.2.val ∨ z.2.val+1 = lastIndex n t)) ↔ z = y
    constructor
    · intro h
      have hz := z.2.isLt
      apply Prod.ext h.1.symm
      apply Fin.ext
      change z.2.val = lastIndex n t - 1
      omega
    · intro h
      subst z
      exact ⟨rfl, Or.inr (by change lastIndex n t - 1 + 1 = lastIndex n t; omega)⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
  simp

 theorem path_degree_interior {n t : ℕ} (x : CoreVertex n t)
    (h₀ : x.2.val ≠ 0) (hl : x.2.val ≠ lastIndex n t) :
    (pathLayer n t).degree x = 2 := by
  have hx := x.2.isLt
  let a : CoreVertex n t := (x.1, ⟨x.2.val-1, by omega⟩)
  let b : CoreVertex n t := (x.1, ⟨x.2.val+1, by omega⟩)
  have hab : a ≠ b := by
    intro h
    have hv := congrArg (fun z : CoreVertex n t => z.2.val) h
    change x.2.val-1 = x.2.val+1 at hv
    omega
  have he : (pathLayer n t).neighborFinset x = {a, b} := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change (x.1 = z.1 ∧ (x.2.val+1 = z.2.val ∨ z.2.val+1 = x.2.val)) ↔ z = a ∨ z = b
    constructor
    · intro h
      rcases h.2 with hs | hp
      · right
        apply Prod.ext
        · exact h.1.symm
        · exact Fin.ext hs.symm
      · left
        apply Prod.ext
        · exact h.1.symm
        · apply Fin.ext
          change z.2.val = x.2.val-1
          omega
    · rintro (rfl | rfl)
      · exact ⟨rfl, Or.inr (by change x.2.val-1+1 = x.2.val; omega)⟩
      · exact ⟨rfl, Or.inl rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
  simp [hab]

 theorem external_degree_le_one {n t : ℕ} (ht : 0 < t) (x : CoreVertex n t) :
    (externalLayer n t).degree x ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
  intro y hy z hz
  simp only [SimpleGraph.mem_neighborFinset] at hy hz
  have hports : otherRank x.1 y.1 = otherRank x.1 z.1 := by
    have hh : 2 * (t * otherRank x.1 y.1) = 2 * (t * otherRank x.1 z.1) := hy.2.1.symm.trans hz.2.1
    exact Nat.eq_of_mul_eq_mul_left ht (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hh)
  have hfirst := otherRank_injective x.1 y.1 z.1 hy.1 hz.1 hports
  apply Prod.ext hfirst
  apply Fin.ext
  rw [hy.2.2, hz.2.2, hfirst]

 theorem external_adj_exists_iff {n t : ℕ} (hn : 2 ≤ n) (x : CoreVertex n t) :
    (∃ y, (externalLayer n t).Adj x y) ↔
      ∃ j, j ≤ n-2 ∧ x.2.val = 2 * (t*j) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨otherRank x.1 y.1, otherRank_bound hn x.1 y.1 hy.1, hy.2.1⟩
  · rintro ⟨j, hj, he⟩
    obtain ⟨v, hv, hr⟩ := otherRank_surjective hn x.1 j hj
    have hb := Nat.mul_le_mul_left (2*t) (otherRank_bound hn v x.1 (Ne.symm hv))
    refine ⟨(v, ⟨2*(t*otherRank v x.1), ?_⟩), hv, ?_, rfl⟩
    · simpa only [Nat.mul_assoc] using Nat.lt_succ_of_le hb
    · simpa [hr] using he

 theorem external_degree_eq {n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t) (x : CoreVertex n t) :
    (externalLayer n t).degree x = if ∃ j, j ≤ n-2 ∧ x.2.val = 2*(t*j) then 1 else 0 := by
  have hb := external_degree_le_one ht x
  have hp := (externalLayer n t).degree_pos_iff_exists_adj x
  rw [external_adj_exists_iff hn x] at hp
  by_cases h : ∃ j, j ≤ n-2 ∧ x.2.val = 2*(t*j)
  · rw [ite_eq_left h]
    have hpos := hp.mpr h
    omega
  · rw [ite_eq_right h]
    have hnpos : ¬ 0 < (externalLayer n t).degree x := fun hh => h (hp.mp hh)
    omega

 theorem core_degree_add {n t : ℕ} (x : CoreVertex n t) :
    (coreGraph n t).degree x = (pathLayer n t).degree x + (externalLayer n t).degree x := by
  have he : (coreGraph n t).neighborFinset x =
      (pathLayer n t).neighborFinset x ∪ (externalLayer n t).neighborFinset x := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union]
    rfl
  have hd : Disjoint ((pathLayer n t).neighborFinset x) ((externalLayer n t).neighborFinset x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    simp only [SimpleGraph.mem_neighborFinset] at hy hz
    exact hz.1 hy.1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, Finset.card_union_of_disjoint hd]
  rfl

 theorem core_degree_zero {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) (u : Fin n) :
    (coreGraph n t).degree (u, ⟨0, by omega⟩) = 2 := by
  rw [core_degree_add, path_degree_zero (lastIndex_pos hn ht), external_degree_eq (by omega) ht]
  have he : ∃ j, j ≤ n-2 ∧ (0 : ℕ) = 2*(t*j) := ⟨0, by omega, by simp⟩
  simp only [he, ↓reduceIte]

 theorem core_degree_last {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) (u : Fin n) :
    (coreGraph n t).degree (u, ⟨lastIndex n t, by omega⟩) = 2 := by
  rw [core_degree_add, path_degree_last (lastIndex_pos hn ht), external_degree_eq (by omega) ht]
  have he : ∃ j, j ≤ n-2 ∧ lastIndex n t = 2*(t*j) := ⟨n-2, le_rfl, rfl⟩
  simp only [he, ↓reduceIte]

 theorem core_degree_two_or_three {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) (x : CoreVertex n t) :
    (coreGraph n t).degree x = 2 ∨ (coreGraph n t).degree x = 3 := by
  by_cases h₀ : x.2.val = 0
  · left
    have hx : x = (x.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext h₀)
    rw [hx]
    exact core_degree_zero hn ht _
  by_cases hl : x.2.val = lastIndex n t
  · left
    have hx : x = (x.1, ⟨lastIndex n t, by omega⟩) := Prod.ext rfl (Fin.ext hl)
    rw [hx]
    exact core_degree_last hn ht _
  have hb := external_degree_le_one ht x
  rw [core_degree_add, path_degree_interior x h₀ hl]
  omega

 theorem two_distinct_degree_two {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) :
    ∃ u v : CoreVertex n t, u ≠ v ∧
      (coreGraph n t).degree u = 2 ∧ (coreGraph n t).degree v = 2 := by
  let a : Fin n := ⟨0, by omega⟩
  refine ⟨(a, ⟨0, by omega⟩), (a, ⟨lastIndex n t, by omega⟩), ?_,
    core_degree_zero hn ht a, core_degree_last hn ht a⟩
  intro he
  have hh := congrArg (fun z : CoreVertex n t => z.2.val) he
  have hp := lastIndex_pos hn ht
  change 0 = lastIndex n t at hh
  omega

end PSDHighGirth.Selectors

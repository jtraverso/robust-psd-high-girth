import PSDHighGirth.Selectors.CoreCount
import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace PSDHighGirth.Selectors
open SimpleGraph OddPathMatching

abbrev Surviving {n t : ℕ} (r : CoreVertex n t) := {x : CoreVertex n t // x ≠ r}
abbrev deletedCore {n t : ℕ} (r : CoreVertex n t) := (coreGraph n t).induce {x | x ≠ r}

/-- A path interval embeds into the graph after deleting a vertex outside it. -/
def intervalHom {n t : ℕ} (r : CoreVertex n t) (u : Fin n) (lo hi : ℕ)
    (hlo : lo ≤ hi) (hhi : hi ≤ lastIndex n t)
    (hav : ∀ k, lo ≤ k → k ≤ hi → ∀ hk : k < lastIndex n t+1,
      (u, (⟨k,hk⟩ : Fin (lastIndex n t+1))) ≠ r) :
    pathGraph (hi-lo+1) →g deletedCore r where
  toFun i := ⟨(u, ⟨lo+i.val, by have := i.isLt; omega⟩),
    hav (lo+i.val) (by omega) (by have := i.isLt; omega) _⟩
  map_rel' := by
    intro i j h
    rw [pathGraph_adj] at h
    change (coreGraph n t).Adj _ _
    left
    refine ⟨rfl, ?_⟩
    change lo+i.val+1 = lo+j.val ∨ lo+j.val+1 = lo+i.val
    omega

 theorem interval_reachable {n t : ℕ} (r : CoreVertex n t)
    (x y : Surviving r) (hxy : x.val.1 = y.val.1) (lo hi : ℕ)
    (hlo : lo ≤ hi) (hhi : hi ≤ lastIndex n t)
    (hxi : lo ≤ x.val.2.val) (hxa : x.val.2.val ≤ hi)
    (hyi : lo ≤ y.val.2.val) (hya : y.val.2.val ≤ hi)
    (hav : ∀ k, lo ≤ k → k ≤ hi → ∀ hk : k < lastIndex n t+1,
      (x.val.1, (⟨k,hk⟩ : Fin (lastIndex n t+1))) ≠ r) :
    (deletedCore r).Reachable x y := by
  let φ := intervalHom r x.val.1 lo hi hlo hhi hav
  let a : Fin (hi-lo+1) := ⟨x.val.2.val-lo, by omega⟩
  let b : Fin (hi-lo+1) := ⟨y.val.2.val-lo, by omega⟩
  have hm := (pathGraph_preconnected _ a b).map φ
  have hx : φ a = x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change lo+(x.val.2.val-lo) = x.val.2.val
      omega
  have hy : φ b = y := by
    apply Subtype.ext
    apply Prod.ext
    · exact hxy
    · apply Fin.ext
      change lo+(y.val.2.val-lo) = y.val.2.val
      omega
  simpa only [hx,hy] using hm

 theorem intact_selector_reachable {n t : ℕ} (r : CoreVertex n t)
    (x y : Surviving r) (hxy : x.val.1 = y.val.1) (hr : x.val.1 ≠ r.1) :
    (deletedCore r).Reachable x y := by
  apply interval_reachable r x y hxy 0 (lastIndex n t) (by omega) le_rfl
    (by omega) (by have := x.val.2.isLt; omega) (by omega) (by have := y.val.2.isLt; omega)
  intro k _ _ hk he
  have hf := congrArg (fun z : CoreVertex n t => z.1) he
  exact hr hf

/-- A port is an actual vertex of the selector graph. -/
def portVertex {n t : ℕ} (hn : 2 ≤ n) (u v : Fin n) (huv : u ≠ v) : CoreVertex n t :=
  (u, ⟨2*(t*otherRank u v), by
    have hm := Nat.mul_le_mul_left (2*t) (otherRank_bound hn u v huv)
    simpa only [Nat.mul_assoc] using Nat.lt_succ_of_le hm⟩)

 theorem port_external_adj {n t : ℕ} (hn : 2 ≤ n) (u v : Fin n) (huv : u ≠ v) :
    (coreGraph n t).Adj (portVertex hn u v huv) (portVertex hn v u (Ne.symm huv)) := by
  exact Or.inr ⟨huv, rfl, rfl⟩

 theorem intact_selectors_reachable {n t : ℕ} (hn : 2 ≤ n) (r : CoreVertex n t)
    (x y : Surviving r) (hxr : x.val.1 ≠ r.1) (hyr : y.val.1 ≠ r.1) :
    (deletedCore r).Reachable x y := by
  by_cases hxy : x.val.1 = y.val.1
  · exact intact_selector_reachable r x y hxy hxr
  let a : Surviving r := ⟨portVertex hn x.val.1 y.val.1 hxy,
    by intro he; have hf := congrArg (fun z : CoreVertex n t => z.1) he; exact hxr hf⟩
  let b : Surviving r := ⟨portVertex hn y.val.1 x.val.1 (Ne.symm hxy),
    by intro he; have hf := congrArg (fun z : CoreVertex n t => z.1) he; exact hyr hf⟩
  have ha := intact_selector_reachable r x a rfl hxr
  have hb := intact_selector_reachable r b y rfl hyr
  have hab : (deletedCore r).Adj a b := port_external_adj hn x.val.1 y.val.1 hxy
  exact ha.trans (hab.reachable.trans hb)

/-- Escape from the affected selector along an interval ending at an external port. -/
 theorem escape_interval {n t : ℕ} (hn : 2 ≤ n) (r : CoreVertex n t)
    (x : Surviving r) (hxr : x.val.1 = r.1) (j : ℕ) (hj : j ≤ n-2)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ lastIndex n t)
    (hxi : lo ≤ x.val.2.val) (hxa : x.val.2.val ≤ hi)
    (hpi : lo ≤ 2*(t*j)) (hpa : 2*(t*j) ≤ hi)
    (hav : ∀ k, lo ≤ k → k ≤ hi → ∀ hk : k < lastIndex n t+1,
      (x.val.1, (⟨k,hk⟩ : Fin (lastIndex n t+1))) ≠ r) :
    ∃ y : Surviving r, y.val.1 ≠ r.1 ∧ (deletedCore r).Reachable x y := by
  obtain ⟨v, hv, hr⟩ := otherRank_surjective hn x.val.1 j hj
  have hvr : v ≠ r.1 := by
    intro he
    exact hv (hxr.trans he.symm)
  let a : Surviving r := ⟨portVertex hn x.val.1 v hv, by
    apply hav (2*(t*otherRank x.val.1 v))
    · simpa only [hr] using hpi
    · simpa only [hr] using hpa⟩
  let b : Surviving r := ⟨portVertex hn v x.val.1 (Ne.symm hv), by
    intro he
    have hf := congrArg (fun z : CoreVertex n t => z.1) he
    exact hvr hf⟩
  have hxa' : (deletedCore r).Reachable x a := by
    apply interval_reachable r x a rfl lo hi hlo hhi hxi hxa
    · change lo ≤ 2*(t*otherRank x.val.1 v)
      simpa only [hr] using hpi
    · change 2*(t*otherRank x.val.1 v) ≤ hi
      simpa only [hr] using hpa
    · exact hav
  have hab : (deletedCore r).Adj a b := port_external_adj hn x.val.1 v hv
  exact ⟨b, hvr, hxa'.trans hab.reachable⟩

 theorem reaches_intact_selector {n t : ℕ} (hn : 2 ≤ n) (r : CoreVertex n t)
    (x : Surviving r) :
    ∃ y : Surviving r, y.val.1 ≠ r.1 ∧ (deletedCore r).Reachable x y := by
  by_cases hxr : x.val.1 = r.1
  · have hidx : x.val.2.val ≠ r.2.val := by
      intro he
      apply x.property
      apply Prod.ext hxr
      exact Fin.ext he
    rcases lt_or_gt_of_ne hidx with hlt | hgt
    · apply escape_interval hn r x hxr 0 (by omega) 0 x.val.2.val
        (by omega) (by have := x.val.2.isLt; omega) (by omega) le_rfl (by simp) (by simp)
      intro k _ hk hk' he
      have hh := congrArg (fun z : CoreVertex n t => z.2.val) he
      change k = r.2.val at hh
      omega
    · apply escape_interval hn r x hxr (n-2) le_rfl x.val.2.val (lastIndex n t)
        (by have := x.val.2.isLt; omega) le_rfl le_rfl
        (by have := x.val.2.isLt; omega) (by change x.val.2.val ≤ lastIndex n t; have := x.val.2.isLt; omega) le_rfl
      intro k hk _ hk' he
      have hh := congrArg (fun z : CoreVertex n t => z.2.val) he
      change k = r.2.val at hh
      omega
  · exact ⟨x, hxr, .rfl⟩

/-- Deleting any one actual core vertex leaves a connected graph. -/
 theorem core_connected_after_delete {n t : ℕ} (hn : 2 ≤ n) (r : CoreVertex n t) :
    (deletedCore r).Connected := by
  rw [SimpleGraph.connected_iff]
  constructor
  · intro x y
    obtain ⟨a, ha, hxa⟩ := reaches_intact_selector hn r x
    obtain ⟨b, hb, hyb⟩ := reaches_intact_selector hn r y
    exact hxa.trans ((intact_selectors_reachable hn r a b ha hb).trans hyb.symm)
  · obtain ⟨v, hv, _⟩ := otherRank_surjective hn r.1 0 (by omega)
    refine ⟨⟨(v, ⟨0, by omega⟩), ?_⟩⟩
    intro he
    have hf := congrArg (fun z : CoreVertex n t => z.1) he
    exact hv hf.symm

theorem core_connected {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t) : (coreGraph n t).Connected := by
  let u : Fin n := ⟨0, by omega⟩
  have hl := lastIndex_pos hn ht
  let a : CoreVertex n t := (u, ⟨0, by omega⟩)
  let b : CoreVertex n t := (u, ⟨1, by omega⟩)
  have hab : (coreGraph n t).Adj a b := Or.inl ⟨rfl, Or.inl rfl⟩
  let φ : deletedCore a →g coreGraph n t := ⟨Subtype.val, fun h => h⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨a, ?_⟩
  intro x
  by_cases hx : x = a
  · subst x
    exact .rfl
  · have hbx := (core_connected_after_delete (by omega : 2 ≤ n) a).preconnected
      ⟨b, hab.ne.symm⟩ ⟨x, hx⟩
    exact hab.reachable.trans (hbx.map φ)

#print axioms core_connected
#print axioms core_connected_after_delete

end PSDHighGirth.Selectors

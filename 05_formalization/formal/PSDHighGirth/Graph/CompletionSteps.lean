import PSDHighGirth.Graph.AdditiveCompletion
import Mathlib.Data.Fin.Tuple.Basic

set_option backward.isDefEq.respectTransparency false

/-! Concrete finite augmentation traces and the exact protected deficit. -/
namespace PSDHighGirth.Graph
open SimpleGraph
universe u
variable {V : Type u}
attribute [local instance] Classical.propDecidable

namespace PartialMatching

/-- One of the two actual matching edits used by the completion algorithm. -/
inductive AugmentationStep (M : PartialMatching V) : PartialMatching V → Prop
  | add (a w : V) (haw : a ≠ w) (ha : M.mate a = none) (hw : M.mate w = none) :
      AugmentationStep M (M.insert a w haw ha hw)
  | reroute (a b w y : V) (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
      (hwy : M.mate w = some y) : AugmentationStep M (M.switch a b w y hab ha hb hwy)

variable [Fintype V] [DecidableEq V]

theorem AugmentationStep.covered_card {M N : PartialMatching V}
    (h : AugmentationStep M N) : N.coveredFinset.card = M.coveredFinset.card + 2 := by
  cases h with
  | add a w haw ha hw => exact M.coveredFinset_insert_card a w haw ha hw
  | reroute a b w y hab ha hb hwy => exact M.coveredFinset_switch_card a b w y hab ha hb hwy

/-- The invariant is checked at every actual state in a trace. -/
def CompletionInvariant (B : SimpleGraph V) (g : ℕ) (M : PartialMatching V) : Prop :=
  Disjoint B M.toSimpleGraph ∧ (∀ v, M.Covered v → B.degree v = 2) ∧
    GirthAtLeast (B ⊔ M.toSimpleGraph) g

theorem exists_safe_augmentation_step (M : PartialMatching V) (B : SimpleGraph V)
    (g : ℕ) (hg : 4 ≤ g) (C : Finset V) (p q a b : V)
    (hB : ∀ v, B.degree v = 2 ∨ B.degree v = 3)
    (hC : C.card = 2 ^ g)
    (hCdeg : ∀ w ∈ C, w ≠ p → w ≠ q → B.degree w = 2)
    (hdisj : Disjoint B M.toSimpleGraph)
    (hsupport : ∀ v, M.Covered v → B.degree v = 2)
    (hgirth : GirthAtLeast (B ⊔ M.toSimpleGraph) g)
    (ha : M.mate a = none) (hb : M.mate b = none) (hab : a ≠ b)
    (haB : B.degree a = 2) (hbB : B.degree b = 2) :
    ∃ M' : PartialMatching V,
      AugmentationStep M M' ∧
      Disjoint B M'.toSimpleGraph ∧
      (∀ v, M'.Covered v → B.degree v = 2) ∧
      GirthAtLeast (B ⊔ M'.toSimpleGraph) g ∧
      M'.coveredFinset.card = M.coveredFinset.card + 2 := by
  classical
  let J := B ⊔ M.toSimpleGraph
  have hdeg : ∀ v, J.degree v ≤ 3 := by
    intro v
    rcases M.protected_union_degree_two_or_three B hB hdisj hsupport v with h | h
    · change (B ⊔ M.toSimpleGraph).degree v ≤ 3
      omega
    · change (B ⊔ M.toSimpleGraph).degree v ≤ 3
      omega
  have haJ : J.degree a ≤ 2 := by
    have heq := (M.protected_union_deficient_iff B hdisj hsupport a).mpr ⟨haB, ha⟩
    change (B ⊔ M.toSimpleGraph).degree a ≤ 2
    omega
  have hbJ : J.degree b ≤ 2 := by
    have heq := (M.protected_union_deficient_iff B hdisj hsupport b).mpr ⟨hbB, hb⟩
    change (B ⊔ M.toSimpleGraph).degree b ≤ 2
    omega
  obtain ⟨w, hwC, hawFar, hbyFar, hwp, hwq⟩ :=
    exists_remote_vertex J M a b p q C g hg
      (by intro v; simpa only [← SimpleGraph.ncard_neighborSet] using hdeg v)
      (by simpa only [← SimpleGraph.ncard_neighborSet] using haJ)
      (by simpa only [← SimpleGraph.ncard_neighborSet] using hbJ) hb hC
  have haw : a ≠ w := ne_of_walk_bound (by omega) hawFar
  have hnawJ : ¬J.Adj a w := not_adj_of_walk_bound (by omega) hawFar
  have hnawB : ¬B.Adj a w := fun h => hnawJ (Or.inl h)
  have hwB : B.degree w = 2 := hCdeg w hwC hwp hwq
  cases hw : M.mate w with
  | none =>
      refine ⟨M.insert a w haw ha hw, AugmentationStep.add a w haw ha hw,
        M.insert_disjoint_protected B a w haw ha hw hdisj hnawB,
        ?_, ?_, M.coveredFinset_insert_card a w haw ha hw⟩
      · intro v hv
        rcases (M.covered_insert a w haw ha hw v).mp hv with rfl | rfl | hv
        · exact haB
        · exact hwB
        · exact hsupport v hv
      · exact girthAtLeast_mono (M.protected_insert_subgraph B a w haw ha hw)
          (girthAtLeast_add_edge hgirth hnawJ hawFar)
  | some y =>
      have hbyF := hbyFar y hw
      have hnbyJ : ¬J.Adj b y := not_adj_of_walk_bound (by omega) hbyF
      have hnbyB : ¬B.Adj b y := fun h => hnbyJ (Or.inl h)
      refine ⟨M.switch a b w y hab ha hb hw, AugmentationStep.reroute a b w y hab ha hb hw,
        M.switch_disjoint_protected B a b w y hab ha hb hw hdisj hnawB hnbyB,
        ?_, ?_, M.coveredFinset_switch_card a b w y hab ha hb hw⟩
      · intro v hv
        rcases (M.covered_switch a b w y hab ha hb hw v).mp hv with hv | rfl | rfl
        · exact hsupport v hv
        · exact haB
        · exact hbB
      · exact girthAtLeast_mono (M.protected_switch_subgraph B a b w y hab ha hb hw hdisj)
          (girthAtLeast_switch_edges hg hgirth (Or.inr hw) hawFar hbyF)

/-- A trace has exactly k transitions. Each transition is a concrete insertion or
rerouting, and all protected-degree and girth invariants hold at every state. -/
theorem completion_trace (B : SimpleGraph V) (g : ℕ) (hg : 4 ≤ g)
    (C : Finset V) (p q : V) (hB : ∀ v, B.degree v = 2 ∨ B.degree v = 3)
    (hC : C.card = 2 ^ g)
    (hCdeg : ∀ w ∈ C, w ≠ p → w ≠ q → B.degree w = 2) (k : ℕ) :
    ∀ M : PartialMatching V, CompletionInvariant B g M →
      M.coveredFinset.card + 2 * k = (degreeTwoFinset B).card →
      ∃ F : Fin (k + 1) → PartialMatching V,
        F 0 = M ∧ (∀ i, CompletionInvariant B g (F i)) ∧
        (∀ i : Fin k, AugmentationStep (F i.castSucc) (F i.succ)) ∧
        (∀ i, (F i).coveredFinset.card = M.coveredFinset.card + 2 * i.val) := by
  induction k with
  | zero =>
      intro M hM _
      refine ⟨fun _ => M, rfl, fun _ => hM, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        have hi : i.val = 0 := by omega
        simp [hi]
  | succ k ih =>
      intro M hM hcard
      obtain ⟨a, b, hab, haB, hbB, ha, hb⟩ :=
        M.exists_two_uncovered_of_card B hM.2.1 (by omega)
      obtain ⟨N, hstep, hdisj, hsupp, hgirth, hcardN⟩ :=
        M.exists_safe_augmentation_step B g hg C p q a b hB hC hCdeg
          hM.1 hM.2.1 hM.2.2 ha hb hab haB hbB
      obtain ⟨F, hF0, hFI, hFS, hFC⟩ := ih N ⟨hdisj, hsupp, hgirth⟩ (by omega)
      refine ⟨Fin.cons M F, by simp, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hM
        · simpa using hFI j
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [hF0] using hstep
        · simpa using hFS j
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.cons_succ, Fin.val_succ, hFC j, hcardN]
          omega

/-- Starting from the empty matching produces a fully cubic state in exactly
half the initial number of degree-two vertices, with every intermediate edit exposed. -/
theorem reservoir_completion_trace (B : SimpleGraph V) (g : ℕ) (hg : 4 ≤ g)
    (C : Finset V) (p q : V) (hB : ∀ v, B.degree v = 2 ∨ B.degree v = 3)
    (hN : Even (Fintype.card V)) (hBgirth : GirthAtLeast B g)
    (hC : C.card = 2 ^ g)
    (hCdeg : ∀ w ∈ C, w ≠ p → w ≠ q → B.degree w = 2) :
    ∃ F : Fin ((degreeTwoFinset B).card / 2 + 1) → PartialMatching V,
      F 0 = empty ∧ (∀ i, CompletionInvariant B g (F i)) ∧
      (∀ i : Fin ((degreeTwoFinset B).card / 2),
        AugmentationStep (F i.castSucc) (F i.succ)) ∧
      (∀ i, (F i).coveredFinset.card = 2 * i.val) ∧
      (∀ v, (B ⊔ (F (Fin.last ((degreeTwoFinset B).card / 2))).toSimpleGraph).degree v = 3) := by
  have heven := degreeTwoFinset_card_even B hB hN
  have htwice : 2 * ((degreeTwoFinset B).card / 2) = (degreeTwoFinset B).card := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hI : CompletionInvariant B g (empty : PartialMatching V) := by
    refine ⟨by simp, ?_, by simpa using hBgirth⟩
    intro v hv
    obtain ⟨w, hw⟩ := hv
    simp at hw
  obtain ⟨F, hF0, hFI, hFS, hFC⟩ := completion_trace B g hg C p q hB hC hCdeg
    ((degreeTwoFinset B).card / 2) empty hI (by simp [htwice])
  have hFC' (i) : (F i).coveredFinset.card = 2 * i.val := by
    simpa only [empty_coveredFinset, Finset.card_empty, Nat.zero_add] using hFC i
  refine ⟨F, hF0, hFI, hFS, hFC', ?_⟩
  apply (F (Fin.last _)).cubic_of_full_coverage B hB (hFI _).1 (hFI _).2.1
  simpa only [Fin.val_last, htwice] using hFC' (Fin.last _)

#print axioms exists_safe_augmentation_step
#print axioms completion_trace
#print axioms reservoir_completion_trace
end PartialMatching

variable [Fintype V] [DecidableEq V]

theorem card_erase_two_add_two {s : Finset V} {a b : V}
    (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
    ((s.erase a).erase b).card + 2 = s.card := by
  have h1 := Finset.card_erase_add_one ha
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
  omega

theorem twoBridge_degreeTwoFinset {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (a b : V) (p q : W)
    (hab : a ≠ b) (hpq : p ≠ q) (ha : G.degree a = 2) (hb : G.degree b = 2)
    (hH : ∀ x, H.degree x = 2) :
    degreeTwoFinset (twoBridgeGraph G H a b p q) =
      (((degreeTwoFinset G).erase a).erase b).disjSum
        (((Finset.univ : Finset W).erase p).erase q) := by
  classical
  ext x
  cases x with
  | inl x =>
      simp only [mem_degreeTwoFinset, Finset.inl_mem_disjSum, Finset.mem_erase]
      rw [twoBridgeGraph_degree_inl G H a b p q hab x]
      by_cases hxa : x = a
      · subst x
        simp [ha]
      · by_cases hxb : x = b
        · subst x
          simp [hb]
        · simp [hxa, hxb]
  | inr x =>
      simp only [mem_degreeTwoFinset, Finset.inr_mem_disjSum, Finset.mem_erase,
        Finset.mem_univ, and_true]
      rw [twoBridgeGraph_degree_inr G H a b p q hpq x, hH x]
      by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp [hxp, hxq]

theorem twoBridge_degreeTwo_card {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (a b : V) (p q : W)
    (hab : a ≠ b) (hpq : p ≠ q) (ha : G.degree a = 2) (hb : G.degree b = 2)
    (hH : ∀ x, H.degree x = 2) :
    (degreeTwoFinset (twoBridgeGraph G H a b p q)).card =
      (degreeTwoFinset G).card + Fintype.card W - 4 := by
  rw [twoBridge_degreeTwoFinset G H a b p q hab hpq ha hb hH, Finset.card_disjSum]
  have h1 := card_erase_two_add_two hab
    ((mem_degreeTwoFinset G a).mpr ha) ((mem_degreeTwoFinset G b).mpr hb)
  have h2 := card_erase_two_add_two hpq (Finset.mem_univ p) (Finset.mem_univ q)
  rw [Finset.card_univ] at h2
  omega

theorem exterior_protected_deficit (G : SimpleGraph V) (a b : V) (g : ℕ) (hg : 4 ≤ g)
    (hab : a ≠ b) (ha : G.degree a = 2) (hb : G.degree b = 2) :
    (degreeTwoFinset (exteriorProtectedGraph G a b g (by omega))).card =
      (degreeTwoFinset G).card + 2 ^ g - 4 := by
  have hm3 : 3 ≤ 2 ^ g := by have h : g < 2 ^ g := Nat.lt_two_pow_self; omega
  simpa only [exteriorProtectedGraph, Fintype.card_fin] using
    twoBridge_degreeTwo_card G (cycleGraph (2 ^ g)) a b (exteriorPortZero g)
      (exteriorPortHalf g (by omega)) hab (exterior_ports_ne g (by omega)) ha hb
      (by intro x; simpa only [← SimpleGraph.ncard_neighborSet] using
        cycleGraph_degree_of_three_le (2 ^ g) hm3 x)

#print axioms exterior_protected_deficit

/-- The exact number of insertion/rerouting moves in an exterior-cycle completion. -/
noncomputable def completionSteps (G : SimpleGraph V) (g : ℕ) : ℕ :=
  ((degreeTwoFinset G).card + 2 ^ g - 4) / 2

/-- A real trace of the advertised exact length for the protected core plus cycle.
Every intermediate graph retains all protected edges and the girth bound. -/
theorem exterior_completion_trace (G : SimpleGraph V) (a b : V) (g : ℕ) (hg : 4 ≤ g)
    (hab : a ≠ b) (ha : G.degree a = 2) (hb : G.degree b = 2)
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hEven : Even (Fintype.card V)) (hGirth : GirthAtLeast G g) :
    ∃ F : Fin (completionSteps G g + 1) → PartialMatching (V ⊕ Fin (2 ^ g)),
      F 0 = PartialMatching.empty ∧
      (∀ i, PartialMatching.CompletionInvariant
        (exteriorProtectedGraph G a b g (by omega)) g (F i)) ∧
      (∀ i : Fin (completionSteps G g),
        PartialMatching.AugmentationStep (F i.castSucc) (F i.succ)) ∧
      (∀ i, (F i).coveredFinset.card = 2 * i.val) ∧
      (∀ v, ((exteriorProtectedGraph G a b g (by omega)) ⊔
        (F (Fin.last (completionSteps G g))).toSimpleGraph).degree v = 3) := by
  classical
  have hg1 : 1 ≤ g := by omega
  let B := exteriorProtectedGraph G a b g hg1
  let p := exteriorPortZero g
  let q := exteriorPortHalf g hg1
  have hpq : p ≠ q := exterior_ports_ne g hg1
  have hpower : g < 2 ^ g := Nat.lt_two_pow_self
  have hm3 : 3 ≤ 2 ^ g := by omega
  have hcycleDeg := cycleGraph_degree_of_three_le (2 ^ g) hm3
  have hBdeg : ∀ v, B.degree v = 2 ∨ B.degree v = 3 := by
    intro v
    simp only [← SimpleGraph.ncard_neighborSet]
    have h := twoBridgeGraph_degree_two_or_three G (cycleGraph (2 ^ g)) a b p q hab hpq
      hdeg (by intro x; simpa only [← SimpleGraph.ncard_neighborSet] using hcycleDeg x) ha hb v
    simpa only [B, exteriorProtectedGraph, p, q, ← SimpleGraph.ncard_neighborSet] using h
  have hBGirth : GirthAtLeast B g := by
    apply girthAtLeast_twoBridgeGraph G (cycleGraph (2 ^ g)) a b p q g (by omega) hGirth
      (f := cycleHeight)
    · intro v walk hw
      exact (by omega : g ≤ 2 ^ g).trans (cycleGraph_girth_of_three_le _ hm3 v walk hw)
    · exact cycleHeight_adj_of_two_le _ (by omega)
    · exact exterior_height_zero g
    · rw [exterior_height_half g hg1]
      exact (show g - 1 < 2 ^ (g - 1) from Nat.lt_two_pow_self).le
  let C : Finset (V ⊕ Fin (2 ^ g)) := Finset.univ.image Sum.inr
  have hC : C.card = 2 ^ g := by
    dsimp only [C]
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hCdeg : ∀ w ∈ C, w ≠ Sum.inr p → w ≠ Sum.inr q → B.degree w = 2 := by
    intro w hw hwp hwq
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
    have hzp : z ≠ p := fun h => hwp (congrArg Sum.inr h)
    have hzq : z ≠ q := fun h => hwq (congrArg Sum.inr h)
    have hd := twoBridgeGraph_degree_inr G (cycleGraph (2 ^ g)) a b p q hpq z
    have hc := hcycleDeg z
    simp only [← SimpleGraph.ncard_neighborSet] at hd hc ⊢
    simpa only [B, exteriorProtectedGraph, p, q, hc, hzp, hzq, or_self,
      ite_false, Nat.add_zero] using hd
  have hNEven : Even (Fintype.card (V ⊕ Fin (2 ^ g))) := by
    have hPowEven : Even (2 ^ g) := ⟨2 ^ (g - 1), by have h := two_pow_split g hg1; omega⟩
    simpa only [Fintype.card_sum, Fintype.card_fin] using hEven.add hPowEven
  have hdef : (degreeTwoFinset B).card = (degreeTwoFinset G).card + 2 ^ g - 4 :=
    exterior_protected_deficit G a b g hg hab ha hb
  have htrace := PartialMatching.reservoir_completion_trace B g hg C (Sum.inr p) (Sum.inr q)
    (by intro v; simpa only [← SimpleGraph.ncard_neighborSet] using hBdeg v)
    hNEven hBGirth hC
    (by intro w hw hwp hwq; simpa only [← SimpleGraph.ncard_neighborSet] using hCdeg w hw hwp hwq)
  rw [hdef] at htrace
  obtain ⟨F, hF0, hFI, hFS, hFC, hFD⟩ := htrace
  refine ⟨F, hF0, hFI, hFS, hFC, ?_⟩
  intro v
  rw [← SimpleGraph.ncard_neighborSet]
  simpa only [B, completionSteps, ← SimpleGraph.ncard_neighborSet] using hFD v

#print axioms exterior_completion_trace
end PSDHighGirth.Graph

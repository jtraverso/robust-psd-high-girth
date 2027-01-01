import OAI.Combinatorics.MatchingPSD.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-!
The actual positively shifted odd-cut matrix and the complementary-row reduction.
No PSD-rank lower bound is a hypothesis or an axiom of this file.
The endpoint-count and diagonal-factorization proofs adapt elementary parts of
OpenAI Math, commit a2bbc6fd79ca59f967fa6599169d1e688ca75185,
FiniteFactorization.lean. Importing only Model avoids the old unshifted decoder.
-/

namespace PSDHighGirth.ShiftedMatching

open OAI.PerfectMatchingPSD
open scoped BigOperators

universe u v

/-- A real PSD factorization of the actual finite matrix S. -/
def HasPSDFactors {I : Type u} {J : Type v} (S : I → J → ℝ) (r : ℕ) : Prop :=
  ∃ (A : I → Matrix (Fin r) (Fin r) ℝ)
    (B : J → Matrix (Fin r) (Fin r) ℝ),
    (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧
    ∀ i j, S i j = Matrix.trace (A i * B j)

noncomputable def psdRankOf {I : Type u} {J : Type v} (S : I → J → ℝ) : ℕ :=
  sInf {r : ℕ | 0 < r ∧ HasPSDFactors S r}

noncomputable def shiftedSlack {n : ℕ} (ρ : ℝ) (U : OddCut n)
    (M : PerfectMatching n) : ℝ :=
  (crossingCount U.1 M : ℝ) - 1 + ρ

noncomputable def shiftedPsdRank (n : ℕ) (ρ : ℝ) : ℕ :=
  psdRankOf (shiftedSlack (n := n) ρ)

lemma endpoint_count {n : ℕ} (U : Finset (Fin n)) (M : PerfectMatching n) :
    (∑ e ∈ M.1, ((if e.1.1 ∈ U then 1 else 0) +
      (if e.1.2 ∈ U then 1 else 0) : ℕ)) = U.card := by
  classical
  have pair_count (e : Edge n) :
      (∑ v ∈ U, (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ)) =
        (if e.1.1 ∈ U then 1 else 0) + (if e.1.2 ∈ U then 1 else 0) := by
    have pointwise (v : Fin n) :
        (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ) =
          (if e.1.1 = v then 1 else 0) + (if e.1.2 = v then 1 else 0) := by
      have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
      by_cases h₁ : e.1.1 = v <;> by_cases h₂ : e.1.2 = v <;> simp_all
    simp_rw [pointwise]
    simp [Finset.sum_add_distrib]
  calc
    _ = ∑ e ∈ M.1, ∑ v ∈ U,
        (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro e _
      exact (pair_count e).symm
    _ = ∑ v ∈ U, ∑ e ∈ M.1,
        (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ v ∈ U, (M.1.filter fun e => e.1.1 = v ∨ e.1.2 = v).card := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = U.card := by
      have hm : ∀ v : Fin n,
          (M.1.filter fun e => e.1.1 = v ∨ e.1.2 = v).card = 1 := M.2
      simp [hm]

lemma cut_degree_identity {n : ℕ} (U : Finset (Fin n)) (M : PerfectMatching n) :
    U.card = 2 * (M.1.filter fun e => e.1.1 ∈ U ∧ e.1.2 ∈ U).card +
      crossingCount U M := by
  classical
  rw [← endpoint_count U M]
  have term (e : Edge n) :
      ((if e.1.1 ∈ U then 1 else 0) + (if e.1.2 ∈ U then 1 else 0) : ℕ) =
        2 * (if e.1.1 ∈ U ∧ e.1.2 ∈ U then 1 else 0) +
          (if Crosses U e then 1 else 0) := by
    by_cases h₁ : e.1.1 ∈ U <;> by_cases h₂ : e.1.2 ∈ U <;>
      simp [h₁, h₂, Crosses]
  simp_rw [term]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_boole, Nat.cast_id, crossingCount]

lemma crossingCount_pos {n : ℕ} (U : OddCut n) (M : PerfectMatching n) :
    0 < crossingCount U.1 M := by
  obtain ⟨k, hk⟩ := U.2
  have h := cut_degree_identity U.1 M
  omega

lemma crossingCount_singleton {n : ℕ} (v : Fin n) (M : PerfectMatching n) :
    crossingCount {v} M = 1 := by
  classical
  have hempty :
      (M.1.filter fun e => e.1.1 ∈ ({v} : Finset (Fin n)) ∧ e.1.2 ∈ ({v} : Finset (Fin n))) =
        ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp he
    have h₁' : e.1.1 = v := by simpa using h₁
    have h₂' : e.1.2 = v := by simpa using h₂
    exact (ne_of_lt e.2) (h₁'.trans h₂'.symm)
  have h := cut_degree_identity ({v} : Finset (Fin n)) M
  rw [hempty] at h
  simpa using h.symm

noncomputable def singletonOddCut {n : ℕ} (v : Fin n) : OddCut n :=
  ⟨{v}, by simp⟩

lemma shiftedSlack_singleton {n : ℕ} (ρ : ℝ) (v : Fin n) (M : PerfectMatching n) :
    shiftedSlack ρ (singletonOddCut v) M = ρ := by
  simp [shiftedSlack, singletonOddCut, crossingCount_singleton]

lemma shift_le_shiftedSlack {n : ℕ} (ρ : ℝ) (U : OddCut n)
    (M : PerfectMatching n) : ρ ≤ shiftedSlack ρ U M := by
  have h : (1 : ℝ) ≤ crossingCount U.1 M := by
    exact_mod_cast (crossingCount_pos U M : 1 ≤ crossingCount U.1 M)
  dsimp [shiftedSlack]
  linarith

lemma shiftedSlack_nonneg {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (U : OddCut n) (M : PerfectMatching n) : 0 ≤ shiftedSlack ρ U M :=
  hρ.trans (shift_le_shiftedSlack ρ U M)

lemma shiftedSlack_pos {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (U : OddCut n) (M : PerfectMatching n) : 0 < shiftedSlack ρ U M :=
  hρ.trans_le (shift_le_shiftedSlack ρ U M)

lemma shiftedSlack_le_vertices {n : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (U : OddCut n) (M : PerfectMatching n) : shiftedSlack ρ U M ≤ n := by
  have hd := cut_degree_identity U.1 M
  have hcard : U.1.card ≤ n := by simpa using Finset.card_le_univ U.1
  have hc : crossingCount U.1 M ≤ n := by omega
  have hc' : (crossingCount U.1 M : ℝ) ≤ n := by exact_mod_cast hc
  dsimp [shiftedSlack]
  linarith

lemma crosses_compl {n : ℕ} (U : Finset (Fin n)) (e : Edge n) :
    Crosses Uᶜ e ↔ Crosses U e := by
  classical
  simp only [Crosses, Finset.mem_compl, not_not]
  tauto

lemma crossingCount_compl {n : ℕ} (U : Finset (Fin n))
    (M : PerfectMatching n) : crossingCount Uᶜ M = crossingCount U M := by
  classical
  unfold crossingCount
  congr 1
  apply Finset.filter_congr
  intro e _
  exact crosses_compl U e

noncomputable def complementOddCut {n : ℕ} (hn : Even n) (U : OddCut n) :
    OddCut n := by
  classical
  refine ⟨U.1ᶜ, ?_⟩
  have hc : U.1.card ≤ n := by simpa using Finset.card_le_univ U.1
  obtain ⟨k, hk⟩ := hn
  obtain ⟨l, hl⟩ := U.2
  refine ⟨k-l-1, ?_⟩
  rw [Finset.card_compl, Fintype.card_fin]
  omega

lemma complementOddCut_card {n : ℕ} (hn : Even n) (U : OddCut n) :
    (complementOddCut hn U).1.card = n - U.1.card := by
  classical
  change U.1ᶜ.card = n - U.1.card
  rw [Finset.card_compl, Fintype.card_fin]

lemma shiftedSlack_complement {n : ℕ} (hn : Even n) (ρ : ℝ) (U : OddCut n)
    (M : PerfectMatching n) :
    shiftedSlack ρ (complementOddCut hn U) M = shiftedSlack ρ U M := by
  dsimp [shiftedSlack, complementOddCut]
  rw [crossingCount_compl]

abbrev SmallOddCut (n : ℕ) := {U : OddCut n // 2 * U.1.card ≤ n}

noncomputable def smallRepresentative {n : ℕ} (hn : Even n) (U : OddCut n) :
    SmallOddCut n := by
  classical
  by_cases h : 2 * U.1.card ≤ n
  · exact ⟨U, h⟩
  · refine ⟨complementOddCut hn U, ?_⟩
    rw [complementOddCut_card]
    have hc : U.1.card ≤ n := by simpa using Finset.card_le_univ U.1
    omega

lemma shiftedSlack_smallRepresentative {n : ℕ} (hn : Even n) (ρ : ℝ)
    (U : OddCut n) (M : PerfectMatching n) :
    shiftedSlack ρ (smallRepresentative hn U).1 M = shiftedSlack ρ U M := by
  classical
  by_cases h : 2 * U.1.card ≤ n
  · simp [smallRepresentative, h]
  · simp [smallRepresentative, h, shiftedSlack_complement]

theorem factors_iff_smallRows {n : ℕ} (hn : Even n) (ρ : ℝ) (r : ℕ) :
    HasPSDFactors (shiftedSlack (n := n) ρ) r ↔
      HasPSDFactors (fun (U : SmallOddCut n) M => shiftedSlack ρ U.1 M) r := by
  constructor
  · rintro ⟨A, B, hA, hB, hpair⟩
    exact ⟨fun U => A U.1, B, fun U => hA U.1, hB, fun U M => hpair U.1 M⟩
  · rintro ⟨A, B, hA, hB, hpair⟩
    refine ⟨fun U => A (smallRepresentative hn U), B,
      fun U => hA (smallRepresentative hn U), hB, ?_⟩
    intro U M
    exact (shiftedSlack_smallRepresentative hn ρ U M).symm.trans
      (hpair (smallRepresentative hn U) M)

theorem rank_eq_smallRows {n : ℕ} (hn : Even n) (ρ : ℝ) :
    shiftedPsdRank n ρ =
      psdRankOf (fun (U : SmallOddCut n) M => shiftedSlack ρ U.1 M) := by
  unfold shiftedPsdRank psdRankOf
  congr 1
  ext r
  exact and_congr Iff.rfl (factors_iff_smallRows hn ρ r)

lemma exists_diagonal_factors {I : Type u} {J : Type v} [Finite J]
    (S : I → J → ℝ) (hS : ∀ i j, 0 ≤ S i j) :
    ∃ r : ℕ, 0 < r ∧ HasPSDFactors S r := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let e := Fintype.equivFin (Option J)
  let a (i : I) (k : Option J) : ℝ := k.elim 0 (S i)
  let b (j : J) (k : Option J) : ℝ := if k = some j then 1 else 0
  refine ⟨Fintype.card (Option J), by simp,
    (fun i => (Matrix.diagonal (a i)).submatrix e.symm e.symm),
    (fun j => (Matrix.diagonal (b j)).submatrix e.symm e.symm), ?_, ?_, ?_⟩
  · intro i
    apply Matrix.PosSemidef.submatrix
    apply Matrix.PosSemidef.diagonal
    intro k
    cases k with
    | none => exact le_rfl
    | some j => exact hS i j
  · intro j
    apply Matrix.PosSemidef.submatrix
    apply Matrix.PosSemidef.diagonal
    intro k
    dsimp [b]
    split_ifs <;> norm_num
  · intro i j
    rw [Matrix.submatrix_mul_equiv, Matrix.diagonal_mul_diagonal,
      Matrix.submatrix_diagonal _ _ e.symm.injective, Matrix.trace_diagonal]
    dsimp only [Function.comp_def]
    rw [e.symm.sum_comp (fun k => a i k * b j k)]
    simp [a, b]

lemma shifted_factor_orders_nonempty (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    {r : ℕ | 0 < r ∧ HasPSDFactors (shiftedSlack (n := n) ρ) r}.Nonempty :=
  exists_diagonal_factors _ (shiftedSlack_nonneg hρ)

theorem shiftedPsdRank_pos (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < shiftedPsdRank n ρ :=
  (Nat.sInf_mem (shifted_factor_orders_nonempty n hρ)).1

theorem shiftedPsdRank_attained (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasPSDFactors (shiftedSlack (n := n) ρ) (shiftedPsdRank n ρ) :=
  (Nat.sInf_mem (shifted_factor_orders_nonempty n hρ)).2

theorem shiftedPsdRank_le {n r : ℕ} (ρ : ℝ) (hr : 0 < r)
    (h : HasPSDFactors (shiftedSlack (n := n) ρ) r) :
    shiftedPsdRank n ρ ≤ r :=
  Nat.sInf_le ⟨hr, h⟩

lemma shiftedSlack_of_one_crossing {n : ℕ} (ρ : ℝ) (U : OddCut n)
    (M : PerfectMatching n) (h : crossingCount U.1 M = 1) :
    shiftedSlack ρ U M = ρ := by
  simp [shiftedSlack, h]

lemma shiftedSlack_ne_zero {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (U : OddCut n) (M : PerfectMatching n) : shiftedSlack ρ U M ≠ 0 :=
  ne_of_gt (shiftedSlack_pos hρ U M)

noncomputable def edgeRow {n : ℕ} (U : OddCut n) (e : Edge n) : ℝ := by
  classical
  exact if Crosses U.1 e then 1 else 0

noncomputable def edgeColumn {n : ℕ} (M : PerfectMatching n) (e : Edge n) : ℝ :=
  if e ∈ M.1 then 1 else 0

lemma shiftedSlack_one_eq_edge_sum {n : ℕ} (U : OddCut n) (M : PerfectMatching n) :
    shiftedSlack 1 U M = ∑ e, edgeRow U e * edgeColumn M e := by
  classical
  have hterm (e : Edge n) :
      edgeRow U e * edgeColumn M e =
        (if e ∈ M.1 ∧ Crosses U.1 e then 1 else 0 : ℝ) := by
    by_cases h₁ : e ∈ M.1 <;> by_cases h₂ : Crosses U.1 e <;>
      simp [edgeRow, edgeColumn, h₁, h₂]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hfilter :
      Finset.univ.filter (fun e : Edge n => e ∈ M.1 ∧ Crosses U.1 e) =
        M.1.filter (Crosses U.1) := by
    ext e
    simp
  rw [hfilter]
  simp [shiftedSlack, crossingCount]

/-- The excluded endpoint rho = 1 has a diagonal factorization indexed by edges. -/
theorem endpoint_one_factorization (n : ℕ) :
    HasPSDFactors (shiftedSlack (n := n) 1) (Fintype.card (Edge n)) := by
  classical
  let e := Fintype.equivFin (Edge n)
  refine ⟨(fun U => (Matrix.diagonal (edgeRow U)).submatrix e.symm e.symm),
    (fun M => (Matrix.diagonal (edgeColumn M)).submatrix e.symm e.symm), ?_, ?_, ?_⟩
  · intro U
    apply Matrix.PosSemidef.submatrix
    apply Matrix.PosSemidef.diagonal
    intro i
    dsimp [edgeRow]
    split_ifs <;> norm_num
  · intro M
    apply Matrix.PosSemidef.submatrix
    apply Matrix.PosSemidef.diagonal
    intro i
    dsimp [edgeColumn]
    split_ifs <;> norm_num
  · intro U M
    rw [Matrix.submatrix_mul_equiv, Matrix.diagonal_mul_diagonal,
      Matrix.submatrix_diagonal _ _ e.symm.injective, Matrix.trace_diagonal]
    dsimp only [Function.comp_def]
    rw [e.symm.sum_comp (fun i => edgeRow U i * edgeColumn M i)]
    exact shiftedSlack_one_eq_edge_sum U M

theorem endpoint_one_rank_le_square {n : ℕ} (hn : 2 ≤ n) :
    shiftedPsdRank n 1 ≤ n * n := by
  classical
  let e : Edge n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  letI : Nonempty (Edge n) := ⟨e⟩
  have he : 0 < Fintype.card (Edge n) := Fintype.card_pos
  have hcard : Fintype.card (Edge n) ≤ n * n := by
    calc
      _ ≤ Fintype.card (Fin n × Fin n) := Fintype.card_subtype_le _
      _ = n * n := by simp
  exact (shiftedPsdRank_le 1 he (endpoint_one_factorization n)).trans hcard

end PSDHighGirth.ShiftedMatching

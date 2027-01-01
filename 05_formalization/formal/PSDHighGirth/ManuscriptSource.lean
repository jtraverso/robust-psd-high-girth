import PSDHighGirth.ShiftedRankSource

/-! Independent endpoint audit. The statement below expands the row, column,
matrix-entry, and factorization definitions and uses no PSD-rank definition.
It certifies the ordinary order of arbitrary real PSD factors for the shifted
odd-cut/perfect-matching matrix, directly. -/

namespace PSDHighGirth.ManuscriptSourceAudit

open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

abbrev AuditEdge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

abbrev AuditMatching (n : ℕ) :=
  {M : Finset (AuditEdge n) //
    ∀ v : Fin n, (M.filter fun e => e.1.1 = v ∨ e.1.2 = v).card = 1}

abbrev AuditOddSet (n : ℕ) := {U : Finset (Fin n) // Odd U.card}

noncomputable def auditEntry {n : ℕ} (U : AuditOddSet n)
    (M : AuditMatching n) : ℝ := by
  classical
  exact ((M.1.filter fun e =>
    (e.1.1 ∈ U.1 ∧ e.1.2 ∉ U.1) ∨
    (e.1.1 ∉ U.1 ∧ e.1.2 ∈ U.1)).card : ℝ) - 1 + 1/2

theorem actual_factor_order_exponential :
    ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → Even n → ∀ r : ℕ,
        ∀ (A : AuditOddSet n → Matrix (Fin r) (Fin r) ℝ)
          (B : AuditMatching n → Matrix (Fin r) (Fin r) ℝ),
        (∀ U, (A U).PosSemidef) → (∀ M, (B M).PosSemidef) →
        (∀ U M, auditEntry U M = Matrix.trace (A U * B M)) →
        (2 : ℝ) ^ (β * (n : ℝ)) ≤ (r : ℝ) := by
  refine ⟨PSDHighGirth.ShiftedRankParameters.sourceExponent,
    PSDHighGirth.ShiftedRankParameters.sourceExponent_pos,
    PSDHighGirth.ShiftedRankParameters.vertexThreshold
      PSDHighGirth.ShiftedRankParameters.sourceCellSize, ?_⟩
  intro n hn heven r A B hA hB htrace
  have hf : PSDHighGirth.ShiftedMatching.HasPSDFactors
      (PSDHighGirth.ShiftedMatching.shiftedSlack (n := n) (1/2 : ℝ)) r := by
    refine ⟨A, B, hA, hB, ?_⟩
    intro U M
    simpa only [auditEntry, PSDHighGirth.ShiftedMatching.shiftedSlack,
      OAI.PerfectMatchingPSD.crossingCount, OAI.PerfectMatchingPSD.Crosses] using htrace U M
  have hr : 2 ^ (PSDHighGirth.ShiftedRankParameters.cellCount
      PSDHighGirth.ShiftedRankParameters.sourceCellSize n) < r := by
    by_contra! h
    exact PSDHighGirth.ShiftedRankSource.no_small_factors heven hn h hf
  apply (PSDHighGirth.ShiftedRankParameters.exponential_count_bound n hn).trans
  exact_mod_cast hr.le

#print axioms actual_factor_order_exponential
#check @actual_factor_order_exponential

end PSDHighGirth.ManuscriptSourceAudit

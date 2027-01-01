import PSDHighGirth.MainTheoremA

/-!
R06 — Explicit central theorem at relative error 1/N.

This is a checked specialization and reformulation of R05's main_theorem_A.
It introduces no source-rank hypothesis, completion hypothesis, or new axiom.
The square-root form is exactly sqrt(N / log N), with the natural logarithm.
-/

namespace PSDHighGirth.Manuscript

open OAI.PerfectMatchingPSD PSDHighGirth.MatchingPolytope PSDHighGirth.Graph
attribute [local instance] Classical.propDecidable

/-- Arbitrarily large simple cubic graphs, connected after every vertex deletion,
with girth at least log₂(N)-1, force PSD lifts of order at least
2^(c * sqrt(N/log N)) for every multiplicative outer approximation of error 1/N.
The positive constant is chosen before the size threshold and before the body. -/
theorem central_barrier_inverse_order :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ,
      ∃ N g : ℕ, ∃ H : SimpleGraph (Fin N),
        M ≤ N ∧ 4 ≤ N ∧ 4 ≤ g ∧
        (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
        (∀ v, (H.induce {x | x ≠ v}).Connected) ∧
        Real.log (N : ℝ) / Real.log 2 - 1 ≤ (g : ℝ) ∧
        ∀ (K : Set (Edge N → ℝ)) (q : ℕ),
          HasAffinePSDLift K q → polytope H ⊆ K →
          K ⊆ (fun y => (1 + 1 / (N : ℝ)) • y) '' polytope H →
          (2 : ℝ) ^ (c * Real.sqrt ((N : ℝ) / Real.log (N : ℝ))) ≤ (q : ℝ) := by
  refine ⟨robustExponentConstant, robustExponentConstant_pos, ?_⟩
  intro M
  obtain ⟨N, g, H, hMN, hN, hg, hdegree, hgirth, hdeleted, hlog, hbound⟩ :=
    main_theorem_A 1 (by norm_num) M
  refine ⟨N, g, H, hMN, hN, hg, hdegree, hgirth, hdeleted, hlog, ?_⟩
  intro K q hlift hinner houter
  have houter' : K ⊆
      (fun y => (1 + (N : ℝ) ^ (-(1 : ℝ))) • y) '' polytope H := by
    simpa only [Real.rpow_neg_one, one_div] using houter
  have hq := hbound K q hlift hinner houter'
  have hroot : Real.sqrt ((N : ℝ) / Real.log (N : ℝ)) =
      (N : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (Real.log (N : ℝ)) := by
    calc
      _ = Real.sqrt (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) :=
        Real.sqrt_div (Nat.cast_nonneg N) _
      _ = _ := by rw [Real.sqrt_eq_rpow (N : ℝ)]
  rw [hroot, ← mul_div_assoc]
  simpa only [min_self] using hq

#print axioms central_barrier_inverse_order

end PSDHighGirth.Manuscript

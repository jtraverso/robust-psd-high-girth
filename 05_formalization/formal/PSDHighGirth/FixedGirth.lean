import PSDHighGirth.MainTheoremA

/-! Fixed target girth removes the selector's logarithmic size factor.
The statement uses the ordinary full matching polytope and arbitrary
real affine PSD lifts. No rank theorem is assumed. -/
namespace PSDHighGirth.FixedGirth
open HostEmbedding Graph Parameters MatchingPolytope
  ShiftedRankParameters OAI.PerfectMatchingPSD
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def sizeCoefficient (g : ℕ) : ℕ := g + 2 ^ g

lemma sizeCoefficient_pos (g : ℕ) : 0 < sizeCoefficient g := by
  unfold sizeCoefficient
  positivity

lemma host_order_le_quadratic {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    hostSize n g ≤ sizeCoefficient g * n ^ 2 := by
  have hc : coreOrder n g ≤ n ^ 2 * g := by
    have h := core_upper hn hg
    omega
  have hn1 : 1 ≤ n ^ 2 := by nlinarith
  have hr : 2 ^ g ≤ n ^ 2 * 2 ^ g := by
    simpa using Nat.mul_le_mul_right (2 ^ g) hn1
  unfold hostSize sizeCoefficient
  nlinarith

noncomputable def exponentConstant (g : ℕ) : ℝ :=
  sourceExponent / Real.sqrt (sizeCoefficient g : ℝ)

lemma exponentConstant_pos (g : ℕ) : 0 < exponentConstant g := by
  apply div_pos sourceExponent_pos
  apply Real.sqrt_pos.mpr
  exact_mod_cast sizeCoefficient_pos g

lemma exponent_comparison {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    exponentConstant g * Real.sqrt (hostSize n g : ℝ) ≤
      sourceExponent * (n : ℝ) := by
  have hc : 0 < (sizeCoefficient g : ℝ) := by exact_mod_cast sizeCoefficient_pos g
  have hs : 0 < Real.sqrt (sizeCoefficient g : ℝ) := Real.sqrt_pos.mpr hc
  have hN : (hostSize n g : ℝ) ≤ (sizeCoefficient g : ℝ) * (n : ℝ)^2 := by
    exact_mod_cast host_order_le_quadratic hn hg
  have hroot : Real.sqrt (hostSize n g : ℝ) ≤
      Real.sqrt (sizeCoefficient g : ℝ) * (n : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have he := Real.sq_sqrt hc.le
      nlinarith
  unfold exponentConstant
  calc
    _ ≤ (sourceExponent / Real.sqrt (sizeCoefficient g : ℝ)) *
        (Real.sqrt (sizeCoefficient g : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hroot (div_nonneg sourceExponent_pos.le hs.le)
    _ = _ := by field_simp

/-- Every fixed target girth admits arbitrarily large cubic, 2-vertex-connected
hosts whose inverse-order approximations require order exp(Omega_g(sqrt(N))). -/
theorem fixed_girth_inverse_order (g : ℕ) (hg : 4 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ,
      ∃ N : ℕ, ∃ H : SimpleGraph (Fin N),
        M ≤ N ∧ 4 ≤ N ∧
        (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
        (∀ v, (H.induce {x | x ≠ v}).Connected) ∧
        ∀ (K : Set (Edge N → ℝ)) (q : ℕ),
          HasAffinePSDLift K q → polytope H ⊆ K →
          K ⊆ (fun y => (1 + 1 / (N : ℝ)) • y) '' polytope H →
          (2 : ℝ) ^ (c * Real.sqrt (N : ℝ)) ≤ (q : ℝ) := by
  refine ⟨exponentConstant g, exponentConstant_pos g, ?_⟩
  intro M
  let n : ℕ := 2 * (M + vertexThreshold sourceCellSize + 4)
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hnM : M ≤ n := by dsimp [n]; omega
  have hlarge : vertexThreshold sourceCellSize ≤ n := by dsimp [n]; omega
  have heven : Even n := ⟨M + vertexThreshold sourceCellSize + 4, by dsimp [n]; omega⟩
  obtain ⟨H,hdegree,hgirth,hconn,htransfer⟩ :=
    exists_cubic_host_exponential_transfer n g hn heven hg hlarge
  have hsource : n ≤ hostSize n g := completedOrder_ge_source n g
  have hNpos : (0 : ℝ) < hostSize n g := by exact_mod_cast (by omega : 0 < hostSize n g)
  have hcore : (coreOrder n g : ℝ) ≤ hostSize n g := by
    exact_mod_cast (Nat.le_add_right (coreOrder n g) (2 ^ g))
  have hbudget : (1 / (hostSize n g : ℝ)) * (coreOrder n g : ℝ) ≤ 1 := by
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hNpos).mpr hcore
  refine ⟨hostSize n g,H,hnM.trans hsource,hn.trans hsource,
    hdegree,hgirth,hconn,?_⟩
  intro K q hlift hinner houter
  have hq := htransfer (1 / (hostSize n g : ℝ)) (one_div_nonneg.mpr hNpos.le)
    hbudget K q hlift hinner houter
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (exponent_comparison hn hg)).trans hq

#print axioms fixed_girth_inverse_order
end PSDHighGirth.FixedGirth

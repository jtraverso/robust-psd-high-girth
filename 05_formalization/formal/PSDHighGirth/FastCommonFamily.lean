import PSDHighGirth.FastCommonParameters
import PSDHighGirth.FastCommonRate

/-! One faster host sequence, fixed independently of the precision exponent.
The source order is 2^(k+8), and target girth is
(k+8)*ceil(log₂(k+8)). -/
namespace PSDHighGirth.FastCommonFamily
open Graph Parameters ShiftedMatching ShiftedRankParameters ShiftedRankSource
  HostEmbedding MatchingPolytope OAI.PerfectMatchingPSD
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def familyOrder (k : ℕ) : ℕ := FastCommonParameters.order (k+8)
def familyGirth (k : ℕ) : ℕ := FastCommonParameters.girth (k+8)
def familySource (k : ℕ) : ℕ := 2^(k+8)

private theorem host_exists (k : ℕ) :
    ∃ H : SimpleGraph (Fin (familyOrder k)),
      (∀ v, H.degree v=3) ∧ GirthAtLeast H (familyGirth k) ∧
      (∀ v, (H.induce {x | x≠v}).Connected) ∧
      ∀ ε : ℝ, 0≤ε → ε*(coreOrder (familySource k) (familyGirth k) : ℝ)≤1 →
      ∀ (K : Set (Edge (familyOrder k) → ℝ)) (q : ℕ),
        HasAffinePSDLift K q → polytope H ⊆ K →
        K ⊆ (fun y => (1+ε) • y) '' polytope H →
        shiftedPsdRank (familySource k) (1/2)≤q+1 := by
  exact exists_cubic_host_robust_transfer (2^(k+8))
    (FastCommonParameters.girth (k+8))
    (familyB_source_large (by omega)) (familyB_even (by omega))
    (FastCommonParameters.girth_large (by omega))

noncomputable def commonHost (k : ℕ) : SimpleGraph (Fin (familyOrder k)) :=
  Classical.choose (host_exists k)

theorem commonHost_spec (k : ℕ) :
    (∀ v, (commonHost k).degree v=3) ∧ GirthAtLeast (commonHost k) (familyGirth k) ∧
      (∀ v, ((commonHost k).induce {x | x≠v}).Connected) ∧
      ∀ ε : ℝ, 0≤ε → ε*(coreOrder (familySource k) (familyGirth k) : ℝ)≤1 →
      ∀ (K : Set (Edge (familyOrder k) → ℝ)) (q : ℕ),
        HasAffinePSDLift K q → polytope (commonHost k) ⊆ K →
        K ⊆ (fun y => (1+ε) • y) '' polytope (commonHost k) →
        shiftedPsdRank (familySource k) (1/2)≤q+1 :=
  Classical.choose_spec (host_exists k)

theorem family_order_bounds (k : ℕ) :
    2^(familyGirth k)≤familyOrder k ∧ familyOrder k≤2^(familyGirth k+1) :=
  FastCommonParameters.order_bounds (by omega)

theorem family_girth_log (k : ℕ) :
    0<Real.log (familyOrder k) ∧
    Real.log (familyOrder k)/Real.log 2-1≤(familyGirth k : ℝ) := by
  have h := FastCommonParameters.log_bounds (show 8≤k+8 by omega)
  exact ⟨h.1,h.2.2⟩

theorem family_unbounded (M : ℕ) : ∃ k : ℕ, M≤familyOrder k := by
  refine ⟨M,?_⟩
  have hp := (M+8).lt_two_pow_self
  have hc := completedOrder_ge_source (2^(M+8)) (familyGirth M)
  change M≤completedOrder (2^(M+8)) (familyGirth M)
  omega

/-- The full source exponential rate holds eventually for every positive
precision exponent, on a single host sequence chosen before that exponent. -/
theorem every_precision_source {a : ℝ} (ha : 0<a) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀≤k →
    ∀ (K : Set (Edge (familyOrder k) → ℝ)) (q : ℕ),
      HasAffinePSDLift K q → polytope (commonHost k) ⊆ K →
      K ⊆ (fun y => (1+(familyOrder k : ℝ)^(-a)) • y) '' polytope (commonHost k) →
      (2 : ℝ)^(sourceExponent*(familySource k : ℝ))≤(q : ℝ) := by
  obtain ⟨Kp,hKp,hprecision⟩ := FastCommonParameters.every_precision ha
  refine ⟨max Kp (vertexThreshold sourceCellSize),?_⟩
  intro k hk K q hlift hinner houter
  have hkp : Kp≤k+8 := by omega
  have hbudget := hprecision (k+8) hkp
  have hlarge : vertexThreshold sourceCellSize≤familySource k := by
    have hp := (k+8).lt_two_pow_self
    unfold familySource
    omega
  have heven : Even (familySource k) := familyB_even (by omega)
  have hRank := (commonHost_spec k).2.2.2 ((familyOrder k : ℝ)^(-a))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbudget K q hlift hinner houter
  have hstrict := shifted_rank_gt_power heven hlarge
  have hq : 2^(cellCount sourceCellSize (familySource k))≤q := by omega
  apply (exponential_count_bound (familySource k) hlarge).trans
  exact_mod_cast hq

#print axioms every_precision_source

/-- A faster common-family rate, expressed entirely in the host order. -/
theorem every_precision {a : ℝ} (ha : 0<a) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀≤k →
    ∀ (K : Set (Edge (familyOrder k) → ℝ)) (q : ℕ),
      HasAffinePSDLift K q → polytope (commonHost k) ⊆ K →
      K ⊆ (fun y => (1+(familyOrder k : ℝ)^(-a)) • y) '' polytope (commonHost k) →
      (2 : ℝ)^((familyOrder k : ℝ)^
        (1/(2*Real.logb 2 (Real.logb 2 (familyOrder k : ℝ)))))≤(q : ℝ) := by
  obtain ⟨Kr,hKr,hrate⟩ := FastCommonRate.source_rate_bound
  obtain ⟨Kp,hprecision⟩ := every_precision_source ha
  refine ⟨max Kr Kp,?_⟩
  intro k hk K q hlift hinner houter
  have hkr : Kr ≤ k+8 := by omega
  have hkp : Kp ≤ k := (le_max_right _ _).trans hk
  have hc := hrate (k+8) (familyOrder k) hkr
    (family_order_bounds k).1 (family_order_bounds k).2
  have hq := hprecision k hkp K q hlift hinner houter
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hc).trans hq

/-- The host sequence is chosen before a. It has logarithmic girth, is cubic
and 2-vertex-connected, has unbounded order, and supports the displayed
superpolynomial lower bound at every fixed inverse-polynomial precision. -/
theorem universal_family :
    (∀ k : ℕ,
      (∀ v, (commonHost k).degree v=3) ∧
      GirthAtLeast (commonHost k) (familyGirth k) ∧
      (∀ v, ((commonHost k).induce {x | x≠v}).Connected) ∧
      Real.log (familyOrder k)/Real.log 2-1≤(familyGirth k : ℝ) ∧
      2^(familyGirth k)≤familyOrder k ∧ familyOrder k≤2^(familyGirth k+1)) ∧
    (∀ M : ℕ, ∃ k : ℕ, M≤familyOrder k) ∧
    (∀ a : ℝ, 0<a →
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀≤k →
      ∀ (K : Set (Edge (familyOrder k) → ℝ)) (q : ℕ),
        HasAffinePSDLift K q → polytope (commonHost k) ⊆ K →
        K ⊆ (fun y => (1+(familyOrder k : ℝ)^(-a)) • y) '' polytope (commonHost k) →
        (2 : ℝ)^((familyOrder k : ℝ)^
          (1/(2*Real.logb 2 (Real.logb 2 (familyOrder k : ℝ)))))≤(q : ℝ)) := by
  refine ⟨?_,family_unbounded,?_⟩
  · intro k
    have h := commonHost_spec k
    exact ⟨h.1,h.2.1,h.2.2.1,(family_girth_log k).2,
      (family_order_bounds k).1,(family_order_bounds k).2⟩
  · intro a ha
    exact every_precision ha

#print axioms universal_family
end PSDHighGirth.FastCommonFamily

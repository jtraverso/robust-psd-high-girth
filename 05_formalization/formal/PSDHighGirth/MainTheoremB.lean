import PSDHighGirth.MainBridge
import PSDHighGirth.ShiftedRankSource
import PSDHighGirth.UniversalParameters

namespace PSDHighGirth.MainTheoremB
open Graph Parameters ShiftedMatching ShiftedRankParameters ShiftedRankSource
  HostEmbedding MatchingPolytope OAI.PerfectMatchingPSD
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def familyOrder (k : ℕ) : ℕ := familyBOrder (k+4)
def familyGirth (k : ℕ) : ℕ := (k+4)^2
def familySource (k : ℕ) : ℕ := 2^(k+4)

private theorem host_exists (k : ℕ) :
    ∃ H : SimpleGraph (Fin (familyOrder k)),
      (∀ v, H.degree v=3) ∧ GirthAtLeast H (familyGirth k) ∧
      (∀ v, (H.induce {x | x≠v}).Connected) ∧
      ∀ ε : ℝ, 0≤ε → ε*(coreOrder (familySource k) (familyGirth k) : ℝ)≤1 →
      ∀ (K : Set (Edge (familyOrder k) → ℝ)) (q : ℕ),
        HasAffinePSDLift K q → polytope H ⊆ K →
        K ⊆ (fun y => (1+ε) • y) '' polytope H →
        shiftedPsdRank (familySource k) (1/2)≤q+1 := by
  exact exists_cubic_host_robust_transfer (2^(k+4)) ((k+4)^2)
    (familyB_source_large (by omega)) (familyB_even (by omega))
    (by
      have : 4≤k+4 := by omega
      nlinarith)

/-- A single graph family, chosen independently of the precision exponent a. -/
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
  familyB_order_bounds (by omega)

theorem family_girth_log (k : ℕ) :
    0<Real.log (familyOrder k) ∧
    Real.log (familyOrder k)/Real.log 2-1≤(familyGirth k : ℝ) := by
  have h := familyB_log_bounds (show 4≤k+4 by omega)
  exact ⟨h.1,by simpa only [familyOrder,familyGirth,Nat.cast_pow] using h.2.2⟩

theorem family_unbounded (M : ℕ) : ∃ k : ℕ, M≤familyOrder k := by
  refine ⟨M,?_⟩
  have hp := (M+4).lt_two_pow_self
  have hc := completedOrder_ge_source (2^(M+4)) ((M+4)^2)
  change M≤completedOrder (2^(M+4)) ((M+4)^2)
  omega

lemma exponent_comparison {k : ℕ} (hk : 4≤k) :
    (sourceExponent/2)*(2 : ℝ)^(Real.sqrt (Real.log (familyBOrder k)/Real.log 2)) ≤
      sourceExponent*((2^k : ℕ) : ℝ) := by
  let x : ℝ := Real.log (familyBOrder k)/Real.log 2
  have hkR : (4 : ℝ)≤k := by exact_mod_cast hk
  have hx : (k : ℝ)^2≤x := (familyB_log_bounds hk).2.1
  have hx1 : 1≤x := by nlinarith
  have hs : Real.sqrt x≤Real.sqrt (x-1)+1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have he := Real.sq_sqrt (show 0≤x-1 by linarith)
      have hp := Real.sqrt_nonneg (x-1)
      nlinarith
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) hs
  rw [Real.rpow_add (by norm_num : (0 : ℝ)<2),Real.rpow_one] at hp
  have hsource := familyB_source_exponent hk
  have htotal : (2 : ℝ)^(Real.sqrt x)≤2*((2^k : ℕ) : ℝ) := by
    calc
      _ ≤ (2 : ℝ)^(Real.sqrt (x-1))*2 := hp
      _ ≤ _ := by nlinarith
  calc
    _ ≤ (sourceExponent/2)*(2*((2^k : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left htotal (by have h := sourceExponent_pos; positivity)
    _ = _ := by ring

/-- Every fixed inverse polynomial precision has the same graph sequence as witness.
The threshold may depend on the precision exponent, but the sequence and positive
constant do not. -/
theorem every_precision {a : ℝ} (ha : 0<a) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀≤k →
    ∀ (K : Set (Edge (familyOrder k) → ℝ)) (q : ℕ),
      HasAffinePSDLift K q → polytope (commonHost k) ⊆ K →
      K ⊆ (fun y => (1+(familyOrder k : ℝ)^(-a)) • y) '' polytope (commonHost k) →
      (2 : ℝ)^((sourceExponent/2)*
        (2 : ℝ)^(Real.sqrt (Real.log (familyOrder k)/Real.log 2)))≤(q : ℝ) := by
  obtain ⟨Kp,hKp,hprecision⟩ := familyB_every_precision ha
  refine ⟨max Kp (vertexThreshold sourceCellSize),?_⟩
  intro k hk K q hlift hinner houter
  have hkp : Kp≤k+4 := by omega
  have hbudget := hprecision (k+4) hkp
  have hlarge : vertexThreshold sourceCellSize≤familySource k := by
    have hp := (k+4).lt_two_pow_self
    unfold familySource
    omega
  have heven : Even (familySource k) := familyB_even (by omega)
  have hRank := (commonHost_spec k).2.2.2 ((familyOrder k : ℝ)^(-a))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbudget K q hlift hinner houter
  have hstrict := shifted_rank_gt_power heven hlarge
  have hq : 2^(cellCount sourceCellSize (familySource k))≤q := by omega
  have hreal : (2 : ℝ)^(sourceExponent*(familySource k : ℝ))≤(q : ℝ) := by
    apply (exponential_count_bound (familySource k) hlarge).trans
    exact_mod_cast hq
  have hc := exponent_comparison (show 4≤k+4 by omega)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) hc).trans hreal

/-- Complete universal family statement: cubicity, logarithmic girth, connectivity
after deletion of any vertex, unbounded order, and a uniform stretched exponential
PSD lift lower bound for every inverse polynomial approximation accuracy. -/
theorem universal_family :
    (∀ k : ℕ,
      (∀ v, (commonHost k).degree v=3) ∧
      GirthAtLeast (commonHost k) (familyGirth k) ∧
      (∀ v, ((commonHost k).induce {x | x≠v}).Connected) ∧
      Real.log (familyOrder k)/Real.log 2-1≤(familyGirth k : ℝ) ∧
      2^(familyGirth k)≤familyOrder k ∧ familyOrder k≤2^(familyGirth k+1)) ∧
    (∀ M : ℕ, ∃ k : ℕ, M≤familyOrder k) ∧
    ∃ c : ℝ, 0<c ∧ ∀ a : ℝ, 0<a →
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀≤k →
      ∀ (K : Set (Edge (familyOrder k) → ℝ)) (q : ℕ),
        HasAffinePSDLift K q → polytope (commonHost k) ⊆ K →
        K ⊆ (fun y => (1+(familyOrder k : ℝ)^(-a)) • y) '' polytope (commonHost k) →
        (2 : ℝ)^(c*(2 : ℝ)^(Real.sqrt
          (Real.log (familyOrder k)/Real.log 2)))≤(q : ℝ) := by
  refine ⟨?_,family_unbounded,sourceExponent/2,?_,?_⟩
  · intro k
    have h := commonHost_spec k
    exact ⟨h.1,h.2.1,h.2.2.1,(family_girth_log k).2,
      (family_order_bounds k).1,(family_order_bounds k).2⟩
  · exact div_pos sourceExponent_pos (by norm_num)
  · intro a ha
    exact every_precision ha

#print axioms universal_family

end PSDHighGirth.MainTheoremB

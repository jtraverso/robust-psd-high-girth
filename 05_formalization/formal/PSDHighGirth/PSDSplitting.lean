import PSDHighGirth.BinaryPSDSplitting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

namespace PSDHighGirth.PSDSplitting

open Matrix
open BinaryPSDSplitting
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma frobeniusSq_transpose (A : Matrix ι ι ℝ) : frobeniusSq Aᵀ = frobeniusSq A := by
  exact Finset.sum_comm

lemma frobeniusSq_projection_left (A P : Matrix ι ι ℝ)
    (hP : IsOrthogonalProjection P) :
    frobeniusSq (P*A) = Matrix.trace (Aᵀ*P*A) := by
  rw [frobeniusSq_eq_trace]
  simp only [Matrix.transpose_mul, hP.1, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P, hP.2]

lemma frobeniusSq_projection_left_le (A P : Matrix ι ι ℝ)
    (hP : IsOrthogonalProjection P) : frobeniusSq (P*A) ≤ frobeniusSq A := by
  have hQ := complement_projection hP
  have he : frobeniusSq (P*A) + frobeniusSq ((1-P)*A) = frobeniusSq A := by
    rw [frobeniusSq_projection_left A P hP,
      frobeniusSq_projection_left A (1-P) hQ, frobeniusSq_eq_trace]
    rw [← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add]
    simp
  linarith [frobeniusSq_nonneg ((1-P)*A)]

lemma frobeniusSq_projection_right_le (A P : Matrix ι ι ℝ)
    (hP : IsOrthogonalProjection P) : frobeniusSq (A*P) ≤ frobeniusSq A := by
  calc
    _ = frobeniusSq (P*Aᵀ) := by
      rw [← frobeniusSq_transpose (A*P), Matrix.transpose_mul, hP.1]
    _ ≤ frobeniusSq Aᵀ := frobeniusSq_projection_left_le Aᵀ P hP
    _ = _ := frobeniusSq_transpose A

lemma sum_pinching_le (A R : Matrix ι ι ℝ) (P : κ → Matrix ι ι ℝ)
    (hR : IsOrthogonalProjection R) (hP : ∀ i, IsOrthogonalProjection (P i))
    (hsum : ∑ i, P i = R) :
    ∑ i, frobeniusSq (P i*A*P i) ≤ frobeniusSq A := by
  calc
    _ ≤ ∑ i, frobeniusSq (P i*A) := by
      apply Finset.sum_le_sum
      intro i _
      exact frobeniusSq_projection_right_le (P i*A) (P i) (hP i)
    _ = Matrix.trace (Aᵀ * (∑ i, P i) * A) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact frobeniusSq_projection_left A (P i) (hP i)
    _ = frobeniusSq (R*A) := by
      rw [hsum, frobeniusSq_projection_left A R hR]
    _ ≤ _ := frobeniusSq_projection_left_le A R hR

lemma sum_pinching_support_le (A R : Matrix ι ι ℝ) (P : κ → Matrix ι ι ℝ)
    (hR : IsOrthogonalProjection R) (hP : ∀ i, IsOrthogonalProjection (P i))
    (hsum : ∑ i, P i = R) (hsupport : ∀ i, R*P i = P i) :
    ∑ i, frobeniusSq (P i*A*P i) ≤ frobeniusSq (R*A*R) := by
  have he (i : κ) : P i*(R*A*R)*P i = P i*A*P i := by
    have hr := transpose_support (hP i).1 hR.1 (hsupport i)
    calc
      _ = (P i*R)*A*(R*P i) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hr, hsupport]
  simpa only [he] using sum_pinching_le (R*A*R) R P hR hP hsum

lemma frobeniusSq_sum_psd (A : κ → Matrix ι ι ℝ) (hA : ∀ i, (A i).PosSemidef) :
    ∑ i, frobeniusSq (A i) ≤ frobeniusSq (∑ i, A i) := by
  have haux (s : Finset κ) : ∑ i ∈ s, frobeniusSq (A i) ≤ frobeniusSq (∑ i ∈ s, A i) := by
    induction s using Finset.induction_on with
    | empty => simp [frobeniusSq]
    | @insert i s hi ih =>
      calc
        _ = frobeniusSq (A i) + ∑ j ∈ s, frobeniusSq (A j) := Finset.sum_insert hi
        _ ≤ frobeniusSq (A i) + frobeniusSq (∑ j ∈ s, A j) := add_le_add le_rfl ih
        _ ≤ frobeniusSq (A i + ∑ j ∈ s, A j) :=
          frobeniusSq_add_psd (hA i) (Matrix.posSemidef_sum _ (fun j _ => hA j))
        _ = _ := by rw [Finset.sum_insert hi]
  exact haux Finset.univ

lemma compressed_trace (A B P : Matrix ι ι ℝ) (hP : IsOrthogonalProjection P) :
    Matrix.trace ((P*A*P)*(P*B*P)) = Matrix.trace (A*P*B*P) := by
  have he : (P*A*P)*(P*B*P) = P*(A*P*B)*P := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hP.2]
  rw [he, Matrix.trace_mul_cycle, hP.2, Matrix.trace_mul_comm]

lemma quadratic_trace_nonneg (A B X : Matrix ι ι ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hX : Xᵀ = X) :
    0 ≤ Matrix.trace (A*X*B*X) := by
  have hC : (X*A*X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hX] using
      hA.conjTranspose_mul_mul_same X
  calc
    0 ≤ Matrix.trace ((X*A*X)*B) := trace_mul_nonneg hC hB
    _ = _ := by
      rw [Matrix.mul_assoc X A X, Matrix.mul_assoc X (A*X) B, Matrix.trace_mul_comm X]

lemma quadratic_trace_sub_le (A B R P : Matrix ι ι ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hR : Rᵀ = R) (hP : Pᵀ = P) :
    Matrix.trace (A*(R-P)*B*(R-P)) ≤
      2*Matrix.trace (A*R*B*R) + 2*Matrix.trace (A*P*B*P) := by
  have hn := quadratic_trace_nonneg A B (R+P) hA hB
    (by simp only [Matrix.transpose_add, hR, hP])
  have he : Matrix.trace (A*(R-P)*B*(R-P)) + Matrix.trace (A*(R+P)*B*(R+P)) =
      2*Matrix.trace (A*R*B*R) + 2*Matrix.trace (A*P*B*P) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_sub]
    ring
  linarith

noncomputable def overlap (A : κ → Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else Matrix.trace (A i * A j)

noncomputable def misplaced (A P : κ → Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else frobeniusSq (P j * A i * P j)

lemma overlap_nonneg (A : κ → Matrix ι ι ℝ) (hA : ∀ i, (A i).PosSemidef) :
    0 ≤ overlap A := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact le_rfl
  · exact trace_mul_nonneg (hA i) (hA j)

lemma overlap_le_trace_sum_square (A : κ → Matrix ι ι ℝ)
    (hA : ∀ i, (A i).PosSemidef) :
    overlap A ≤ Matrix.trace ((∑ i, A i)*(∑ i, A i)) := by
  rw [Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact trace_mul_nonneg (hA i) (hA j)
  · exact le_rfl

lemma overlap_compressions_le (A : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ)
    (hA : ∀ i, (A i).PosSemidef) (hP : IsOrthogonalProjection P) :
    overlap (fun i => P*A i*P) ≤ frobeniusSq (P*(∑ i, A i)*P) := by
  have hc (i : κ) : (P*A i*P).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hP.1] using
      (hA i).conjTranspose_mul_mul_same P
  have hs : ∑ i, P*A i*P = P*(∑ i, A i)*P := by
    simp only [Matrix.mul_sum, Matrix.sum_mul]
  have hsym : (P*(∑ i, A i)*P)ᵀ = P*(∑ i, A i)*P := by
    have hh := (Matrix.posSemidef_sum Finset.univ (fun i _ => hc i)).isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hs] using hh
  have h := overlap_le_trace_sum_square (fun i => P*A i*P) hc
  have hf : frobeniusSq (P*(∑ i, A i)*P) =
      Matrix.trace ((P*(∑ i, A i)*P)*(P*(∑ i, A i)*P)) := by
    rw [frobeniusSq_eq_trace, hsym]
  rw [hs, ← hf] at h
  exact h

lemma overlap_supported_compressions (A : κ → Matrix ι ι ℝ)
    (R P Q : Matrix ι ι ℝ) (hA : ∀ i, (A i).PosSemidef)
    (hR : IsOrthogonalProjection R) (hP : IsOrthogonalProjection P)
    (hQ : IsOrthogonalProjection Q) (hsum : P+Q=R)
    (hsupport : ∀ i, R*A i=A i) :
    overlap (fun i => Q*A i*Q) ≤
      2*overlap A + 2*frobeniusSq (P*(∑ i, A i)*P) := by
  have hQR : Q=R-P := eq_sub_of_add_eq' hsum
  have hright (i : κ) : A i*R=A i :=
    transpose_support (by simpa using (hA i).isHermitian.eq) hR.1 (hsupport i)
  have hpoint (i j : κ) :
      Matrix.trace ((Q*A i*Q)*(Q*A j*Q)) ≤
        2*Matrix.trace (A i*A j) + 2*Matrix.trace ((P*A i*P)*(P*A j*P)) := by
    rw [compressed_trace (A i) (A j) Q hQ, compressed_trace (A i) (A j) P hP, hQR]
    have he : Matrix.trace (A i*R*A j*R) = Matrix.trace (A i*A j) := by
      rw [hright, Matrix.mul_assoc, hright]
    simpa only [he] using quadratic_trace_sub_le (A i) (A j) R P
      (hA i) (hA j) hR.1 hP.1
  have hsum_bound : overlap (fun i => Q*A i*Q) ≤
      2*overlap A + 2*overlap (fun i => P*A i*P) := by
    have h : (∑ i, ∑ j, if i=j then 0 else Matrix.trace ((Q*A i*Q)*(Q*A j*Q))) ≤
        ∑ i, ∑ j, (2*(if i=j then 0 else Matrix.trace (A i*A j)) +
          2*(if i=j then 0 else Matrix.trace ((P*A i*P)*(P*A j*P)))) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i=j
      · simp [hij]
      · simpa only [hij, ite_false] using hpoint i j
    simpa only [overlap, Finset.sum_add_distrib, ← Finset.mul_sum] using h
  have hlast := overlap_compressions_le A P hA hP
  linarith

lemma overlap_fin_succ {n : ℕ} (A : Fin (n+1) → Matrix ι ι ℝ) :
    overlap A = 2*Matrix.trace (A 0*(∑ i : Fin n, A i.succ)) +
      overlap (fun i : Fin n => A i.succ) := by
  have he (i : Fin n) : Matrix.trace (A i.succ*A 0) = Matrix.trace (A 0*A i.succ) :=
    Matrix.trace_mul_comm _ _
  have h0 (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp [overlap, Fin.sum_univ_succ, Matrix.mul_sum, Matrix.trace_sum,
    he, h0, Finset.sum_add_distrib]
  ring

lemma misplaced_fin_succ {n : ℕ} (A P : Fin (n+1) → Matrix ι ι ℝ) :
    misplaced A P =
      (∑ j : Fin n, frobeniusSq (P j.succ*A 0*P j.succ)) +
      (∑ i : Fin n, frobeniusSq (P 0*A i.succ*P 0)) +
      misplaced (fun i : Fin n => A i.succ) (fun i : Fin n => P i.succ) := by
  have h0 (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp [misplaced, Fin.sum_univ_succ, h0, Finset.sum_add_distrib]
  ring

/-- Orthogonal splitting inside any given orthogonal support. The number
of labels is n+1; the constant is 2^n and is independent of matrix dimension. -/
theorem exists_supported_splitting (n : ℕ)
    (A : Fin (n+1) → Matrix ι ι ℝ) (R : Matrix ι ι ℝ)
    (hA : ∀ i, (A i).PosSemidef) (hR : IsOrthogonalProjection R)
    (hsupport : ∀ i, R*A i=A i) :
    ∃ P : Fin (n+1) → Matrix ι ι ℝ,
      (∀ i, IsOrthogonalProjection (P i)) ∧
      (∑ i, P i)=R ∧ (∀ i, R*P i=P i) ∧
      (∀ i j, i ≠ j → P i*P j=0) ∧
      misplaced A P ≤ (2 : ℝ)^n * overlap A := by
  induction n generalizing R with
  | zero =>
    refine ⟨fun _ => R, fun _ => hR, ?_, fun _ => hR.2, ?_, ?_⟩
    · simp
    · intro i j hij
      exact (hij (Fin.ext (by omega))).elim
    · simp [misplaced, overlap]
  | succ n ih =>
    let At : Fin (n+1) → Matrix ι ι ℝ := fun i => A i.succ
    let B : Matrix ι ι ℝ := ∑ i, At i
    have hAt (i : Fin (n+1)) : (At i).PosSemidef := hA i.succ
    have hB : B.PosSemidef := Matrix.posSemidef_sum _ (fun i _ => hAt i)
    have hRB : R*B=B := by
      simp only [B, At, Matrix.mul_sum, hsupport]
    obtain ⟨P₀,Q,hP₀,hQ,hP₀Q,hP₀Qzero,hRP₀,hRQ,hbinary⟩ :=
      exists_supported_binary_split (A 0) B R (hA 0) hB hR (hsupport 0) hRB
    let C : Fin (n+1) → Matrix ι ι ℝ := fun i => Q*At i*Q
    have hC (i : Fin (n+1)) : (C i).PosSemidef := by
      simpa only [C, Matrix.conjTranspose_eq_transpose_of_trivial, hQ.1] using
        (hAt i).conjTranspose_mul_mul_same Q
    have hQC (i : Fin (n+1)) : Q*C i=C i := by
      simp only [C, ← Matrix.mul_assoc, hQ.2]
    obtain ⟨T,hT,hTsum,hQT,hTorth,hTail⟩ := ih C Q hC hQ hQC
    let P : Fin (n+1+1) → Matrix ι ι ℝ := Fin.cases P₀ T
    have hRT (i : Fin (n+1)) : R*T i=T i := by
      calc
        _ = R*(Q*T i) := by rw [hQT]
        _ = (R*Q)*T i := (Matrix.mul_assoc _ _ _).symm
        _ = _ := by rw [hRQ,hQT]
    have hP₀T (i : Fin (n+1)) : P₀*T i=0 := by
      calc
        _ = P₀*(Q*T i) := by rw [hQT]
        _ = (P₀*Q)*T i := (Matrix.mul_assoc _ _ _).symm
        _ = _ := by rw [hP₀Qzero,Matrix.zero_mul]
    have hTP₀ (i : Fin (n+1)) : T i*P₀=0 := by
      simpa only [Matrix.transpose_mul, (hT i).1, hP₀.1, Matrix.transpose_zero] using
        congrArg Matrix.transpose (hP₀T i)
    have hTcompress (i j : Fin (n+1)) : T j*C i*T j=T j*At i*T j := by
      have hTQ := transpose_support (hT j).1 hQ.1 (hQT j)
      calc
        _ = (T j*Q)*At i*(Q*T j) := by simp only [C,Matrix.mul_assoc]
        _ = _ := by rw [hTQ,hQT]
    have hTailEq : misplaced C T=misplaced At T := by
      simp only [misplaced,hTcompress]
    have hTail' : misplaced At T ≤ (2 : ℝ)^n * overlap C := by
      rw [← hTailEq]
      exact hTail
    have hFirst := sum_pinching_support_le (A 0) Q T hQ hT hTsum hQT
    have hPC (i : Fin (n+1)) : (P₀*At i*P₀).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hP₀.1] using
        (hAt i).conjTranspose_mul_mul_same P₀
    have hSecond := frobeniusSq_sum_psd (fun i => P₀*At i*P₀) hPC
    have hsumC : (∑ i, P₀*At i*P₀)=P₀*B*P₀ := by
      simp only [B,Matrix.mul_sum,Matrix.sum_mul]
    rw [hsumC] at hSecond
    have hComp := overlap_supported_compressions At R P₀ Q hAt hR hP₀ hQ hP₀Q
      (fun i => hsupport i.succ)
    change overlap C ≤ 2*overlap At + 2*frobeniusSq (P₀*B*P₀) at hComp
    have henergy : frobeniusSq (P₀*B*P₀) ≤ Matrix.trace (A 0*B) := by
      linarith [frobeniusSq_nonneg (Q*A 0*Q)]
    have hX : 0 ≤ Matrix.trace (A 0*B) := trace_mul_nonneg (hA 0) hB
    have hc : (1 : ℝ) ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
    have hc0 : (0 : ℝ) ≤ (2 : ℝ)^n := le_trans (by norm_num) hc
    refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hP₀
      · exact hT j
    · simpa only [P,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,hTsum] using hP₀Q
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hRP₀
      · exact hRT j
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => exact hP₀T j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact hTP₀ i
        | succ j => exact hTorth i j (fun he => hij (congrArg Fin.succ he))
    · have hM : misplaced A P =
          (∑ j, frobeniusSq (T j*A 0*T j)) +
          (∑ i, frobeniusSq (P₀*At i*P₀)) + misplaced At T := by
        simpa only [P,Fin.cases_zero,Fin.cases_succ,At] using misplaced_fin_succ A P
      calc
        misplaced A P ≤ Matrix.trace (A 0*B) + (2 : ℝ)^n*overlap C := by
          rw [hM]
          linarith
        _ ≤ Matrix.trace (A 0*B) +
            (2 : ℝ)^n*(2*overlap At + 2*frobeniusSq (P₀*B*P₀)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hComp hc0)
        _ ≤ Matrix.trace (A 0*B) +
            (2 : ℝ)^n*(2*overlap At + 2*Matrix.trace (A 0*B)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hc0)
        _ ≤ (2*(2 : ℝ)^n)*(2*Matrix.trace (A 0*B)+overlap At) := by
          have hh : 0 ≤ (2*(2 : ℝ)^n-1)*Matrix.trace (A 0*B) :=
            mul_nonneg (by linarith) hX
          nlinarith
        _ = (2 : ℝ)^(n+1)*overlap A := by
          rw [overlap_fin_succ A, pow_succ]
          dsimp [B,At]
          ring

/-- The full orthogonal splitting lemma: L=n+1 PSD matrices admit L
mutually orthogonal projections summing to identity, with C_L=2^(L-1). -/
theorem exists_splitting (n : ℕ) (A : Fin (n+1) → Matrix ι ι ℝ)
    (hA : ∀ i, (A i).PosSemidef) :
    ∃ P : Fin (n+1) → Matrix ι ι ℝ,
      (∀ i, IsOrthogonalProjection (P i)) ∧
      (∑ i, P i)=1 ∧ (∀ i j, i ≠ j → P i*P j=0) ∧
      misplaced A P ≤ (2 : ℝ)^n * overlap A := by
  obtain ⟨P,hP,hsum,_,horth,hbound⟩ := exists_supported_splitting n A 1 hA
    ⟨by simp,by simp⟩ (fun _ => by simp)
  exact ⟨P,hP,hsum,horth,hbound⟩

lemma overlap_reindex {κ₂ : Type*} [Fintype κ₂] [DecidableEq κ₂]
    (A : κ → Matrix ι ι ℝ) (e : κ₂ ≃ κ) :
    overlap (fun i => A (e i)) = overlap A := by
  have he (i j : κ₂) : (e i=e j) ↔ i=j := e.injective.eq_iff
  calc
    _ = ∑ i : κ₂, ∑ j : κ₂, if e i=e j then 0 else Matrix.trace (A (e i)*A (e j)) := by
      simp only [overlap,he]
    _ = ∑ i : κ₂, ∑ j : κ, if e i=j then 0 else Matrix.trace (A (e i)*A j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun j => if e i=j then 0 else Matrix.trace (A (e i)*A j))
    _ = _ := e.sum_comp (fun i => ∑ j : κ, if i=j then 0 else Matrix.trace (A i*A j))

lemma misplaced_reindex {κ₂ : Type*} [Fintype κ₂] [DecidableEq κ₂]
    (A P : κ → Matrix ι ι ℝ) (e : κ₂ ≃ κ) :
    misplaced (fun i => A (e i)) (fun i => P (e i)) = misplaced A P := by
  have he (i j : κ₂) : (e i=e j) ↔ i=j := e.injective.eq_iff
  calc
    _ = ∑ i : κ₂, ∑ j : κ₂, if e i=e j then 0 else frobeniusSq (P (e j)*A (e i)*P (e j)) := by
      simp only [misplaced,he]
    _ = ∑ i : κ₂, ∑ j : κ, if e i=j then 0 else frobeniusSq (P j*A (e i)*P j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun j => if e i=j then 0 else frobeniusSq (P j*A (e i)*P j))
    _ = _ := e.sum_comp (fun i => ∑ j : κ, if i=j then 0 else frobeniusSq (P j*A i*P j))

theorem exists_splitting_fintype [Nonempty κ] (A : κ → Matrix ι ι ℝ)
    (hA : ∀ i, (A i).PosSemidef) :
    ∃ P : κ → Matrix ι ι ℝ,
      (∀ i, IsOrthogonalProjection (P i)) ∧
      (∑ i, P i)=1 ∧ (∀ i j, i ≠ j → P i*P j=0) ∧
      misplaced A P ≤ (2 : ℝ)^(Fintype.card κ-1) * overlap A := by
  let n := Fintype.card κ-1
  have hc : Fintype.card κ=n+1 := by
    have hp : 0 < Fintype.card κ := Fintype.card_pos
    dsimp [n]
    omega
  let e : κ ≃ Fin (n+1) := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hc)
  let B : Fin (n+1) → Matrix ι ι ℝ := fun i => A (e.symm i)
  obtain ⟨P,hP,hsum,horth,hbound⟩ := exists_splitting n B (fun i => hA (e.symm i))
  refine ⟨fun i => P (e i),fun i => hP (e i),?_,?_,?_⟩
  · rw [e.sum_comp P,hsum]
  · intro i j hij
    exact horth (e i) (e j) (fun he => hij (e.injective he))
  · have hm : misplaced A (fun i => P (e i))=misplaced B P := by
      simpa only [B,e.symm_apply_apply] using misplaced_reindex B P e
    have ho : overlap B=overlap A := overlap_reindex A e.symm
    rw [hm]
    simpa only [n,ho] using hbound

end PSDHighGirth.PSDSplitting

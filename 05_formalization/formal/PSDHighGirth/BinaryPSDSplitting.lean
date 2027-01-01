import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The two-matrix orthogonal splitting inequality used in the positive-shift proof.
The projections are constructed from a spectral basis of A - B.
-/

namespace PSDHighGirth.BinaryPSDSplitting

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def frobeniusSq (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

omit [DecidableEq ι] in
lemma frobeniusSq_eq_trace (A : Matrix ι ι ℝ) :
    frobeniusSq A = Matrix.trace (Aᵀ * A) := by
  simp only [frobeniusSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]
  exact Finset.sum_comm

omit [DecidableEq ι] in
lemma frobeniusSq_nonneg (A : Matrix ι ι ℝ) : 0 ≤ frobeniusSq A := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

def orthConj (U A : Matrix ι ι ℝ) : Matrix ι ι ℝ := U * A * Uᵀ

omit [DecidableEq ι] in
lemma orthConj_transpose (U A : Matrix ι ι ℝ) :
    (orthConj U A)ᵀ = orthConj U Aᵀ := by
  simp only [orthConj, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

lemma orthConj_mul (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1)
    (A B : Matrix ι ι ℝ) :
    orthConj U A * orthConj U B = orthConj U (A * B) := by
  dsimp [orthConj]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

lemma trace_orthConj (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1)
    (A : Matrix ι ι ℝ) : Matrix.trace (orthConj U A) = Matrix.trace A := by
  rw [orthConj, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

lemma frobeniusSq_orthConj (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1)
    (A : Matrix ι ι ℝ) : frobeniusSq (orthConj U A) = frobeniusSq A := by
  rw [frobeniusSq_eq_trace, frobeniusSq_eq_trace, orthConj_transpose,
    orthConj_mul U hU, trace_orthConj U hU]

lemma orthConj_recover (U A : Matrix ι ι ℝ) (hU : U * Uᵀ = 1) :
    orthConj U (orthConj Uᵀ A) = A := by
  simp only [orthConj, Matrix.transpose_transpose, ← Matrix.mul_assoc, hU,
    Matrix.one_mul]
  rw [Matrix.mul_assoc, hU, Matrix.mul_one]

omit [DecidableEq ι] in
lemma trace_mul_eq_entry_sum (A B : Matrix ι ι ℝ) (hB : B.IsHermitian) :
    Matrix.trace (A * B) = ∑ i, ∑ j, A i j * B i j := by
  have hs (i j : ι) : B j i = B i j := by
    simpa using congrArg (fun M : Matrix ι ι ℝ => M i j) hB.eq
  change (∑ i, ∑ j, A i j * B j i) = _
  simp only [hs]

noncomputable def positiveMask (d : ι → ℝ) (i : ι) : ℝ :=
  if 0 ≤ d i then 1 else 0

noncomputable def negativeMask (d : ι → ℝ) (i : ι) : ℝ :=
  1 - positiveMask d i

lemma diagonal_split_bound (A B : Matrix ι ι ℝ) (d : ι → ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hd : A - B = diagonal d) :
    frobeniusSq (diagonal (positiveMask d) * B * diagonal (positiveMask d)) +
      frobeniusSq (diagonal (negativeMask d) * A * diagonal (negativeMask d)) ≤
        Matrix.trace (A * B) := by
  rw [trace_mul_eq_entry_sum A B hB.isHermitian]
  unfold frobeniusSq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst j
    have hdiag : A i i - B i i = d i := by
      simpa using congrArg (fun M : Matrix ι ι ℝ => M i i) hd
    have hAi : 0 ≤ A i i := hA.diag_nonneg
    have hBi : 0 ≤ B i i := hB.diag_nonneg
    by_cases hi : 0 ≤ d i
    · simp [positiveMask, negativeMask, hi]
      nlinarith
    · simp [positiveMask, negativeMask, hi]
      have hdi : d i < 0 := lt_of_not_ge hi
      nlinarith
  · have hentry : A i j - B i j = 0 := by
      simpa [Matrix.diagonal, hij] using congrArg (fun M : Matrix ι ι ℝ => M i j) hd
    have hab : A i j = B i j := sub_eq_zero.mp hentry
    by_cases hi : 0 ≤ d i <;> by_cases hj : 0 ≤ d j <;>
      simp [positiveMask, negativeMask, hi, hj, hab, pow_two] <;>
      nlinarith [sq_nonneg (B i j)]

def IsOrthogonalProjection (P : Matrix ι ι ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P

lemma mask_projection_identities (d : ι → ℝ) :
    let D := diagonal (positiveMask d)
    let E := diagonal (negativeMask d)
    D * D = D ∧ E * E = E ∧ D + E = 1 ∧ D * E = 0 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : 0 ≤ d i <;> simp [positiveMask, h]
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : 0 ≤ d i <;> simp [negativeMask, positiveMask, h]
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1
    funext i
    simp [negativeMask]
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1
    funext i
    by_cases h : 0 ≤ d i <;> simp [negativeMask, positiveMask, h]

/-- Binary splitting with the sharp ordered-pair half constant.
The matrices P,Q are actual complementary orthogonal projections. -/
theorem exists_binary_split_spectral (A B : Matrix ι ι ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ P Q : Matrix ι ι ℝ,
      IsOrthogonalProjection P ∧ IsOrthogonalProjection Q ∧
      P + Q = 1 ∧ P * Q = 0 ∧
      (frobeniusSq (P * B * P) + frobeniusSq (Q * A * Q) ≤
        Matrix.trace (A * B)) ∧
      ((A-B)*P).PosSemidef ∧ ((-(A-B))*Q).PosSemidef := by
  let hH : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  let d : ι → ℝ := hH.eigenvalues
  have hU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eigenvectorUnitary.property.1
  have hU' : U * Uᵀ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eigenvectorUnitary.property.2
  have hspec : A - B = U * diagonal d * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, U, d] using hH.spectral_theorem
  let A' : Matrix ι ι ℝ := orthConj Uᵀ A
  let B' : Matrix ι ι ℝ := orthConj Uᵀ B
  have hA' : A'.PosSemidef := by
    simpa [A', orthConj] using hA.conjTranspose_mul_mul_same U
  have hB' : B'.PosSemidef := by
    simpa [B', orthConj] using hB.conjTranspose_mul_mul_same U
  have hdiff : A' - B' = diagonal d := by
    change Uᵀ * A * U - Uᵀ * B * U = diagonal d
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hspec]
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  have hArecover : orthConj U A' = A := orthConj_recover U A hU'
  have hBrecover : orthConj U B' = B := orthConj_recover U B hU'
  let D : Matrix ι ι ℝ := diagonal (positiveMask d)
  let E : Matrix ι ι ℝ := diagonal (negativeMask d)
  obtain ⟨hDD, hEE, hDE, hDEzero⟩ := mask_projection_identities d
  have hDs : Dᵀ = D := Matrix.diagonal_transpose _
  have hEs : Eᵀ = E := Matrix.diagonal_transpose _
  let P : Matrix ι ι ℝ := orthConj U D
  let Q : Matrix ι ι ℝ := orthConj U E
  refine ⟨P, Q, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change (orthConj U D)ᵀ = orthConj U D
    rw [orthConj_transpose, hDs]
  · change orthConj U D * orthConj U D = orthConj U D
    rw [orthConj_mul U hU, hDD]
  · change (orthConj U E)ᵀ = orthConj U E
    rw [orthConj_transpose, hEs]
  · change orthConj U E * orthConj U E = orthConj U E
    rw [orthConj_mul U hU, hEE]
  · change U * D * Uᵀ + U * E * Uᵀ = 1
    rw [← Matrix.add_mul, ← Matrix.mul_add, hDE, Matrix.mul_one, hU']
  · change orthConj U D * orthConj U E = 0
    rw [orthConj_mul U hU, hDEzero]
    simp [orthConj]
  · have hPB : P * B * P = orthConj U (D * B' * D) := by
      rw [← hBrecover]
      change orthConj U D * orthConj U B' * orthConj U D = _
      rw [orthConj_mul U hU, orthConj_mul U hU]
    have hQA : Q * A * Q = orthConj U (E * A' * E) := by
      rw [← hArecover]
      change orthConj U E * orthConj U A' * orthConj U E = _
      rw [orthConj_mul U hU, orthConj_mul U hU]
    have htrace : Matrix.trace (A * B) = Matrix.trace (A' * B') := by
      rw [← hArecover, ← hBrecover, orthConj_mul U hU, trace_orthConj U hU]
    rw [hPB, hQA, frobeniusSq_orthConj U hU, frobeniusSq_orthConj U hU, htrace]
    exact diagonal_split_bound A' B' d hA' hB' hdiff
  · have he : (A-B)*P = orthConj U (diagonal (fun i => d i * positiveMask d i)) := by
      rw [hspec]
      change orthConj U (diagonal d) * orthConj U D = _
      rw [orthConj_mul U hU]
      congr 1
      exact Matrix.diagonal_mul_diagonal _ _
    rw [he]
    have hp : (diagonal (fun i => d i * positiveMask d i)).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      by_cases hi : 0 ≤ d i <;> simp [positiveMask, hi]
    simpa [orthConj] using hp.mul_mul_conjTranspose_same U
  · have hn : -(A-B) = orthConj U (diagonal (fun i => -d i)) := by
      rw [hspec]
      dsimp [orthConj]
      rw [← Matrix.diagonal_neg]
      simp only [Matrix.mul_neg, Matrix.neg_mul]
    have he : (-(A-B))*Q =
        orthConj U (diagonal (fun i => (-d i) * negativeMask d i)) := by
      rw [hn]
      change orthConj U (diagonal (fun i => -d i)) * orthConj U E = _
      rw [orthConj_mul U hU]
      congr 1
      exact Matrix.diagonal_mul_diagonal _ _
    rw [he]
    have hp : (diagonal (fun i => (-d i) * negativeMask d i)).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      by_cases hi : 0 ≤ d i
      · simp [positiveMask, negativeMask, hi]
      · simp [positiveMask, negativeMask, hi]
        exact le_of_lt (lt_of_not_ge hi)
    simpa [orthConj] using hp.mul_mul_conjTranspose_same U

theorem exists_binary_split (A B : Matrix ι ι ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ P Q : Matrix ι ι ℝ,
      IsOrthogonalProjection P ∧ IsOrthogonalProjection Q ∧
      P + Q = 1 ∧ P * Q = 0 ∧
      frobeniusSq (P * B * P) + frobeniusSq (Q * A * Q) ≤
        Matrix.trace (A * B) := by
  obtain ⟨P,Q,hP,hQ,hsum,hzero,hbound,_,_⟩ := exists_binary_split_spectral A B hA hB
  exact ⟨P,Q,hP,hQ,hsum,hzero,hbound⟩

lemma trace_mul_nonneg {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ Matrix.trace (A * B) := by
  obtain ⟨P, Q, _, _, _, _, h⟩ := exists_binary_split A B hA hB
  exact (add_nonneg (frobeniusSq_nonneg _) (frobeniusSq_nonneg _)).trans h

lemma complement_projection {P : Matrix ι ι ℝ} (hP : IsOrthogonalProjection P) :
    IsOrthogonalProjection (1 - P) := by
  refine ⟨?_, ?_⟩
  · simp [Matrix.transpose_sub, hP.1]
  · simp [Matrix.sub_mul, Matrix.mul_sub, hP.2]

lemma frobeniusSq_compression_trace (A P Q : Matrix ι ι ℝ)
    (hP : IsOrthogonalProjection P) (hQ : IsOrthogonalProjection Q) :
    frobeniusSq (P * A * Q) = Matrix.trace (Aᵀ * P * A * Q) := by
  rw [frobeniusSq_eq_trace]
  have hprod : (P * A * Q)ᵀ * (P * A * Q) = Q * (Aᵀ * P * A) * Q := by
    simp only [Matrix.transpose_mul, hP.1, hQ.1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hP.2]
  rw [hprod, Matrix.trace_mul_cycle, hQ.2, Matrix.trace_mul_comm]

lemma frobeniusSq_projection_split (A P Q : Matrix ι ι ℝ)
    (hP : IsOrthogonalProjection P) (hQ : IsOrthogonalProjection Q)
    (hsum : P + Q = 1) :
    frobeniusSq A =
      frobeniusSq (P * A * P) + frobeniusSq (P * A * Q) +
        frobeniusSq (Q * A * P) + frobeniusSq (Q * A * Q) := by
  rw [frobeniusSq_compression_trace A P P hP hP,
    frobeniusSq_compression_trace A P Q hP hQ,
    frobeniusSq_compression_trace A Q P hQ hP,
    frobeniusSq_compression_trace A Q Q hQ hQ]
  calc
    frobeniusSq A = Matrix.trace (Aᵀ * (P + Q) * A * (P + Q)) := by
      rw [hsum, Matrix.mul_one, Matrix.mul_one, frobeniusSq_eq_trace]
    _ = _ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      ring

lemma frobeniusSq_compression_le (A P : Matrix ι ι ℝ)
    (hP : IsOrthogonalProjection P) :
    frobeniusSq (P * A * P) ≤ frobeniusSq A := by
  have hQ := complement_projection hP
  have hsum : P + (1 - P) = 1 := by abel
  have he := frobeniusSq_projection_split A P (1-P) hP hQ hsum
  linarith [frobeniusSq_nonneg (P*A*(1-P)), frobeniusSq_nonneg ((1-P)*A*P),
    frobeniusSq_nonneg ((1-P)*A*(1-P))]

lemma frobeniusSq_add_psd {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    frobeniusSq A + frobeniusSq B ≤ frobeniusSq (A+B) := by
  have hsA : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hsB : Bᵀ = B := by simpa using hB.isHermitian.eq
  have hn := trace_mul_nonneg hA hB
  simp only [frobeniusSq_eq_trace, Matrix.transpose_add, hsA, hsB,
    Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  rw [Matrix.trace_mul_comm B A]
  linarith

lemma frobeniusSq_sub_le (A B : Matrix ι ι ℝ) :
    frobeniusSq (A-B) ≤ 2*frobeniusSq A + 2*frobeniusSq B := by
  calc
    _ ≤ ∑ i, ∑ j, (2*(A i j)^2 + 2*(B i j)^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      change (A i j - B i j)^2 ≤ _
      nlinarith [sq_nonneg (A i j + B i j)]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, frobeniusSq]

lemma projection_posSemidef {P : Matrix ι ι ℝ} (hP : IsOrthogonalProjection P) :
    P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hP.1, hP.2] using h

lemma frobeniusSq_eq_zero_iff (A : Matrix ι ι ℝ) : frobeniusSq A = 0 ↔ A = 0 := by
  rw [frobeniusSq_eq_trace]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := A))

lemma frobeniusSq_projection_mul (P Q : Matrix ι ι ℝ)
    (hP : IsOrthogonalProjection P) (hQ : IsOrthogonalProjection Q) :
    frobeniusSq (P*Q) = Matrix.trace (P*Q) := by
  rw [frobeniusSq_eq_trace]
  have he : (P*Q)ᵀ*(P*Q) = Q*P*Q := by
    simp only [Matrix.transpose_mul, hP.1, hQ.1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hP.2]
  rw [he, Matrix.trace_mul_cycle, hQ.2, Matrix.trace_mul_comm]

lemma transpose_support {A R : Matrix ι ι ℝ}
    (hA : Aᵀ = A) (hR : Rᵀ = R) (h : R*A = A) : A*R = A := by
  simpa only [Matrix.transpose_mul, hA, hR] using congrArg Matrix.transpose h

/-- A binary split inside a prescribed orthogonal support, with no change
of ambient matrix type and with the same overlap constant. -/
theorem exists_supported_binary_split (A B R : Matrix ι ι ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hR : IsOrthogonalProjection R)
    (hRA : R*A = A) (hRB : R*B = B) :
    ∃ P Q : Matrix ι ι ℝ,
      IsOrthogonalProjection P ∧ IsOrthogonalProjection Q ∧
      P + Q = R ∧ P*Q = 0 ∧ R*P = P ∧ R*Q = Q ∧
      frobeniusSq (P*B*P) + frobeniusSq (Q*A*Q) ≤ Matrix.trace (A*B) := by
  let T : Matrix ι ι ℝ := 1-R
  have hT : IsOrthogonalProjection T := complement_projection hR
  have hTA : T*A = 0 := by simp [T, Matrix.sub_mul, hRA]
  have hTB : T*B = 0 := by simp [T, Matrix.sub_mul, hRB]
  have hAT : A*T = 0 := by
    have hs : Aᵀ = A := by simpa using hA.isHermitian.eq
    simpa only [Matrix.transpose_mul, hs, hT.1, Matrix.transpose_zero] using
      congrArg Matrix.transpose hTA
  have hBT : B*T = 0 := by
    have hs : Bᵀ = B := by simpa using hB.isHermitian.eq
    simpa only [Matrix.transpose_mul, hs, hT.1, Matrix.transpose_zero] using
      congrArg Matrix.transpose hTB
  have hATpos : (A+T).PosSemidef := hA.add (projection_posSemidef hT)
  obtain ⟨P₀,Q,hP₀,hQ,hsum,hzero,hbound,_,hneg⟩ :=
    exists_binary_split_spectral (A+T) B hATpos hB
  have hTH : T*((A+T)-B) = T := by
    simp [Matrix.mul_sub, Matrix.mul_add, hTA, hTB, hT.2]
  have hnegtrace : 0 ≤ -Matrix.trace (T*Q) := by
    have h := trace_mul_nonneg (projection_posSemidef hT) hneg
    simpa only [Matrix.mul_neg, ← Matrix.mul_assoc, hTH, Matrix.neg_mul,
      Matrix.trace_neg] using h
  have hpostrace : 0 ≤ Matrix.trace (T*Q) :=
    trace_mul_nonneg (projection_posSemidef hT) (projection_posSemidef hQ)
  have htrzero : Matrix.trace (T*Q) = 0 := by linarith
  have hTQ : T*Q = 0 := by
    apply (frobeniusSq_eq_zero_iff _).mp
    rw [frobeniusSq_projection_mul T Q hT hQ, htrzero]
  have hQT : Q*T = 0 := by
    simpa only [Matrix.transpose_mul, hT.1, hQ.1, Matrix.transpose_zero] using
      congrArg Matrix.transpose hTQ
  have hRQ : R*Q = Q := by
    have h : Q-R*Q = 0 := by simpa [T, Matrix.sub_mul] using hTQ
    exact (sub_eq_zero.mp h).symm
  have hQR : Q*R = Q := transpose_support hQ.1 hR.1 hRQ
  let P : Matrix ι ι ℝ := R-Q
  have hP : IsOrthogonalProjection P := by
    refine ⟨?_, ?_⟩
    · simp [P, Matrix.transpose_sub, hR.1, hQ.1]
    · simp [P, Matrix.sub_mul, Matrix.mul_sub, hR.2, hQ.2, hRQ, hQR]
  have hPQ : P*Q = 0 := by simp [P, Matrix.sub_mul, hRQ, hQ.2]
  have hRP : R*P = P := by simp [P, Matrix.mul_sub, hR.2, hRQ]
  have hPsum : P+Q = R := by simp [P]
  have hP₀ : P₀ = 1-Q := eq_sub_of_add_eq hsum
  have hPcompare : P₀ = P+T := by
    rw [hP₀]
    dsimp [P,T]
    abel
  have hPB : P₀*B*P₀ = P*B*P := by
    rw [hPcompare]
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hTB, hBT]
  have hQA : Q*(A+T)*Q = Q*A*Q := by
    simp [Matrix.mul_add, Matrix.add_mul, hQT]
  have htr : Matrix.trace ((A+T)*B) = Matrix.trace (A*B) := by
    simp [Matrix.add_mul, hTB]
  refine ⟨P,Q,hP,hQ,hPsum,hPQ,hRP,hRQ,?_⟩
  simpa only [hPB,hQA,htr] using hbound

end PSDHighGirth.BinaryPSDSplitting

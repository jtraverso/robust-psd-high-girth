import PSDHighGirth.ProductPSDSmoothing

namespace PSDHighGirth.ProductCubeSmoothing

open Matrix FiniteMatrixAverages MatrixFourierSquares ProductSquareSmoothing BlockFourier
open scoped BigOperators

abbrev Bits (a : ℕ) := Fin a → Bool

def singleEquiv (a : ℕ) : Bits a ≃ Cube 1 a where
  toFun y := fun _ => y
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by funext i; exact congrArg y (Subsingleton.elim _ _)

noncomputable def bitCharacter {a : ℕ} (z y : Bits a) : ℝ :=
  ∏ j, if z j then OAI.SquareRootDegree.sign (y j) else 1

lemma bitCharacter_eq {a : ℕ} (z y : Bits a) :
    bitCharacter z y=character (singleEquiv a z) (singleEquiv a y) := by
  simp [bitCharacter,character,singleEquiv]
  rfl

lemma bitCharacter_sq {a : ℕ} (z y : Bits a) : (bitCharacter z y)^2=1 := by
  rw [bitCharacter_eq]
  exact character_sq _ _

lemma bitCharacter_orth {a : ℕ} (z z' : Bits a) (hne : z≠z') :
    mean (fun y => bitCharacter z y*bitCharacter z' y)=0 := by
  have he := OAI.SquareRootDegree.average_equiv (singleEquiv a)
    (fun y => character (singleEquiv a z) y*character (singleEquiv a z') y)
  have hn : singleEquiv a z≠singleEquiv a z' := (singleEquiv a).injective.ne hne
  simpa only [← bitCharacter_eq,average_character_mul,if_neg hn] using he

variable {Y : Type} [Fintype Y] {θ : ℝ}

def pointEquiv : (Cs : List (Channel Y θ)) → Points Cs ≃ (Fin Cs.length → Y)
  | [] => {
      toFun := fun _ => Fin.elim0
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun y => funext fun i => Fin.elim0 i }
  | _::Cs => ((Equiv.prodComm (Points Cs) Y).trans
      (Equiv.prodCongr (Equiv.refl Y) (pointEquiv Cs))).trans
      (Fin.consEquiv (fun _ : Fin (Cs.length+1) => Y))

lemma pointEquiv_cons (C : Channel Y θ) (Cs : List (Channel Y θ))
    (y : Points Cs × Y) :
    pointEquiv (C::Cs) y=Fin.cons y.2 (pointEquiv Cs y.1) := rfl

lemma chars_eq_character {a : ℕ} (Cs : List (Channel (Bits a) θ))
    (p y : Points Cs) :
    chars bitCharacter Cs p y=character (pointEquiv Cs p) (pointEquiv Cs y) := by
  induction Cs with
  | nil => simp [chars,character,pointEquiv]
  | cons C Cs ih =>
    rw [pointEquiv_cons,pointEquiv_cons]
    change chars bitCharacter Cs p.1 y.1*bitCharacter p.2 y.2 = _
    rw [ih]
    unfold character
    dsimp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,bitCharacter]
    ring

lemma distance_eq_card_ne {t a : ℕ} (q p : Cube t a) :
    distance q p=(Finset.univ.filter (fun i => q i≠p i)).card := by
  classical
  unfold distance blockDegree
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩ he
    simp [BlockFourier.xor,he] at hj
  · intro he
    have hj : ∃ j, q i j≠p i j := by
      by_contra! h
      exact he (funext h)
    obtain ⟨j,hj⟩ := hj
    refine ⟨j,?_⟩
    cases hq : q i j <;> cases hp : p i j <;> simp_all [BlockFourier.xor]

lemma distance_cons {t a : ℕ} (q p : Cube t a) (q0 p0 : Bits a) :
    distance (Fin.cons q0 q) (Fin.cons p0 p)=distance q p+(if p0=q0 then 0 else 1) := by
  classical
  simp only [distance_eq_card_ne,Finset.card_filter,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ]
  by_cases h : p0=q0
  · simp [h]
  · simp [h,Ne.symm h,Nat.add_comm]

lemma weights_eq_distance {a : ℕ} (w : ℝ) (Cs : List (Channel (Bits a) θ))
    (q p : Points Cs) :
    weights w Cs q p=w^(distance (pointEquiv Cs q) (pointEquiv Cs p)) := by
  classical
  induction Cs with
  | nil => simp [weights,pointEquiv,distance,blockDegree]
  | cons C Cs ih =>
    rw [pointEquiv_cons,pointEquiv_cons,distance_cons,pow_add]
    change weights w Cs q.1 p.1*(if p.2=q.2 then 1 else w)=_
    rw [ih]
    by_cases h : p.2=q.2 <;> simp [h]

variable {R K : Type} [Fintype R] [Fintype K]

noncomputable def cubeCoefficient {t a : ℕ} (H : Cube t a → Matrix R K ℝ)
    (p : Cube t a) : Matrix R K ℝ := fun i j => fourierCoeff (fun y => H y i j) p

lemma coefficient_transport {a : ℕ} (Cs : List (Channel (Bits a) θ))
    (H : Points Cs → Matrix R K ℝ) (p : Points Cs) :
    coefficient (chars bitCharacter Cs) H p =
      cubeCoefficient (fun y => H ((pointEquiv Cs).symm y)) (pointEquiv Cs p) := by
  ext i j
  have he := OAI.SquareRootDegree.average_equiv (pointEquiv Cs)
    (fun y => H ((pointEquiv Cs).symm y) i j*character (pointEquiv Cs p) y)
  change mean (fun y => chars bitCharacter Cs p y*H y i j) =
    mean (fun y => H ((pointEquiv Cs).symm y) i j*character (pointEquiv Cs p) y)
  calc
    _ = mean (fun y => H ((pointEquiv Cs).symm (pointEquiv Cs y)) i j*
        character (pointEquiv Cs p) (pointEquiv Cs y)) := by
      congr 1
      funext y
      rw [(pointEquiv Cs).symm_apply_apply,← chars_eq_character]
      ring
    _ = _ := he

lemma card_bits (a : ℕ) : Fintype.card (Bits a)=2^a := by
  simp [Bits,Fintype.card_fun]

/-- Product smoothing in the Boolean cube interface used by the parity
functional. Frequencies are actual block characters and the weights are
exactly powers of block distance. -/
theorem exists_cube_fourier_mass {a : ℕ} [DecidableEq K]
    (w : ℝ) (hw : 0 ≤ w) (hθ : 0 ≤ θ)
    (hparameter : (Fintype.card (Bits a) : ℝ)*w^2*
      (2 : ℝ)^(Fintype.card (Bits a)-1)*θ ≤ 1)
    (Cs : List (Channel (Bits a) θ)) (F : Inputs Cs → Matrix K K ℝ)
    (hF : ∀ x, (F x).PosSemidef) (B : ℝ) (hB : 0 ≤ B)
    (htrace : ∀ x, Matrix.trace (F x) ≤ B) :
    ∃ m : Parameters Cs,
    ∃ H : Cube Cs.length a → Cube Cs.length a → Matrix (Rows Cs K) K ℝ,
      (∀ y, (∑ q, (H q y)ᵀ*H q y)=
        productAverage Cs F m ((pointEquiv Cs).symm y)) ∧
      (∑ q, ∑ p, w^(distance q p)*energy (cubeCoefficient (H q) p)) ≤
        ((2 : ℝ)^a)^Cs.length*Real.sqrt (Fintype.card K)*B*
          Real.sqrt ((2 : ℝ)^Cs.length) := by
  classical
  obtain ⟨m,H,hsq,hbound⟩ := exists_product_fourier_mass bitCharacter
    bitCharacter_sq bitCharacter_orth w hw hθ hparameter Cs F hF B hB htrace
  let e := pointEquiv Cs
  let J : Cube Cs.length a → Cube Cs.length a → Matrix (Rows Cs K) K ℝ :=
    fun q y => H (e.symm q) (e.symm y)
  refine ⟨m,J,?_,?_⟩
  · intro y
    calc
      _ = ∑ q : Points Cs, (H q (e.symm y))ᵀ*H q (e.symm y) :=
        e.symm.sum_comp (fun q => (H q (e.symm y))ᵀ*H q (e.symm y))
      _ = _ := hsq (e.symm y)
  · have hc (q p : Points Cs) :
        cubeCoefficient (J (e q)) (e p)=coefficient (chars bitCharacter Cs) (H q) p := by
      simpa only [J,e,(pointEquiv Cs).symm_apply_apply] using
        (coefficient_transport Cs (H q) p).symm
    have he : (∑ q, ∑ p, w^(distance q p)*energy (cubeCoefficient (J q) p)) =
        ∑ q : Points Cs, ∑ p : Points Cs,
          weights w Cs q p*energy (coefficient (chars bitCharacter Cs) (H q) p) := by
      calc
        _ = ∑ q : Points Cs, ∑ p : Cube Cs.length a,
            w^(distance (e q) p)*energy (cubeCoefficient (J (e q)) p) :=
          (e.sum_comp (fun q => ∑ p : Cube Cs.length a,
            w^(distance q p)*energy (cubeCoefficient (J q) p))).symm
        _ = ∑ q : Points Cs, ∑ p : Points Cs,
            w^(distance (e q) (e p))*energy (cubeCoefficient (J (e q)) (e p)) := by
          apply Finset.sum_congr rfl
          intro q _
          exact (e.sum_comp (fun p =>
            w^(distance (e q) p)*energy (cubeCoefficient (J (e q)) p))).symm
        _ = _ := by simp only [hc,e,← weights_eq_distance]
    rw [he]
    have hcard : (Fintype.card (Bits a) : ℝ)=(2 : ℝ)^a := by
      rw [card_bits,Nat.cast_pow,Nat.cast_ofNat]
    simpa only [hcard] using hbound

end PSDHighGirth.ProductCubeSmoothing

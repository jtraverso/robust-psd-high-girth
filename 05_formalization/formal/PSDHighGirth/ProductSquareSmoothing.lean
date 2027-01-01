import PSDHighGirth.MatrixFourierSquares

namespace PSDHighGirth.ProductSquareSmoothing

open Matrix BinaryPSDSplitting FiniteMatrixAverages GramPotential
  TaggedFourierGram MatrixFourierSquares
open scoped BigOperators

/-- A finite local averaging channel with its actual scalar properties. -/
structure Channel (Y : Type) [Fintype Y] (θ : ℝ) where
  X : Type
  M : Type
  [finiteX : Fintype X]
  [finiteM : Fintype M]
  [inhabitedX : Nonempty X]
  [inhabitedM : Nonempty M]
  π : M → Y → X → ℝ
  positive : ∀ m y x, 0 ≤ π m y x
  mass : ∀ m y, ∑ x, π m y x=1
  marginal : ∀ y x, mean (fun m => π m y x)=(Fintype.card X : ℝ)⁻¹
  variance : ∀ y, ∀ f : X → ℝ,
    mean (fun m => ((∑ x, π m y x*f x)-mean f)^2) ≤
      θ*mean (fun x => (f x)^2)

attribute [instance] Channel.finiteX Channel.finiteM Channel.inhabitedX Channel.inhabitedM

variable {Y R K : Type} [Fintype Y] [Fintype R] [Fintype K] {θ : ℝ}

def Inputs : List (Channel Y θ) → Type
  | [] => PUnit
  | C::Cs => C.X × Inputs Cs

def Parameters : List (Channel Y θ) → Type
  | [] => PUnit
  | C::Cs => C.M × Parameters Cs

def Points : List (Channel Y θ) → Type
  | [] => PUnit
  | _::Cs => Points Cs × Y

def Rows : List (Channel Y θ) → Type → Type
  | [], R => R
  | C::Cs, R => Y × (C.X × Rows Cs R)

attribute [reducible] Inputs Parameters Points Rows

noncomputable instance inputsFintype : (Cs : List (Channel Y θ)) → Fintype (Inputs Cs)
  | [] => inferInstanceAs (Fintype PUnit)
  | C::Cs => by
    letI := inputsFintype Cs
    exact inferInstanceAs (Fintype (C.X × Inputs Cs))

noncomputable instance parametersFintype : (Cs : List (Channel Y θ)) → Fintype (Parameters Cs)
  | [] => inferInstanceAs (Fintype PUnit)
  | C::Cs => by
    letI := parametersFintype Cs
    exact inferInstanceAs (Fintype (C.M × Parameters Cs))

noncomputable instance pointsFintype : (Cs : List (Channel Y θ)) → Fintype (Points Cs)
  | [] => inferInstanceAs (Fintype PUnit)
  | _::Cs => by
    letI := pointsFintype Cs
    exact inferInstanceAs (Fintype (Points Cs × Y))

noncomputable instance rowsFintype : (Cs : List (Channel Y θ)) → Fintype (Rows Cs R)
  | [] => inferInstanceAs (Fintype R)
  | C::Cs => by
    letI := rowsFintype Cs
    exact inferInstanceAs (Fintype (Y × (C.X × Rows Cs R)))

instance inputsNonempty : (Cs : List (Channel Y θ)) → Nonempty (Inputs Cs)
  | [] => inferInstanceAs (Nonempty PUnit)
  | C::Cs => by
    letI := inputsNonempty Cs
    exact inferInstanceAs (Nonempty (C.X × Inputs Cs))

instance parametersNonempty : (Cs : List (Channel Y θ)) → Nonempty (Parameters Cs)
  | [] => inferInstanceAs (Nonempty PUnit)
  | C::Cs => by
    letI := parametersNonempty Cs
    exact inferInstanceAs (Nonempty (C.M × Parameters Cs))

instance pointsNonempty [Nonempty Y] : (Cs : List (Channel Y θ)) → Nonempty (Points Cs)
  | [] => inferInstanceAs (Nonempty PUnit)
  | _::Cs => by
    letI := pointsNonempty Cs
    exact inferInstanceAs (Nonempty (Points Cs × Y))

noncomputable def chars (ψ : Y → Y → ℝ) :
    (Cs : List (Channel Y θ)) → Points Cs → Points Cs → ℝ
  | [], _, _ => 1
  | _::Cs, p, y => chars ψ Cs p.1 y.1 * ψ p.2 y.2

noncomputable def weights [DecidableEq Y] (w : ℝ) :
    (Cs : List (Channel Y θ)) → Points Cs → Points Cs → ℝ
  | [], _, _ => 1
  | _::Cs, q, p => weights w Cs q.1 p.1 * (if p.2=q.2 then 1 else w)

lemma weights_nonneg [DecidableEq Y] (w : ℝ) (hw : 0 ≤ w)
    (Cs : List (Channel Y θ)) (q p : Points Cs) : 0 ≤ weights w Cs q p := by
  induction Cs with
  | nil => exact zero_le_one
  | cons C Cs ih =>
    exact mul_nonneg (ih q.1 p.1) (by split_ifs <;> positivity)

noncomputable def productAverage : (Cs : List (Channel Y θ)) →
    (Inputs Cs → Matrix K K ℝ) → Parameters Cs → Points Cs → Matrix K K ℝ
  | [], F, _, _ => F PUnit.unit
  | C::Cs, F, m, y => weightedMatrix (C.π m.1 y.2)
      (fun x => productAverage Cs (fun xs => F (x,xs)) m.2 y.1)

lemma mean_sum_swap {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q]
    (f : A → B → Q → ℝ) :
    mean (fun a => ∑ q, mean (fun b => f a b q)) =
      mean (fun b => mean (fun a => ∑ q, f a b q)) := by
  calc
    _ = ∑ q, mean (fun a => mean (fun b => f a b q)) := mean_sum _
    _ = ∑ q, mean (fun b => mean (fun a => f a b q)) := by
      apply Finset.sum_congr rfl
      intro q _
      exact mean_swap _
    _ = mean (fun b => ∑ q, mean (fun a => f a b q)) := (mean_sum _).symm
    _ = _ := by simp_rw [← mean_sum]

/-- Full product construction. The row type is fixed by the channels and the
initial matrix shape; it does not depend on any spectral rank or future column.
The input is an arbitrary matrix square, so no square-root hypothesis is needed. -/
theorem exists_product_squares [DecidableEq Y] [Nonempty Y]
    (ψ : Y → Y → ℝ) (hunit : ∀ z y, (ψ z y)^2=1)
    (horth : ∀ z z', z≠z' → mean (fun y => ψ z y*ψ z' y)=0)
    (w : ℝ) (hw : 0 ≤ w) (hθ : 0 ≤ θ)
    (hparameter : (Fintype.card Y : ℝ)*w^2*(2 : ℝ)^(Fintype.card Y-1)*θ ≤ 1)
    (Cs : List (Channel Y θ)) (G : Inputs Cs → Matrix R K ℝ) :
    ∃ H : Parameters Cs → Points Cs → Points Cs → Matrix (Rows Cs R) K ℝ,
      (∀ m y, (∑ q, (H m q y)ᵀ*H m q y)=
        productAverage Cs (fun x => (G x)ᵀ*G x) m y) ∧
      mean (fun m => ∑ q, energy
        (weightedGram (weights w Cs q) (chars ψ Cs) (H m q))) ≤
        (2 : ℝ)^Cs.length * mean (fun x => energy (G x*(G x)ᵀ)) := by
  classical
  induction Cs with
  | nil =>
    refine ⟨fun _ _ _ => G PUnit.unit,?_,?_⟩
    · intro m y
      change (∑ _ : PUnit, (G PUnit.unit)ᵀ*G PUnit.unit)=_
      simp [productAverage]
    · have hm : matrixMean (fun _ : Points ([] : List (Channel Y θ)) => G PUnit.unit)=G PUnit.unit := by
        ext i j
        exact OAI.SquareRootDegree.average_const (G PUnit.unit i j)
      simp [weightedGram,weights,coefficient,chars,hm,mean,
        OAI.SquareRootDegree.average,Points,Parameters,Inputs,Rows]
  | cons C Cs ih =>
    choose H hsq hbound using fun x : C.X => ih (fun xs => G (x,xs))
    let U (m : Parameters Cs) (q : Points Cs) (x : C.X) :=
      weightedConcat (weights w Cs q) (chars ψ Cs) (H x m q)
    have hex (m : Parameters Cs) (q : Points Cs) :=
      exists_tagged_gram_split C.π ψ (U m q) w θ hθ C.positive C.mass C.marginal
        hunit horth C.variance hparameter
    choose P hP hsum horthP hstep using hex
    let Hnew : Parameters (C::Cs) → Points (C::Cs) → Points (C::Cs) →
        Matrix (Rows (C::Cs) R) K ℝ :=
      fun m q y => P m.2 q.1 m.1 q.2*
        taggedStack C.π (fun x => H x m.2 q.1) m.1 y
    refine ⟨Hnew,?_,?_⟩
    · intro m y
      change (∑ q : Points Cs × Y, (Hnew m q y)ᵀ*Hnew m q y)=_
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ q : Points Cs, weightedMatrix (C.π m.1 y.2)
            (fun x => (H x m.2 q y.1)ᵀ*H x m.2 q y.1) := by
          apply Finset.sum_congr rfl
          intro q _
          change (∑ s : Y,
            (P m.2 q m.1 s*taggedStack C.π (fun x => H x m.2 q) m.1 y)ᵀ*
              (P m.2 q m.1 s*taggedStack C.π (fun x => H x m.2 q) m.1 y))=_
          rw [projection_partition_square (P m.2 q m.1) (hP m.2 q m.1) (hsum m.2 q m.1)]
          exact taggedStack_square C.π (fun x => H x m.2 q) C.positive m.1 y
        _ = weightedMatrix (C.π m.1 y.2)
            (fun x => ∑ q : Points Cs, (H x m.2 q y.1)ᵀ*H x m.2 q y.1) := by
          ext i j
          simp only [weightedMatrix,Matrix.sum_apply,Finset.mul_sum]
          exact Finset.sum_comm
        _ = _ := by simp_rw [hsq]; rfl
    · have hnext (m : Parameters Cs) (q : Points Cs) :
          mean (fun m0 : C.M => ∑ s : Y, energy
            (weightedGram (weights w (C::Cs) (q,s)) (chars ψ (C::Cs))
              (Hnew (m0,m) (q,s)))) ≤
            2*mean (fun x : C.X => energy
              (weightedGram (weights w Cs q) (chars ψ Cs) (H x m q))) := by
        have he (m0 : C.M) (s : Y) :
            weightedGram (weights w (C::Cs) (q,s)) (chars ψ (C::Cs))
              (Hnew (m0,m) (q,s)) =
              newGram (taggedGram C.π ψ (U m q) m0) (P m q m0) w s := by
          exact projected_weightedGram C.π (chars ψ Cs) ψ (fun x => H x m q)
            (weights w Cs q) (weights_nonneg w hw Cs q) (P m q m0)
            (fun s => (hP m q m0 s).1) m0 s w
        simp_rw [he]
        calc
          _ ≤ 2*mean (fun x : C.X => energy (U m q x*(U m q x)ᵀ)) := hstep m q
          _ = _ := by
            congr 1
            congr 1
            funext x
            rw [weightedGram_eq_concat _ _ _ (weights_nonneg w hw Cs q)]
      change mean (fun m : C.M × Parameters Cs => ∑ q : Points Cs × Y,
        energy (weightedGram (weights w (C::Cs) q) (chars ψ (C::Cs)) (Hnew m q))) ≤ _
      rw [mean_prod,mean_swap]
      simp only [Fintype.sum_prod_type]
      calc
        _ = mean (fun m : Parameters Cs => ∑ q : Points Cs,
            mean (fun m0 : C.M => ∑ s : Y, energy
              (weightedGram (weights w (C::Cs) (q,s)) (chars ψ (C::Cs))
                (Hnew (m0,m) (q,s))))) := by simp_rw [mean_sum]
        _ ≤ mean (fun m : Parameters Cs => ∑ q : Points Cs,
            2*mean (fun x : C.X => energy
              (weightedGram (weights w Cs q) (chars ψ Cs) (H x m q)))) :=
          OAI.SquareRootDegree.average_mono fun m => Finset.sum_le_sum fun q _ => hnext m q
        _ = 2*mean (fun x : C.X => mean (fun m : Parameters Cs => ∑ q : Points Cs,
            energy (weightedGram (weights w Cs q) (chars ψ Cs) (H x m q)))) := by
          simp only [← Finset.mul_sum]
          rw [mean_const_mul,mean_sum_swap]
        _ ≤ 2*mean (fun x : C.X => (2 : ℝ)^Cs.length *
            mean (fun xs : Inputs Cs => energy (G (x,xs)*(G (x,xs))ᵀ))) :=
          mul_le_mul_of_nonneg_left (OAI.SquareRootDegree.average_mono hbound) (by norm_num)
        _ = _ := by
          rw [mean_const_mul,← mean_prod (fun x : C.X × Inputs Cs => energy (G x*(G x)ᵀ))]
          change 2*((2 : ℝ)^Cs.length*mean (fun x : C.X × Inputs Cs =>
            energy (G x*(G x)ᵀ))) = (2 : ℝ)^(Cs.length+1)*_
          rw [pow_succ]
          ring

end PSDHighGirth.ProductSquareSmoothing

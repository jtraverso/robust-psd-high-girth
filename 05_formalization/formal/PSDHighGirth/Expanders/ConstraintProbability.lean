import PSDHighGirth.Expanders.PermutationCount
import PSDHighGirth.Expanders.Estimates

namespace PSDHighGirth.Expanders
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem permMaps_fraction_le (A B : Finset α) :
    (Fintype.card (PermMaps A B) : ℝ) / Fintype.card (Equiv.Perm α) ≤
      ((B.card:ℝ) / Fintype.card α)^A.card := by
  classical
  have hA := Finset.card_le_univ A
  have hB := Finset.card_le_univ B
  have hf := Nat.factorial_mul_descFactorial hA
  have hz : (((Fintype.card α - A.card).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [permMaps_card, Fintype.card_perm]
  calc
    ((B.card.descFactorial A.card * (Fintype.card α-A.card).factorial : ℕ):ℝ) /
        ((Fintype.card α).factorial : ℕ) =
        (B.card.descFactorial A.card : ℝ) / (Fintype.card α).descFactorial A.card := by
      rw [← hf]
      push_cast
      field_simp
    _ ≤ ((B.card:ℝ) / Fintype.card α)^A.card := descFactorial_ratio_bound _ _ _ hB hA

theorem allPermMaps_fraction_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset α) (B : Finset α) :
    (Fintype.card {π : ι → Equiv.Perm α // ∀ j, ∀ x ∈ A j, π j x ∈ B} : ℝ) /
        Fintype.card (ι → Equiv.Perm α) ≤
      ((B.card:ℝ) / Fintype.card α)^(∑ j, (A j).card) := by
  classical
  have hc : Fintype.card {π : ι → Equiv.Perm α // ∀ j, ∀ x ∈ A j, π j x ∈ B} =
      ∏ j, Fintype.card (PermMaps (A j) B) := by
    rw [Fintype.card_congr (allPermMapsEquiv A B), Fintype.card_pi]
  rw [hc, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  calc
    (∏ j, (Fintype.card (PermMaps (A j) B):ℝ) / Fintype.card (Equiv.Perm α)) ≤
        ∏ j, ((B.card:ℝ)/Fintype.card α)^(A j).card := by
      apply Finset.prod_le_prod₀
      · intro j _; positivity
      · intro j _; exact permMaps_fraction_le (A j) B
    _ = ((B.card:ℝ)/Fintype.card α)^(∑ j, (A j).card) := by rw [Finset.prod_pow_eq_pow_sum]

/-- Rows of a finite set of independently labelled image constraints. -/
def constraintRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset (ι × α)) (j : ι) : Finset α := Finset.univ.filter (fun x => (j,x) ∈ T)

@[simp] theorem mem_constraintRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset (ι × α)) (j : ι) (x : α) : x ∈ constraintRow T j ↔ (j,x) ∈ T := by
  simp [constraintRow]

 theorem constraintRow_card_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset (ι × α)) :
    (∑ j, (constraintRow T j).card) = T.card := by
  let e : (Σ j : ι, {x : α // (j,x) ∈ T}) ≃ {z : ι × α // z ∈ T} := {
    toFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
    invFun := fun z => ⟨z.val.1,⟨z.val.2,z.property⟩⟩
    left_inv := fun p => by cases p; rfl
    right_inv := fun z => by cases z; rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_sigma, Fintype.card_coe] at hc
  convert hc using 1
  apply Finset.sum_congr rfl
  intro j _
  simp [constraintRow, Fintype.card_subtype]

 theorem constraints_fraction_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset (ι × α)) (B : Finset α) :
    (Fintype.card {π : ι → Equiv.Perm α // ∀ e ∈ T, π e.1 e.2 ∈ B} : ℝ) /
        Fintype.card (ι → Equiv.Perm α) ≤
      ((B.card:ℝ)/Fintype.card α)^T.card := by
  classical
  have he : (fun π : ι → Equiv.Perm α => ∀ e ∈ T, π e.1 e.2 ∈ B) =
      (fun π => ∀ j, ∀ x ∈ constraintRow T j, π j x ∈ B) := by
    funext π
    apply propext
    constructor
    · intro h j x hx
      exact h (j,x) ((mem_constraintRow T j x).mp hx)
    · intro h e he
      exact h e.1 e.2 ((mem_constraintRow T e.1 e.2).mpr he)
  have hc : Fintype.card {π : ι → Equiv.Perm α // ∀ e ∈ T, π e.1 e.2 ∈ B} =
      Fintype.card {π : ι → Equiv.Perm α // ∀ j, ∀ x ∈ constraintRow T j, π j x ∈ B} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun π => congrFun he π ▸ Iff.rfl)
  rw [hc, ← constraintRow_card_sum T]
  exact allPermMaps_fraction_le (constraintRow T) B

#print axioms permMaps_fraction_le
#print axioms constraints_fraction_le

end PSDHighGirth.Expanders

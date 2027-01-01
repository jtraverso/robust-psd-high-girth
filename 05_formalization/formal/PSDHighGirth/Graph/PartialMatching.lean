import Std

/-!
Concrete partial matchings and the two augmentation operations used in R04.
No graph-existence or rank lower-bound assertion is assumed in this module.
-/

namespace PSDHighGirth.Graph

universe u

/-- A partial fixed-point-free involution: an actual matching on a vertex type. -/
structure PartialMatching (V : Type u) where
  mate : V → Option V
  no_fixed : ∀ v, mate v ≠ some v
  reverse : ∀ {v w}, mate v = some w → mate w = some v

namespace PartialMatching

variable {V : Type u}

def Covered (M : PartialMatching V) (v : V) : Prop := ∃ w, M.mate v = some w

theorem mate_injective (M : PartialMatching V) {v w z : V}
    (hv : M.mate v = some z) (hw : M.mate w = some z) : v = w := by
  have h₁ := M.reverse hv
  have h₂ := M.reverse hw
  exact Option.some.inj (h₁.symm.trans h₂)

theorem uncovered_iff (M : PartialMatching V) (v : V) :
    ¬ M.Covered v ↔ M.mate v = none := by
  cases h : M.mate v <;> simp [Covered, h]

theorem adjacent_ne (M : PartialMatching V) {v w : V}
    (h : M.mate v = some w) : v ≠ w := by
  intro heq
  subst w
  exact M.no_fixed v h

/-- Add an edge between two distinct uncovered vertices. -/
noncomputable def insert (M : PartialMatching V) (a b : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none) :
    PartialMatching V := by
  classical
  refine {
    mate := fun x => if x = a then some b else if x = b then some a else M.mate x
    no_fixed := ?_
    reverse := ?_
  }
  · intro x
    by_cases hxa : x = a
    · subst x
      simp [hab.symm]
    · by_cases hxb : x = b
      · subst x
        simp [hab, hab.symm]
      · simpa [hxa, hxb] using M.no_fixed x
  · intro x z hx
    by_cases hxa : x = a
    · subst x
      have hz : b = z := Option.some.inj (by simpa using hx)
      subst z
      simp [hab.symm]
    · by_cases hxb : x = b
      · subst x
        have hz : a = z := Option.some.inj (by simpa [hab, hab.symm] using hx)
        subst z
        simp
      · have hx' : M.mate x = some z := by simpa [hxa, hxb] using hx
        have hrev := M.reverse hx'
        have hza : z ≠ a := by
          intro hz
          subst z
          simp [ha] at hrev
        have hzb : z ≠ b := by
          intro hz
          subst z
          simp [hb] at hrev
        simpa [hza, hzb] using hrev

@[simp] theorem insert_mate_left (M : PartialMatching V) (a b : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none) :
    (M.insert a b hab ha hb).mate a = some b := by
  classical
  simp [insert]

@[simp] theorem insert_mate_right (M : PartialMatching V) (a b : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none) :
    (M.insert a b hab ha hb).mate b = some a := by
  classical
  simp [insert, hab.symm]

theorem insert_mate_other (M : PartialMatching V) (a b : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    {x : V} (hxa : x ≠ a) (hxb : x ≠ b) :
    (M.insert a b hab ha hb).mate x = M.mate x := by
  classical
  simp [insert, hxa, hxb]

theorem covered_insert (M : PartialMatching V) (a b : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none) (x : V) :
    (M.insert a b hab ha hb).Covered x ↔ x = a ∨ x = b ∨ M.Covered x := by
  classical
  by_cases hxa : x = a
  · subst x
    simp [Covered, insert]
  · by_cases hxb : x = b
    · subst x
      simp [Covered, insert, hab.symm]
    · simp [Covered, insert, hxa, hxb]

/-- Delete an existing matching edge; both its endpoints become uncovered. -/
noncomputable def erase (M : PartialMatching V) (w y : V)
    (hwy : M.mate w = some y) : PartialMatching V := by
  classical
  refine {
    mate := fun x => if x = w ∨ x = y then none else M.mate x
    no_fixed := ?_
    reverse := ?_
  }
  · intro x
    by_cases hx : x = w ∨ x = y
    · simp [hx]
    · simpa [hx] using M.no_fixed x
  · intro x z hx
    by_cases hxw : x = w
    · subst x
      simp at hx
    · by_cases hxy : x = y
      · subst x
        simp at hx
      · have hx' : M.mate x = some z := by simpa [hxw, hxy] using hx
        have hrev := M.reverse hx'
        have hzw : z ≠ w := by
          intro hz
          subst z
          have hyx : y = x := Option.some.inj (hwy.symm.trans hrev)
          exact hxy hyx.symm
        have hzy : z ≠ y := by
          intro hz
          subst z
          have hyw := M.reverse hwy
          have hwx : w = x := Option.some.inj (hyw.symm.trans hrev)
          exact hxw hwx.symm
        simpa [hzw, hzy] using hrev

@[simp] theorem erase_mate_left (M : PartialMatching V) (w y : V)
    (hwy : M.mate w = some y) : (M.erase w y hwy).mate w = none := by
  classical
  simp [erase]

@[simp] theorem erase_mate_right (M : PartialMatching V) (w y : V)
    (hwy : M.mate w = some y) : (M.erase w y hwy).mate y = none := by
  classical
  simp [erase]

theorem erase_mate_other (M : PartialMatching V) (w y : V)
    (hwy : M.mate w = some y) {x : V} (hxw : x ≠ w) (hxy : x ≠ y) :
    (M.erase w y hwy).mate x = M.mate x := by
  classical
  simp [erase, hxw, hxy]

theorem covered_erase (M : PartialMatching V) (w y : V)
    (hwy : M.mate w = some y) (x : V) :
    (M.erase w y hwy).Covered x ↔ M.Covered x ∧ x ≠ w ∧ x ≠ y := by
  classical
  by_cases hxw : x = w
  · subst x
    simp [Covered, erase]
  · by_cases hxy : x = y
    · subst x
      simp [Covered, erase]
    · simp [Covered, erase, hxw, hxy]

theorem uncovered_ne_endpoint (M : PartialMatching V) {a w y : V}
    (ha : M.mate a = none) (hwy : M.mate w = some y) :
    a ≠ w ∧ a ≠ y := by
  constructor
  · intro h
    subst a
    simp [ha] at hwy
  · intro h
    subst a
    have hyw := M.reverse hwy
    simp [ha] at hyw

/-- Replace a covered edge w-y by a-w and b-y, with a,b uncovered. -/
noncomputable def switch (M : PartialMatching V) (a b w y : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) : PartialMatching V := by
  classical
  have haw := (M.uncovered_ne_endpoint ha hwy).1
  have hay := (M.uncovered_ne_endpoint ha hwy).2
  have hbw := (M.uncovered_ne_endpoint hb hwy).1
  have hby := (M.uncovered_ne_endpoint hb hwy).2
  have hwyne := M.adjacent_ne hwy
  let M₀ := M.erase w y hwy
  have ha₀ : M₀.mate a = none := by simp [M₀, erase, haw, hay, ha]
  have hw₀ : M₀.mate w = none := M.erase_mate_left w y hwy
  let M₁ := M₀.insert a w haw ha₀ hw₀
  have hb₁ : M₁.mate b = none := by
    simp [M₁, M₀, insert, erase, hab.symm, hbw, hby, hb]
  have hy₁ : M₁.mate y = none := by
    simp [M₁, M₀, insert, erase, hay.symm, hwyne.symm]
  exact M₁.insert b y hby hb₁ hy₁

theorem switch_mate_left (M : PartialMatching V) (a b w y : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) :
    (M.switch a b w y hab ha hb hwy).mate a = some w := by
  classical
  have hay := (M.uncovered_ne_endpoint ha hwy).2
  simp [switch, insert, hab, hay]

theorem switch_mate_second (M : PartialMatching V) (a b w y : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) :
    (M.switch a b w y hab ha hb hwy).mate b = some y := by
  classical
  simp [switch, insert]

theorem switch_mate_old_left (M : PartialMatching V) (a b w y : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) :
    (M.switch a b w y hab ha hb hwy).mate w = some a := by
  exact (M.switch a b w y hab ha hb hwy).reverse
    (M.switch_mate_left a b w y hab ha hb hwy)

theorem switch_mate_old_right (M : PartialMatching V) (a b w y : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) :
    (M.switch a b w y hab ha hb hwy).mate y = some b := by
  exact (M.switch a b w y hab ha hb hwy).reverse
    (M.switch_mate_second a b w y hab ha hb hwy)

theorem switch_mate_other (M : PartialMatching V) (a b w y : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) {x : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxw : x ≠ w) (hxy : x ≠ y) :
    (M.switch a b w y hab ha hb hwy).mate x = M.mate x := by
  classical
  simp [switch, insert, erase, hxa, hxb, hxw, hxy]

theorem covered_switch (M : PartialMatching V) (a b w y : V)
    (hab : a ≠ b) (ha : M.mate a = none) (hb : M.mate b = none)
    (hwy : M.mate w = some y) (x : V) :
    (M.switch a b w y hab ha hb hwy).Covered x ↔
      M.Covered x ∨ x = a ∨ x = b := by
  classical
  have hwc : M.Covered w := ⟨y, hwy⟩
  have hyc : M.Covered y := ⟨w, M.reverse hwy⟩
  simp only [switch, covered_insert, covered_erase]
  constructor
  · intro hx
    rcases hx with hxb | hxy | hxa | hxw | ⟨hxc, _, _⟩
    · exact Or.inr (Or.inr hxb)
    · subst x
      exact Or.inl hyc
    · exact Or.inr (Or.inl hxa)
    · subst x
      exact Or.inl hwc
    · exact Or.inl hxc
  · intro hx
    rcases hx with hxc | hxa | hxb
    · by_cases hxw : x = w
      · exact Or.inr (Or.inr (Or.inr (Or.inl hxw)))
      · by_cases hxy : x = y
        · exact Or.inr (Or.inl hxy)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxc, hxw, hxy⟩)))
    · exact Or.inr (Or.inr (Or.inl hxa))
    · exact Or.inl hxb

/-- The image under the actual matching of the covered vertices of a set. -/
def image (M : PartialMatching V) (T : V → Prop) (y : V) : Prop :=
  ∃ x, T x ∧ M.mate x = some y

theorem image_erase_uncovered_center (M : PartialMatching V) (T : V → Prop)
    (b : V) (hb : M.mate b = none) (y : V) :
    M.image T y ↔ M.image (fun x => T x ∧ x ≠ b) y := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    intro hxb
    subst x
    simp [hb] at hxy
  · rintro ⟨x, ⟨hx, _⟩, hxy⟩
    exact ⟨x, hx, hxy⟩

theorem partner_outside_of_not_image (M : PartialMatching V) (T : V → Prop)
    {w y : V} (hwy : M.mate w = some y) (hw : ¬ M.image T w) : ¬ T y := by
  intro hy
  exact hw ⟨y, hy, M.reverse hwy⟩

end PartialMatching
end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.PartialMatching.insert
#print axioms PSDHighGirth.Graph.PartialMatching.erase
#print axioms PSDHighGirth.Graph.PartialMatching.switch
#print axioms PSDHighGirth.Graph.PartialMatching.covered_switch
#print axioms PSDHighGirth.Graph.PartialMatching.image_erase_uncovered_center
#print axioms PSDHighGirth.Graph.PartialMatching.partner_outside_of_not_image

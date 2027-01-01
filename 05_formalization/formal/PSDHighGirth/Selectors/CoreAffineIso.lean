import PSDHighGirth.Selectors.CoreProjection
import Mathlib.Analysis.Convex.Hull

/-! Explicit linear coordinate maps for the selector construction. We use the
redundant, symmetric ordered-pair incidence coordinates; diagonal coordinates are
zero. No choice of a matching or inverse of a vertex map enters these maps. -/
noncomputable section
namespace PSDHighGirth.Selectors.CoreAffineIso
open OddPathMatching InvolutionMatching
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def pairingMatrix {V : Type*} (P : Pairing V) : V → V → ℝ :=
  fun u v => if P.partner u=v then 1 else 0

def pairingPolytope (V : Type*) : Set (V → V → ℝ) :=
  convexHull ℝ {x | ∃ P : Pairing V, pairingMatrix P=x}

def graphPairingPolytope {V : Type*} (G : SimpleGraph V) : Set (V → V → ℝ) :=
  convexHull ℝ {x | ∃ P : Pairing V, (∀ u, G.Adj u (P.partner u)) ∧ pairingMatrix P=x}

def portVertex {n t : ℕ} (hn : 2≤n) (u v : Fin n) (huv : u≠v) : CoreVertex n t :=
  (u,⟨2*(t*otherRank u v),Nat.lt_succ_of_le
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t (otherRank_bound hn u v huv)))⟩)

/-- The mate of x when the edge from its selector to v is the selected base edge. -/
def candidatePartner {n t : ℕ} (hn : 2≤n) (x : CoreVertex n t)
    (v : {v : Fin n // v≠x.1}) : CoreVertex n t :=
  if x.2.val=2*(t*otherRank x.1 v.1) then portVertex hn v.1 x.1 v.2
  else (x.1,⟨localMate (t*otherRank x.1 v.1) x.2.val,Nat.lt_succ_of_le
    (localMate_bound (Nat.mul_le_mul_left t (otherRank_bound hn x.1 v.1 (Ne.symm v.2)))
      (by
        have h : x.2.val<2*(t*(n-2))+1 := x.2.isLt
        omega))⟩)

lemma candidatePartner_pairing {n t : ℕ} (hn : 2≤n) (P : Pairing (Fin n))
    (x : CoreVertex n t) :
    candidatePartner hn x ⟨P.partner x.1,P.no_fixed x.1⟩=corePartner hn P x := by
  unfold candidatePartner corePartner selectedPort selectedVertex portVertex
  simp only [selectedPort,P.partner_partner]

lemma candidatePartner_ports {n t : ℕ} (hn : 2≤n) (u v : Fin n) (huv : u≠v)
    (w : {w : Fin n // w≠u}) :
    candidatePartner hn (portVertex (t:=t) hn u v huv) w=
      portVertex hn v u (Ne.symm huv) ↔ w.1=v := by
  constructor
  · intro he
    have hf := congrArg Prod.fst he
    unfold candidatePartner at hf
    split_ifs at hf with h
    · exact hf
    · exact False.elim (huv hf)
  · intro hw
    have he : w=⟨v,Ne.symm huv⟩ := Subtype.ext hw
    subst w
    simp [candidatePartner,portVertex]

def embedding {n t : ℕ} (hn : 2≤n) :
    (Fin n → Fin n → ℝ) →ₗ[ℝ] (CoreVertex n t → CoreVertex n t → ℝ) where
  toFun a x y := ∑ v : {v : Fin n // v≠x.1},
    if candidatePartner hn x v=y then a x.1 v.1 else 0
  map_add' a b := by
    funext x y
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  map_smul' c a := by
    funext x y
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp

def projection {n t : ℕ} (hn : 2≤n) :
    (CoreVertex n t → CoreVertex n t → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun b u v := if h : u≠v then b (portVertex hn u v h) (portVertex hn v u (Ne.symm h)) else 0
  map_add' a b := by
    funext u v
    by_cases h : u=v
    · subst v; simp
    · simp [h]
  map_smul' c b := by
    funext u v
    by_cases h : u=v
    · subst v; simp
    · simp [h]

theorem embedding_pairing {n t : ℕ} (hn : 2≤n) (P : Pairing (Fin n)) :
    embedding (t:=t) hn (pairingMatrix P)=pairingMatrix (corePairing hn P) := by
  funext x y
  change (∑ v : {v : Fin n // v≠x.1},
    if candidatePartner hn x v=y then pairingMatrix P x.1 v.1 else 0)=_
  rw [Fintype.sum_eq_single ⟨P.partner x.1,P.no_fixed x.1⟩]
  · rw [candidatePartner_pairing]
    simp [pairingMatrix,corePairing]
  · intro v hv
    have hne : P.partner x.1≠v.1 := by
      intro he
      exact hv (Subtype.ext he.symm)
    simp [pairingMatrix,hne]

theorem projection_embedding_apply {n t : ℕ} (hn : 2≤n)
    (a : Fin n → Fin n → ℝ) (u v : Fin n) :
    projection hn (embedding (t:=t) hn a) u v=if u=v then 0 else a u v := by
  by_cases huv : u=v
  · subst v
    simp [projection]
  · dsimp only [projection,LinearMap.coe_mk,AddHom.coe_mk]
    rw [dif_pos huv,if_neg huv]
    change (∑ w : {w : Fin n // w≠u},
      if candidatePartner hn (portVertex hn u v huv) w=portVertex hn v u (Ne.symm huv)
      then a u w.1 else 0)=a u v
    simp_rw [candidatePartner_ports]
    rw [Fintype.sum_eq_single ⟨v,Ne.symm huv⟩]
    · simp
    · intro w hw
      have hne : w.1≠v := fun he => hw (Subtype.ext he)
      simp [hne]

theorem pairingPolytope_diagonal {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : a∈pairingPolytope (Fin n)) : ∀ u, a u u=0 := by
  apply convexHull_min (t:={a : Fin n → Fin n → ℝ | ∀ u,a u u=0}) ?_ ?_ ha
  · rintro a ⟨P,rfl⟩ u
    simp [pairingMatrix,P.no_fixed u]
  · intro x hx y hy a b _ _ _ u
    simp only [Pi.add_apply,Pi.smul_apply,hx u,hy u,smul_zero,add_zero]

theorem left_inverse {n t : ℕ} (hn : 2≤n) {a : Fin n → Fin n → ℝ}
    (ha : a∈pairingPolytope (Fin n)) : projection hn (embedding (t:=t) hn a)=a := by
  funext u v
  rw [projection_embedding_apply]
  by_cases huv : u=v
  · subst v
    simp [pairingPolytope_diagonal ha u]
  · simp [huv]

theorem image_base_eq_core {n t : ℕ} (hn : 2≤n) (ht : 0<t) :
    embedding (t:=t) hn '' pairingPolytope (Fin n)=graphPairingPolytope (coreGraph n t) := by
  unfold pairingPolytope graphPairingPolytope
  rw [LinearMap.image_convexHull]
  congr 1
  ext a
  constructor
  · rintro ⟨b,⟨P,rfl⟩,rfl⟩
    exact ⟨corePairing hn P,corePairing_adjacent hn P,(embedding_pairing hn P).symm⟩
  · rintro ⟨P,hP,rfl⟩
    obtain ⟨Q,rfl⟩ := exists_basePairing_of_core hn ht P hP
    exact ⟨pairingMatrix Q,⟨Q,rfl⟩,embedding_pairing hn Q⟩

/-- The perfect matching polytopes of K_n and its selector core are affinely
isomorphic through the explicit linear maps embedding and projection. -/
theorem core_affine_isomorphism {n t : ℕ} (hn : 2≤n) (ht : 0<t) :
    embedding (t:=t) hn '' pairingPolytope (Fin n)=graphPairingPolytope (coreGraph n t) ∧
    (∀ a∈pairingPolytope (Fin n),projection hn (embedding (t:=t) hn a)=a) ∧
    (∀ b∈graphPairingPolytope (coreGraph n t),embedding hn (projection hn b)=b) := by
  refine ⟨image_base_eq_core hn ht,fun a ha => left_inverse hn ha,?_⟩
  intro b hb
  rw [← image_base_eq_core hn ht] at hb
  obtain ⟨a,ha,rfl⟩ := hb
  rw [left_inverse hn ha]

#print axioms embedding_pairing
#print axioms left_inverse
#print axioms core_affine_isomorphism

end PSDHighGirth.Selectors.CoreAffineIso

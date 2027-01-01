import Std

/-!
# Odd-path matching gadget

The path has vertices `0, ..., 2*q`. The value `edge i` is the indicator
of the edge from `i-1` to `i`; the two virtual boundary edges have value zero.
`external i` is the indicator of an external matching edge at vertex `i`.
External edges may occur only at even vertices. Local coverage is exactly one.
No graph-theoretic conclusion is assumed by this interface.
-/

namespace OddPathMatching

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => prefixSum f k + f k

structure Cover (q : Nat) where
  edge : Nat → Nat
  external : Nat → Nat
  left_boundary : edge 0 = 0
  right_boundary : edge (2*q+1) = 0
  cover_vertex : ∀ i, i ≤ 2*q → edge i + edge (i+1) + external i = 1
  no_odd_external : ∀ j, j < q → external (2*j+1) = 0

theorem pair_step {q : Nat} (C : Cover q) (j : Nat) (hj : j < q) :
    C.edge (2*(j+1)) = C.edge (2*j) + C.external (2*j) := by
  have h₀ := C.cover_vertex (2*j) (by omega)
  have h₁ := C.cover_vertex (2*j+1) (by omega)
  have h₂ := C.no_odd_external j hj
  have hidx : 2*j+1+1 = 2*(j+1) := by omega
  rw [hidx, h₂] at h₁
  omega

theorem prefix_identity {q : Nat} (C : Cover q) (j : Nat) (hj : j ≤ q) :
    C.edge (2*j) = prefixSum (fun k => C.external (2*k)) j := by
  induction j with
  | zero => simpa [prefixSum] using C.left_boundary
  | succ j ih =>
    rw [pair_step C j (by omega), ih (by omega)]
    rfl

/-- Every perfect matching of this odd path gadget uses exactly one external edge. -/
theorem external_count_one {q : Nat} (C : Cover q) :
    prefixSum (fun k => C.external (2*k)) (q+1) = 1 := by
  have h := C.cover_vertex (2*q) (by omega)
  rw [C.right_boundary, prefix_identity C q (by omega)] at h
  simpa [prefixSum] using h

theorem prefixSum_zero {f : Nat → Nat} {n : Nat}
    (h : prefixSum f n = 0) : ∀ j, j < n → f j = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [prefixSum] at h
    intro j hj
    by_cases hjn : j = n
    · subst j; omega
    · exact ih (by omega) j (by omega)

theorem prefixSum_one_unique {f : Nat → Nat} {n : Nat}
    (h : prefixSum f n = 1) :
    ∃ k, k < n ∧ f k = 1 ∧ ∀ j, j < n → j ≠ k → f j = 0 := by
  induction n with
  | zero => simp [prefixSum] at h
  | succ n ih =>
    simp only [prefixSum] at h
    by_cases hf : f n = 1
    · refine ⟨n, by omega, hf, ?_⟩
      intro j hj hjn
      exact prefixSum_zero (by omega : prefixSum f n = 0) j (by omega)
    · have hz : f n = 0 := by omega
      obtain ⟨k, hk, hfk, hrest⟩ := ih (by omega)
      refine ⟨k, by omega, hfk, ?_⟩
      intro j hj hjk
      by_cases hjn : j = n
      · simpa [hjn] using hz
      · exact hrest j (by omega) hjk

/-- The uniquely selected external port is an even vertex. -/
theorem unique_external_port {q : Nat} (C : Cover q) :
    ∃ k, k ≤ q ∧ C.external (2*k) = 1 ∧
      ∀ j, j ≤ q → j ≠ k → C.external (2*j) = 0 := by
  obtain ⟨k, hk, he, hr⟩ := prefixSum_one_unique (external_count_one C)
  exact ⟨k, by omega, he, fun j hj hjk => hr j (by omega) hjk⟩

/-- The external coordinates determine all internal coordinates uniquely. -/
theorem internal_unique {q : Nat} (C D : Cover q)
    (h : ∀ i, i ≤ 2*q → C.external i = D.external i) :
    ∀ i, i ≤ 2*q+1 → C.edge i = D.edge i := by
  intro i
  induction i with
  | zero => intro hi; rw [C.left_boundary, D.left_boundary]
  | succ i ih =>
    intro hi
    have hiq : i ≤ 2*q := by omega
    have hc := C.cover_vertex i hiq
    have hd := D.cover_vertex i hiq
    have he := h i hiq
    have hp := ih (by omega)
    omega

def completionEdge (k i : Nat) : Nat :=
  if i ≤ 2*k then i % 2 else 1 - i % 2

def completionExternal (k i : Nat) : Nat := if i = 2*k then 1 else 0

theorem completion_cover (k i : Nat) :
    completionEdge k i + completionEdge k (i+1) + completionExternal k i = 1 := by
  simp only [completionEdge, completionExternal]
  split <;> split <;> split <;> omega

/-- Explicit perfect matching completion after selecting any even port. -/
def completion (q k : Nat) (hk : k ≤ q) : Cover q where
  edge := completionEdge k
  external := completionExternal k
  left_boundary := by simp [completionEdge]
  right_boundary := by simp [completionEdge]; omega
  cover_vertex := by intro i _; exact completion_cover k i
  no_odd_external := by intro j _; simp [completionExternal]; omega

theorem completion_selects (q k : Nat) (hk : k ≤ q) :
    (completion q k hk).external (2*k) = 1 := by
  simp [completion, completionExternal]

theorem completion_others (q k j : Nat) (hk : k ≤ q) (hjk : j ≠ k) :
    (completion q k hk).external (2*j) = 0 := by
  simp [completion, completionExternal]
  omega

/-- Explicit inverse formula at every odd boundary edge. -/
theorem odd_edge_formula {q : Nat} (C : Cover q) (j : Nat) (hj : j ≤ q) :
    C.edge (2*j+1) = 1 - prefixSum (fun k => C.external (2*k)) (j+1) := by
  have h := C.cover_vertex (2*j) (by omega)
  rw [prefix_identity C j hj] at h
  simp only [prefixSum]
  omega

/-- Every valid indicator configuration is the explicit completion of its unique port.
The bounds deliberately exclude arbitrary values outside the physical path. -/
theorem classification {q : Nat} (C : Cover q) :
    ∃ k, ∃ hk : k ≤ q,
      (∀ i, i ≤ 2*q → C.external i = (completion q k hk).external i) ∧
      (∀ i, i ≤ 2*q+1 → C.edge i = (completion q k hk).edge i) := by
  obtain ⟨k, hk, hchosen, hother⟩ := unique_external_port C
  have hext : ∀ i, i ≤ 2*q → C.external i = (completion q k hk).external i := by
    intro i hi
    change C.external i = completionExternal k i
    by_cases hik : i = 2*k
    · subst i; simpa [completionExternal] using hchosen
    · have hz : C.external i = 0 := by
        by_cases he : i % 2 = 0
        · have hid : i = 2*(i/2) := by omega
          rw [hid]
          exact hother (i/2) (by omega) (by omega)
        · have hid : i = 2*(i/2)+1 := by omega
          rw [hid]
          exact C.no_odd_external (i/2) (by omega)
      simp [completionExternal, hik, hz]
  exact ⟨k, hk, hext, internal_unique C (completion q k hk) hext⟩

theorem selected_port_unique {q : Nat} (C : Cover q) (k j : Nat)
    (hk : k ≤ q) (hj : j ≤ q)
    (hek : C.external (2*k) = 1) (hej : C.external (2*j) = 1) : k = j := by
  obtain ⟨p, hp, hep, hrest⟩ := unique_external_port C
  have hkp : k = p := by
    by_cases heq : k = p
    · exact heq
    · have hzero := hrest k hk heq
      omega
  have hjp : j = p := by
    by_cases heq : j = p
    · exact heq
    · have hzero := hrest j hj heq
      omega
  omega

end OddPathMatching

#print axioms OddPathMatching.pair_step
#print axioms OddPathMatching.prefix_identity
#print axioms OddPathMatching.external_count_one
#print axioms OddPathMatching.prefixSum_one_unique
#print axioms OddPathMatching.unique_external_port
#print axioms OddPathMatching.internal_unique
#print axioms OddPathMatching.completion_cover
#print axioms OddPathMatching.completion
#print axioms OddPathMatching.odd_edge_formula
#print axioms OddPathMatching.classification
#print axioms OddPathMatching.selected_port_unique


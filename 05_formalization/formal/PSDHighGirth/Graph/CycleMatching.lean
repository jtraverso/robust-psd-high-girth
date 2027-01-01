import PSDHighGirth.InvolutionMatching
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Lean.Elab.Tactic.Omega

namespace PSDHighGirth.Graph

open PSDHighGirth.InvolutionMatching

/-- The alternating perfect matching on an even cycle. -/
def cycleMate {n : ℕ} (hn : Even n) (v : Fin n) : Fin n :=
  if h : v.val % 2 = 0 then
    ⟨v.val + 1, by obtain ⟨k, hk⟩ := hn; have hv := v.isLt; omega⟩
  else
    ⟨v.val - 1, by have hv := v.isLt; omega⟩

theorem cycleMate_val_even {n : ℕ} (hn : Even n) (v : Fin n) (hv : v.val % 2 = 0) :
    (cycleMate hn v).val = v.val + 1 := by simp [cycleMate, hv]

theorem cycleMate_val_odd {n : ℕ} (hn : Even n) (v : Fin n) (hv : v.val % 2 ≠ 0) :
    (cycleMate hn v).val = v.val - 1 := by simp [cycleMate, hv]

def cyclePairing {n : ℕ} (hn : Even n) : Pairing (Fin n) where
  partner := cycleMate hn
  involutive v := by
    apply Fin.ext
    by_cases hv : v.val % 2 = 0
    · have hm := cycleMate_val_even hn v hv
      have hp : (cycleMate hn v).val % 2 ≠ 0 := by omega
      rw [cycleMate_val_odd hn _ hp, hm]
      omega
    · have hm := cycleMate_val_odd hn v hv
      have hp : (cycleMate hn v).val % 2 = 0 := by omega
      rw [cycleMate_val_even hn _ hp, hm]
      omega
  no_fixed v h := by
    have hh := congrArg Fin.val h
    by_cases hv : v.val % 2 = 0
    · rw [cycleMate_val_even hn v hv] at hh
      omega
    · rw [cycleMate_val_odd hn v hv] at hh
      omega

theorem cyclePairing_adj {n : ℕ} (hn : Even n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj v ((cyclePairing hn).partner v) := by
  apply SimpleGraph.cycleGraph_adj'.mpr
  change (v - cycleMate hn v).val = 1 ∨ (cycleMate hn v - v).val = 1
  by_cases hv : v.val % 2 = 0
  · right
    have hm := cycleMate_val_even hn v hv
    rw [Fin.sub_val_of_le (show v ≤ cycleMate hn v from by change v.val ≤ _; omega), hm]
    omega
  · left
    have hm := cycleMate_val_odd hn v hv
    rw [Fin.sub_val_of_le (show cycleMate hn v ≤ v from by change _ ≤ v.val; omega), hm]
    omega

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.cyclePairing
#print axioms PSDHighGirth.Graph.cyclePairing_adj

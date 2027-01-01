/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Concatenation.InterleavedSizing
import Mathlib.Algebra.Order.Floor.Div

/-!
# Exact batch sizes for interleaved memories

New finite optimization. For the family with parameters
`[[n^L, k^L, d^L]]`, the cheapest way to fit a given batch of logical
qubits with a minimum specified distance is to use only the shallowest
eligible blocks. This remains true even if a competing allocation may
mix any number of different levels and leave capacity unused.
-/

open Finset
open Matrix hiding row col

namespace CSSCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {C : CSSCode ι} {d : ℕ}

/-- A copy in a separate column retains the X distance bound. -/
theorem XDistGE.copies (h : C.XDistGE d) (κ : Type*) [Fintype κ] :
    (C.copies κ).XDistGE d := by
  classical
  intro x hx hw k
  apply h
  · apply LinearCode.mem_dual.mpr
    intro z hz
    have h0 := LinearCode.mem_dual.mp hx (placeColumn k z) (place_mem_colCode hz)
    rw [dotProduct_comm, dotProduct_place, dotProduct_comm] at h0
    exact h0
  · exact lt_of_le_of_lt (hammingNorm_comp_embedding_le
      (⟨fun i => (i, k), fun _ _ he => congrArg Prod.fst he⟩ : ι ↪ ι × κ) x) hw

/-- Parallel independent copies retain the quantum distance bound. -/
theorem distGE_copies (h : C.toStabCode.DistGE d) (κ : Type*) [Fintype κ] :
    (C.copies κ).toStabCode.DistGE d := by
  rw [distGE_toStabCode_iff] at h ⊢
  exact ⟨h.1.copies κ, XDistGE.copies (C := C.dual) h.2 κ⟩

/-- Physical sites for a batch of `B` logical qubits at depth `L`.
Unused capacity is charged. -/
def powerBudget (n k L B : ℕ) := n ^ L * (B ⌈/⌉ k ^ L)

/-- The lower bound applies to arbitrary finite mixtures of eligible
depths. A depth `j ≥ L` supplies `k^(j-L)` blocks' worth of capacity at
a cost of `n^(j-L)` blocks. -/
theorem powerBudget_le {n k B L : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (levels : κ → ℕ) (hel : ∀ j, L ≤ levels j) (hcap : B ≤ ∑ j, k ^ levels j) :
    powerBudget n k L B ≤ ∑ j, n ^ levels j := by
  have hdiv : B ⌈/⌉ k ^ L ≤ ∑ j, k ^ (levels j - L) := by
    rw [ceilDiv_le_iff_le_mul (pow_pos hk L), mul_sum]
    simpa only [← pow_add, Nat.add_sub_of_le (hel _)] using hcap
  refine (Nat.mul_le_mul_left _ hdiv).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  calc
    n ^ L * k ^ (levels j - L) ≤ n ^ L * n ^ (levels j - L) := by gcongr
    _ = n ^ levels j := by rw [← pow_add, Nat.add_sub_of_le (hel j)]

/-- Attainment by actual CSS codes. The physical length is exact even
when the last block is only partly used. -/
theorem powerBudget_attained {n k L : ℕ} (hk : 0 < k) (hn : Fintype.card ι = n ^ L)
    (hk' : C.toStabCode.numLogical = k ^ L) (hd : C.toStabCode.DistGE d) (B : ℕ) :
    let m := B ⌈/⌉ k ^ L
    Fintype.card (ι × Fin m) = powerBudget n k L B ∧
    B ≤ (C.copies (Fin m)).toStabCode.numLogical ∧
    (C.copies (Fin m)).toStabCode.DistGE d := by
  dsimp only
  refine ⟨?_, ?_, distGE_copies hd _⟩
  · rw [Fintype.card_prod, Fintype.card_fin, hn, powerBudget]
  · rw [numLogical_copies, Fintype.card_fin, hk', mul_comm]
    exact (ceilDiv_le_iff_le_mul (pow_pos hk L)).mp le_rfl

end CSSCode

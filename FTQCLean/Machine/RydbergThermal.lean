/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.RydbergPreparation
import FTQCLean.Stabilizer.Hilbert.Preparation.ThermalRate

/-!
# Matching-pulse depth of thermal preparation

A positive protected rate forces at least `log₂ r - O(1)` matching
CZ pulses for fixed trace error below one, constant positive slope,
constant sparsity, `r = O(n)` and `n / 2^r → 0`. A single protected
pair gives half this logarithmic coefficient. The workspace is
unrestricted and the single-qubit layers need not be Clifford.
-/

open Finset Matrix Pauli Real StabCode

namespace AtomArray

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype κ] {S : StabCode ι} {G : κ → Pauli ι}
    {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ} {J : κ → ℝ}
    {w δ r m j H : ℕ} {α β C d : ℝ}

/-- **Physical Gibbs preparation after discarding workspace.** One
can take `d = 2`. Then choose a fixed `j` to cover any fixed tolerance
below one when `n / 2^r` is small. -/
theorem Preparation.depth_of_gibbs (prep : Preparation H U) (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).weight ≤ w) (hδ : ∀ i, #{k | i ∈ (G k).support} ≤ δ)
    (h : ConfinesComponents G r m α) (hα : 0 < α)
    (hJ : ∀ i, 1 ≤ J i) (hβ : 0 ≤ β)
    (hc : 2 * exp 1 * ↑(max 1 (δ * (w - 1))) * 2 ^ δ ≤ exp (β * (α / 16)))
    (hm : 4 * m ≤ r) (hk : 0 < S.distanceQubits r)
    (hd : 0 < d) (hC : 0 < C)
    (he : d * δ * w * α * (r + 1) ≤
      8 * QCode.rateGap (Fintype.card ι) (S.distanceQubits r) * C ^ 2)
    (x : ι ⊕ η → F2)
    (ht : traceDistance ((checkHamiltonian G J).gibbsState β) (dataState (QCode.prepared U x)) <
      1 - Fintype.card ι / (2 : ℝ) ^ r - 1 / d ^ j) :
    α * (r + 1) ≤ max (4 * α) (16 * j * (C + δ)) * (2 : ℝ) ^ H := by
  by_cases hs : 4 * 2 ^ H ≤ r
  · have hj : α * (r + 1) < 16 * j * (2 : ℝ) ^ H * (C + δ) := by
      by_contra! hle
      apply ht.not_ge
      refine (hG.test_cold_rate hw hδ h hα hJ hβ hc hm hk hd hC he
        (by positivity) hs (by simpa using hle)).traceDistance (prep.spread.dataState_mem x)
    refine hj.le.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hr : (r : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ H := by
      exact_mod_cast Nat.lt_of_not_ge hs
    refine (mul_le_mul_of_nonneg_left hr hα.le).trans ?_
    rw [← mul_assoc, mul_comm α]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end AtomArray

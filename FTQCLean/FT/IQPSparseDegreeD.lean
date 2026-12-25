/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.IQPSparseDepth

/-!
# Sparse random IQP circuits with additional diagonal gates

Hangleiter et al., arXiv:2404.19005, App. *Sparse degree-`D` IQP circuits*, Corollary
`cor:degree-d anticoncentration`: random IQP circuits with `ℓ` uniformly random degree-2 gates
and any additional diagonal gates anticoncentrate at least as well as the sparse degree-2
ensemble. The source's proof groups the random degree-2 gates at the beginning of the circuit
and observes that the remaining gates can only decrease the second moment.

Here the additional gates are a fixed phase polynomial `g : 𝔽₂^n → 𝔽₂` (any product of `Z`,
`CZ`, `CCZ`, … gates, of any degree). Averaged over the random layers, the second moment of
`sparsePhase + g` is `2^{-3n} ∑_Z [∑_i Z_i = 0] (-1)^{∑_i g(Z_i)} (good(Z)/binom(n, 2))^ℓ`,
which is termwise at most the second moment without `g`.

## Main statements

* `IQP.Sparse.avgCollisionSparseWith_le`: `E ∑_x p_{g}(x)² ≤ E ∑_x p(x)²`.
* `IQP.Sparse.eventually_two_pow_mul_avgCollisionSparseWith_le`: anticoncentration
  `2^n E ∑_x p_g(x)² ≤ 3 + ε` at depth `ℓ ≥ 30 n log (12 n / ε)` for large `n`, uniformly in `g`.

**Scope restriction (diagonal gates with phases `±1`):** the additional diagonal gates of the
corollary are taken with phases `±1` (a phase polynomial over `𝔽₂`, which covers `Z`, `CZ`,
`CCZ` and every degree-`D` IQP gate of the source); diagonal gates with arbitrary phases are
covered in `FT/IQPSparseDiagonalPhase.lean`. **Local fix (rate of
`cor:degree-d anticoncentration`):** the printed rate `p(n) 2^{-2ℓ/n}` is false already without
additional gates (`IQP.Sparse.printed_rate_lt_excess`); the corrected depth bound of
`FT/IQPSparseDepth.lean` is transferred instead. Documented in
`docs/paper-gaps/bluvstein24_iqp_scope.tex`.
-/

open Finset

namespace IQP

namespace Sparse

variable {n : ℕ}

/-- The average collision probability of `ℓ` random sparse degree-2 layers followed by the fixed
diagonal gates of phase polynomial `g` (arXiv:2404.19005, Corollary
`cor:degree-d anticoncentration`: "`ℓ` uniformly random degree-2 gates and any additional
diagonal gates"). -/
noncomputable def avgCollisionSparseWith (g : (Fin n → F2) → F2) (ℓ : ℕ) : ℝ :=
  (Fintype.card (Fin ℓ → Layer n) : ℝ)⁻¹ *
    ∑ Ls : Fin ℓ → Layer n, ∑ x : Fin n → F2, probOf (fun z => sparsePhase Ls z + g z) x ^ 2

/-- Without additional gates the two averages agree. -/
theorem avgCollisionSparseWith_zero (ℓ : ℕ) :
    avgCollisionSparseWith (n := n) 0 ℓ = avgCollisionSparse n ℓ := by
  simp [avgCollisionSparseWith, avgCollisionSparse]

/-- **Additional diagonal gates can only decrease the second moment** (arXiv:2404.19005, proof
of Corollary `cor:degree-d anticoncentration`: "The remaining gates can only decrease the XEB").
-/
theorem avgCollisionSparseWith_le (g : (Fin n → F2) → F2) (ℓ : ℕ) :
    avgCollisionSparseWith g ℓ ≤ avgCollisionSparse n ℓ := by
  unfold avgCollisionSparseWith avgCollisionSparse
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [sum_probOf_sq]
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin ℓ → Layer n)))]
  refine sum_le_sum fun Z _ => ?_
  by_cases hZ : ∑ i, Z i = 0
  · simp only [hZ, ↓reduceIte]
    rw [← sum_mul, ← sum_mul]
    have hsplit : ∀ Ls : Fin ℓ → Layer n,
        sgn (∑ i, (sparsePhase Ls (Z i) + g (Z i))) =
          sgn (∑ i, g (Z i)) * sgn (∑ i, sparsePhase Ls (Z i)) := fun Ls => by
      rw [sum_add_distrib, AddChar.map_add_eq_mul, mul_comm]
    simp_rw [hsplit]
    rw [← mul_sum, sum_sgn_sparsePhase, sum_sgn_layerPhase hZ]
    have hnn : (0 : ℝ) ≤ (8 * (good Z : ℝ)) ^ ℓ * 2 ^ n := by positivity
    have hs : sgn (∑ i, g (Z i)) ≤ 1 := by
      rw [sgn_apply]; split_ifs <;> norm_num
    nlinarith
  · simp [hZ]

/-- **Anticoncentration with additional diagonal gates at depth `O(n log n)`** (arXiv:2404.19005,
Corollary `cor:degree-d anticoncentration`, corrected): for every `0 < ε ≤ 1` there is `N` such
that for all `n ≥ N`, `ℓ ≥ 30 n log (12 n / ε)` and every phase polynomial `g`,
`2^n E ∑_x p_g(x)² ≤ 3 + ε`.

**Scope restriction (diagonal gates with phases `±1`)** and **Local fix (rate of
`cor:degree-d anticoncentration`)**: see the module docstring and
`docs/paper-gaps/bluvstein24_iqp_scope.tex`. -/
theorem eventually_two_pow_mul_avgCollisionSparseWith_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ℓ : ℕ, 30 * n * Real.log (12 * n / ε) ≤ ℓ →
      ∀ g : (Fin n → F2) → F2, 2 ^ n * avgCollisionSparseWith g ℓ ≤ 3 + ε := by
  obtain ⟨N, hN⟩ := eventually_two_pow_mul_avgCollisionSparse_le hε hε1
  refine ⟨N, fun n hn ℓ hℓ g => ?_⟩
  have h := mul_le_mul_of_nonneg_left (avgCollisionSparseWith_le g ℓ)
    (show (0 : ℝ) ≤ 2 ^ n by positivity)
  exact h.trans (hN n hn ℓ hℓ)

end Sparse

end IQP

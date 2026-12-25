/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QHBStage4
import FTQCLean.Quantum.Code.HammingCrudeBases

/-!
# The quantum Hamming bound for `t ≥ 60` and `n ≥ 6t − 1`

Composition of the crude route of `docs/research/qhb_crude_route.md`:

* the bases `s = 1, 2, 3` (`QHBCrude.base_one`, `base_two`, `base_three`), assembled in
  `QCode.hamming_bound_of_large_s`;
* `R(s) ≤ E(s)` (`QHBStage2.volume_mul_B_le`);
* `E(s)` decreases in `n` (`QHBStep1.E_le_E_n0`);
* `E(s) ≤ 1` at `n = 6t − 1` for `t ≥ 60` and `4 ≤ s ≤ 2t` (`QHBStage4.E_le_one`).

The lengths `n < 6t − 1` are those excluded by Rains' bound (quant-ph/9611001, Theorem 15), which is
not proved here for general `t`. The range `4 ≤ t ≤ 59` is not covered by this file.
-/

namespace QCode

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **The quantum Hamming bound for `t ≥ 60` and `n ≥ 6t − 1`** (Zhang–Chen, arXiv:2606.15558,
Theorem 1, for these `t` and `n`): every qubit code `((n, K, d))` with `K ≥ 2` and
`d ≥ 2t + 1` satisfies `K V_t(n) ≤ 2ⁿ`. The lengths `n < 6t − 1` are excluded by Rains' bound,
which is not proved here for general `t`. -/
theorem hamming_bound_of_sixty_le (t : ℕ) (ht : 60 ≤ t) (hn : 6 * t ≤ Fintype.card ι + 1)
    (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1)) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι := by
  refine Q.hamming_bound_of_large_s t (by omega) hn hK hd fun s hs4 hs2 => ?_
  have hE := (QHBStep1.E_le_E_n0 t _ s (by omega) hn (by omega) hs2).trans
    (QHBStage4.E_le_one t s ht hs4 hs2)
  refine (QHBStage2.volume_mul_B_le t _ s (by omega) hn (by omega) hs2).trans ?_
  calc QHBStage2.E t (Fintype.card ι) s * lloyd t (Fintype.card ι) s ^ 2
      ≤ 1 * lloyd t (Fintype.card ι) s ^ 2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
    _ = _ := one_mul _

end QCode

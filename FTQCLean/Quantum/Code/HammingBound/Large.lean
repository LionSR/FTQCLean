/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Stage4
import FTQCLean.Quantum.Code.HammingBound.CrudeBases

/-!
# The quantum Hamming bound for `t ≥ 60` and `n ≥ 6t − 1`

Composition of the crude route of `docs/research/quantum-hamming/qhb_crude_route.md`:

* the bases `s = 1, 2, 3` (`QHBCrude.base_one`, `base_two`, `base_three`), assembled in
  `QCode.hamming_bound_of_large_s`;
* `R(s) ≤ E(s)` (`QHBStage2.volume_mul_B_le`);
* `E(s)` decreases in `n` (`QHBStep1.E_le_E_n0`);
* `E(s) ≤ 1` at `n = 6t − 1` for `t ≥ 60` and `4 ≤ s ≤ 2t` (`QHBStage4.E_le_one`).

Results: `QCode.hamming_bound_of_sixty_le` (every `t ≥ 60`, unconditional for `n ≥ 6t − 1`) and
`QCode.hamming_bound_of_six_mul_sub_one_le` (every `t ≥ 1` and `n ≥ 6t − 1`, with the finite
checks `QCode.Stage5` for `4 ≤ t ≤ 59` as an explicit hypothesis). The lengths `n < 6t − 1` are
those excluded by Rains' bound (quant-ph/9611001, Theorem 15), which is not proved here for
general `t`.
-/

namespace QCode

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **The quantum Hamming bound from `E(6t − 1, s) ≤ 1`**: for `t ≥ 3` and `n ≥ 6t − 1`, if
`E_t(6t − 1, s) ≤ 1` for every `4 ≤ s ≤ 2t`, then every qubit code `((n, K ≥ 2, 2t + 1))` satisfies
`K V_t(n) ≤ 2ⁿ`. -/
theorem hamming_bound_of_E_n0 (t : ℕ) (ht : 3 ≤ t) (hn : 6 * t ≤ Fintype.card ι + 1)
    (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1))
    (hE : ∀ s, 4 ≤ s → s ≤ 2 * t → QHBStage2.E t (6 * t - 1) s ≤ 1) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι := by
  refine Q.hamming_bound_of_large_s t ht hn hK hd fun s hs4 hs2 => ?_
  have hE' := (QHBStep1.E_le_E_n0 t _ s (by omega) hn (by omega) hs2).trans (hE s hs4 hs2)
  refine (QHBStage2.volume_mul_B_le t _ s (by omega) hn (by omega) hs2).trans ?_
  calc QHBStage2.E t (Fintype.card ι) s * lloyd t (Fintype.card ι) s ^ 2
      ≤ 1 * lloyd t (Fintype.card ι) s ^ 2 := mul_le_mul_of_nonneg_right hE' (sq_nonneg _)
    _ = _ := one_mul _

/-- **The quantum Hamming bound for `t ≥ 60` and `n ≥ 6t − 1`** (Zhang–Chen, arXiv:2606.15558,
Theorem 1, for these `t` and `n`): every qubit code `((n, K, d))` with `K ≥ 2` and
`d ≥ 2t + 1` satisfies `K V_t(n) ≤ 2ⁿ`. The lengths `n < 6t − 1` are excluded by Rains' bound,
which is not proved here for general `t`. -/
theorem hamming_bound_of_sixty_le (t : ℕ) (ht : 60 ≤ t) (hn : 6 * t ≤ Fintype.card ι + 1)
    (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1)) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι :=
  Q.hamming_bound_of_E_n0 t (by omega) hn hK hd fun s hs4 hs2 =>
    QHBStage4.E_le_one t s ht hs4 hs2

/-- The finite checks of Stage 5: `E_t(6t − 1, s) ≤ 1` for `4 ≤ t ≤ 59` and `4 ≤ s ≤ 2t`. -/
def Stage5 : Prop := ∀ t, 4 ≤ t → t ≤ 59 → ∀ s, 4 ≤ s → s ≤ 2 * t → QHBStage2.E t (6 * t - 1) s ≤ 1

/-- **The quantum Hamming bound for every `t ≥ 1` and `n ≥ 6t − 1`, given the finite checks of
Stage 5** (Zhang–Chen, arXiv:2606.15558, Theorem 1, for these `n`). The cases `t = 1, 2, 3` are
`hamming_bound_three`, `hamming_bound_five` and `hamming_bound_seven`; `4 ≤ t ≤ 59` uses the
hypothesis `Stage5`; `t ≥ 60` is `hamming_bound_of_sixty_le`. -/
theorem hamming_bound_of_six_mul_sub_one_le (h5 : Stage5) (t : ℕ) (ht : 1 ≤ t)
    (hn : 6 * t ≤ Fintype.card ι + 1) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1)) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι := by
  rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ (4 ≤ t ∧ t ≤ 59) ∨ 60 ≤ t by omega) with
    rfl | rfl | rfl | ⟨h4, h59⟩ | h60
  · simpa [volume, Finset.sum_range_succ] using Q.hamming_bound_three hK hd
  · simpa [volume, Finset.sum_range_succ, add_assoc] using Q.hamming_bound_five hK hd
  · simpa [volume, Finset.sum_range_succ, add_assoc] using Q.hamming_bound_seven hK hd
  · exact Q.hamming_bound_of_E_n0 t (by omega) hn hK hd (h5 t h4 h59)
  · exact Q.hamming_bound_of_sixty_le t h60 hn hK hd

end QCode

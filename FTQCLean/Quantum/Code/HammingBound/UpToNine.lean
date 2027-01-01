/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.All
import FTQCLean.Quantum.Code.Rains.GeneralNine

/-!
# The quantum Hamming bound for every qubit code of distance at most 20

Zhang and Chen (*Degeneracy Cannot Violate the Quantum Hamming Bound*, arXiv:2606.15558):

> **Theorem 1.** Every exact binary quantum subspace code ((n, K, d)) with K > 1 satisfies
> Eq. (1),

where Eq. (1) is `K V_t(n) ≤ 2ⁿ` with `t = ⌊(d − 1)/2⌋`. Here it is proved, with no hypothesis on
the length, for `1 ≤ t ≤ 9`, that is for every distance `3 ≤ d ≤ 20`:

* `QCode.hamming_bound_of_le_nine`, distance `d ≥ 2t + 1`;
* `QCode.hamming_bound_of_le_nine_even`, distance `d ≥ 2t + 2`.

It combines `QCode.hamming_bound_of_six_mul_sub_one_le'` (lengths `n ≥ 6t − 1`, every `t`) with
Rains' bound `QCode.six_mul_sub_one_le_card` (Rains, quant-ph/9611001, Theorem 15: no such code is
shorter than `6t − 1`), which the library has for `t ≤ 9`. For `t ≥ 10` only the lengths
`n ≥ 6t − 1` are covered.
-/

namespace QCode

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **The quantum Hamming bound for every qubit code with `1 ≤ t ≤ 9`** (Zhang–Chen,
arXiv:2606.15558, Theorem 1, for `d = 2t + 1 ≤ 19`): every code `((n, K, d))` with `K ≥ 2` and
`d ≥ 2t + 1`, degenerate or not, stabilizer or not, satisfies `K V_t(n) ≤ 2ⁿ`. -/
theorem hamming_bound_of_le_nine (t : ℕ) (ht : 1 ≤ t) (ht9 : t ≤ 9) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1)) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι := by
  have hn := Q.six_mul_sub_one_le_card t ht ht9 hK hd
  exact Q.hamming_bound_of_six_mul_sub_one_le' t ht (by omega) hK hd

/-- The even distance `d ≥ 2t + 2` (so `d ≤ 20`) follows from `2t + 1`, as in the source. -/
theorem hamming_bound_of_le_nine_even (t : ℕ) (ht : 1 ≤ t) (ht9 : t ≤ 9)
    (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 2)) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι :=
  Q.hamming_bound_of_le_nine t ht ht9 hK (hd.mono (by omega))

end QCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Large
import FTQCLean.Quantum.Code.HammingBound.Stage5Final

/-!
# The quantum Hamming bound for every `t` and every length `n ≥ 6t − 1`

Zhang and Chen (*Degeneracy Cannot Violate the Quantum Hamming Bound*, arXiv:2606.15558):

> **Theorem 1.** Every exact binary quantum subspace code ((n, K, d)) with K > 1 satisfies
> Eq. (1),

where Eq. (1) is `K V_t(n) ≤ 2ⁿ`, `V_t(n) = ∑_{j ≤ t} 3^j (n choose j)` and `t = ⌊(d − 1)/2⌋`.

`QCode.hamming_bound_of_six_mul_sub_one_le'` proves this for every `t ≥ 1` and every length
`n ≥ 6t − 1`, degenerate codes included, by the crude route of
`docs/research/quantum-hamming/qhb_crude_route.md`: the finite checks of Stage 5
(`QHBStage5.E_lt_one_at_n0`, `2 ≤ t ≤ 59`) discharge the hypothesis `QCode.Stage5` of
`QCode.hamming_bound_of_six_mul_sub_one_le`. The even distance `d = 2t + 2` follows as in the source
(`QCode.hamming_bound_of_six_mul_sub_one_le_even`).

**Not proved here:** the lengths `n < 6t − 1`. Rains' bound (quant-ph/9611001, Theorem 15) says
that no code `((n, K ≥ 2, 2t + 1))` exists there. It is in the library for `t ≤ 9`
(`QCode.six_mul_sub_one_le_card`), which gives the bound for every length when `t ≤ 9`
(`QCode.hamming_bound_of_le_nine`, in `QHBUpToNine`). For `t ≥ 10` the theorem is stated with the
hypothesis `n ≥ 6t − 1`.
-/

namespace QCode

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- The finite checks of Stage 5 hold. -/
theorem stage5 : Stage5 := fun t h4 h59 s hs4 hst =>
  (QHBStage5.E_lt_one_at_n0 (by omega) h59 (by omega) hst).le

/-- **The quantum Hamming bound for every `t ≥ 1` and every length `n ≥ 6t − 1`** (Zhang–Chen,
arXiv:2606.15558, Theorem 1, for these lengths): every qubit code `((n, K, d))` with `K ≥ 2` and
`d ≥ 2t + 1`, degenerate or not, satisfies `K V_t(n) ≤ 2ⁿ`. -/
theorem hamming_bound_of_six_mul_sub_one_le' (t : ℕ) (ht : 1 ≤ t)
    (hn : 6 * t ≤ Fintype.card ι + 1) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1)) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι :=
  Q.hamming_bound_of_six_mul_sub_one_le stage5 t ht hn hK hd

/-- The even distance `d ≥ 2t + 2` follows from `2t + 1`, as in the source. -/
theorem hamming_bound_of_six_mul_sub_one_le_even (t : ℕ) (ht : 1 ≤ t)
    (hn : 6 * t ≤ Fintype.card ι + 1) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 2)) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι :=
  Q.hamming_bound_of_six_mul_sub_one_le' t ht hn hK (hd.mono (by omega))

end QCode

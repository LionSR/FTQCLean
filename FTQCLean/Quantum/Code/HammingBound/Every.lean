/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.All
import FTQCLean.Quantum.Code.Rains.Final

/-!
# The quantum Hamming bound for every qubit code

Zhang and Chen (*Degeneracy Cannot Violate the Quantum Hamming Bound*, arXiv:2606.15558):

> **Theorem 1.** Every exact binary quantum subspace code ((n, K, d)) with K > 1 satisfies
> Eq. (1),

where Eq. (1) is `K V_t(n) ≤ 2ⁿ` with `t = ⌊(d − 1)/2⌋`. Here it is proved for every `n` and
every `d`:

* `QCode.hamming_bound_of_distGE`, distance `d ≥ 2t + 1`, `t ≥ 1`;
* `QCode.hamming_bound_qubit`, the statement of Theorem 1 (`t = ⌊(d − 1)/2⌋`, every `d`).

It combines `QCode.hamming_bound_of_six_mul_sub_one_le'` (lengths `n ≥ 6t − 1`) with Rains'
bound `QCode.six_mul_sub_one_le_card_of_distGE` (Rains, quant-ph/9611001, Theorem 15, odd
distance: no such code is shorter than `6t − 1`).
-/

namespace QCode

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **The quantum Hamming bound for every qubit code** (Zhang–Chen, arXiv:2606.15558, Theorem 1,
for `d ≥ 2t + 1`): every code `((n, K, d))` with `K ≥ 2` and `d ≥ 2t + 1`, `t ≥ 1`, degenerate or
not, stabilizer or not, satisfies `K V_t(n) ≤ 2ⁿ`. -/
theorem hamming_bound_of_distGE (t : ℕ) (ht : 1 ≤ t) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1)) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι := by
  have hn := Q.six_mul_sub_one_le_card_of_distGE t ht hK hd
  exact Q.hamming_bound_of_six_mul_sub_one_le' t ht (by omega) hK hd

/-- **Zhang–Chen, arXiv:2606.15558, Theorem 1:** every qubit code `((n, K, d))` with `K > 1`
satisfies `K V_t(n) ≤ 2ⁿ` with `t = ⌊(d − 1)/2⌋` (Eq. (1)). Every `n` and every `d`; degenerate,
impure and nonadditive codes are included. -/
theorem hamming_bound_qubit (d : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q d) :
    finrank ℂ Q * volume ((d - 1) / 2) (Fintype.card ι) ≤ 2 ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos ((d - 1) / 2) with h0 | ht
  · rw [h0]
    have h := Submodule.finrank_le Q
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun] at h
    simpa [volume] using h
  · exact Q.hamming_bound_of_distGE _ ht hK (hd.mono (by omega))

end QCode

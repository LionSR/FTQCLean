/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Classical.Bounds.HammingAndGilbertVarshamov
/-!
# The Gilbert–Varshamov bound for linear codes in entropy form

R. Trivedi, NAT7038 *High-rate codes* (Winter 2026), notes "Recap of Quantum Error Correction",
Section 3, equation (3.8): there is a linear code of rate `r` and relative distance `ε` as soon
as `r ≤ 1 - H(ε)`, up to `o(1)`. The finite form proved here has no error term: over a finite
field `K` with `q` elements, if `k log q + n H_q(d / n) ≤ n log q` and `d / n ≤ 1 - 1 / q`,
there is a linear code of dimension `k` and distance at least `d`.

## Main results

* `LinearCode.exists_finrank_eq_minDist_ge_of_entropy`: the statement over any finite field.
* `LinearCode.exists_finrank_eq_minDist_ge_of_binEntropy`: the binary case of equation (3.8),
  with the binary entropy.

**Local fix (range of the relative distance):** the notes apply (3.8) to every relative
distance in `(0, 1)`; the statements here assume `d / n ≤ 1 - 1 / q` (`d ≤ n / 2` for binary
codes), the range where the entropy bounds the volume of the Hamming ball, which is the estimate
(3.6) the argument uses. Above `1 / 2` the binary claim fails by the Plotkin bound. Recorded in
`docs/paper-gaps/trivedi_gv_entropy_form.tex`.
-/

open Real

namespace LinearCode

variable (K ι : Type*) [Field K] [Fintype K] [DecidableEq K] [Fintype ι]

/-- **Gilbert–Varshamov bound for linear codes, entropy form** (Trivedi, NAT7038, Recap,
equation (3.8)). Over a finite field with `q` elements, if `d q + n ≤ n q` and
`k log q + n H_q(d / n) ≤ n log q`, there is a linear code of dimension `k` and distance at
least `d`. -/
theorem exists_finrank_eq_minDist_ge_of_entropy {k d : ℕ}
    (hd : d * Fintype.card K + Fintype.card ι ≤ Fintype.card ι * Fintype.card K)
    (h : k * log (Fintype.card K) +
        Fintype.card ι * qaryEntropy (Fintype.card K) (d / Fintype.card ι) ≤
      Fintype.card ι * log (Fintype.card K)) :
    ∃ C : LinearCode K ι, Module.finrank K C = k ∧
      (d : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K)) := by
  set n := Fintype.card ι
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hball := hammingBallCard_le_exp_qaryEntropy hq2 hd
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hR : (q : ℝ) ^ k * hammingBallCard q n d ≤ (q : ℝ) ^ n :=
    calc (q : ℝ) ^ k * hammingBallCard q n d
        ≤ (q : ℝ) ^ k * exp (n * qaryEntropy q (d / n)) := by gcongr
      _ = exp (k * log q + n * qaryEntropy q (d / n)) := by
        rw [exp_add, ← log_pow, exp_log (by positivity)]
      _ ≤ exp (n * log q) := exp_le_exp.2 h
      _ = (q : ℝ) ^ n := by rw [← log_pow, exp_log (by positivity)]
  have hN : q ^ k * hammingBallCard q n d ≤ q ^ n := by exact_mod_cast hR
  have hN' : q ^ k * hammingBallCard q n (d - 1) ≤ q ^ n :=
    le_trans (Nat.mul_le_mul_left _ (hammingBallCard_mono _ _ (Nat.sub_le d 1))) hN
  obtain ⟨C, hC, hCd⟩ := gilbert_varshamov K ι hN'
  exact ⟨C, hC, le_trans (by exact_mod_cast (by omega : d ≤ d - 1 + 1)) hCd⟩

/-- **Gilbert–Varshamov bound for binary linear codes** (Trivedi, NAT7038, Recap,
equation (3.8)): if `2 d ≤ n` and `k log 2 + n H(d / n) ≤ n log 2`, that is
`k / n ≤ 1 - H(d / n) / log 2`, there is a binary linear code of dimension `k` and distance
at least `d`. -/
theorem exists_finrank_eq_minDist_ge_of_binEntropy {k d : ℕ}
    (hd : 2 * d ≤ Fintype.card ι)
    (h : k * log 2 + Fintype.card ι * binEntropy (d / Fintype.card ι) ≤
      Fintype.card ι * log 2) :
    ∃ C : LinearCode F2 ι, Module.finrank F2 C = k ∧
      (d : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → F2)) := by
  refine exists_finrank_eq_minDist_ge_of_entropy F2 ι ?_ ?_
  · rw [ZMod.card]
    omega
  · rw [ZMod.card]
    push_cast
    rwa [qaryEntropy_two]

end LinearCode

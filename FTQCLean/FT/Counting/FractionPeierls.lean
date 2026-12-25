/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FractionalPeierls

/-!
# Ceiling arithmetic for clusters with a constant fraction of faults

Decoders whose analysis is local, such as small-set-flip with noisy syndromes
(Fawzi–Grospellier–Leverrier), guarantee that each cluster of the decoder's support contains at
least a fraction `1/M` of faulty locations, `|C| ≤ M |C ∩ Φ|`. The Peierls bound for such
clusters is `BadFamily.prob_exists_fracFaulty_le` and its graph form
`SimpleGraph.prob_exists_fracFaulty_connected_le`. This file adds the ceiling arithmetic used by
the single-shot residual analysis: `⌈s/M⌉ ≤ k ↔ s ≤ M k`, and the bound
`C(s, ⌈s/M⌉) p^⌈s/M⌉ ≤ (2 q)^s` for `p ≤ q^M` with `0 ≤ q ≤ 1`.

## Main statements

* `BadFamily.ceil_div_le_iff`: `⌈s/M⌉ ≤ k ↔ s ≤ M k`.
* `BadFamily.choose_ceil_mul_pow_le`: the count of `⌈s/M⌉`-subsets weighted by `p^⌈s/M⌉`.

Sources: D. Gottesman, *Fault-tolerant quantum computation with constant overhead*,
arXiv:1310.2984, Theorem 3 (the case `M = 2`); O. Fawzi, A. Grospellier, A. Leverrier,
*Constant overhead quantum fault-tolerance with quantum expander codes*, arXiv:1808.03821,
Section 5 (percolation on `α`-subsets).
-/

open Finset

namespace BadFamily

theorem ceil_div_le_iff {M s k : ℕ} (hM : 1 ≤ M) : (s + M - 1) / M ≤ k ↔ s ≤ M * k := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

theorem choose_ceil_mul_pow_le {M : ℕ} (hM : 1 ≤ M) (s : ℕ) {p q : ℝ} (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ M) :
    (s.choose ((s + M - 1) / M) : ℝ) * p ^ ((s + M - 1) / M) ≤ (2 * q) ^ s := by
  have hchoose : (s.choose ((s + M - 1) / M) : ℝ) ≤ (2 : ℝ) ^ s := by
    exact_mod_cast (Nat.choose_le_two_pow s _)
  have hk : s ≤ M * ((s + M - 1) / M) := (ceil_div_le_iff hM).1 le_rfl
  have hpow : p ^ ((s + M - 1) / M) ≤ q ^ s :=
    calc p ^ ((s + M - 1) / M) ≤ (q ^ M) ^ ((s + M - 1) / M) := pow_le_pow_left₀ hp0 hpq _
      _ = q ^ (M * ((s + M - 1) / M)) := (pow_mul _ _ _).symm
      _ ≤ q ^ s := pow_le_pow_of_le_one hq0 hq1 hk
  rw [mul_pow]
  exact mul_le_mul hchoose hpow (pow_nonneg hp0 _) (by positivity)

end BadFamily

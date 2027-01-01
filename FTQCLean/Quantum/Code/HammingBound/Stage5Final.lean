/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Stage5A
import FTQCLean.Quantum.Code.HammingBound.Stage5B
import FTQCLean.Quantum.Code.HammingBound.Stage5C
/-! # Stage 5: `E(s) < 1` at `n₀ = 6t - 1` for `2 ≤ t ≤ 59`

The kernel checks of `QHBStage5`, `QHBStage5A`, `QHBStage5B` and `QHBStage5C`, together with
`QHBStage5.EQ_cast`, give `E t (6t - 1) s < 1` for `2 ≤ t ≤ 59` and every `1 ≤ s ≤ 2t`
(`QHBStage5.E_lt_one_at_n0`). With Stage 2 this gives the quantum Hamming bound at the single
length `n = 6t - 1` (`QCode.hamming_bound_at_n0`).

## Stronger than asked, and not proved

* Stage 5 of `docs/research/quantum-hamming/qhb_crude_route.md` asks for `4 ≤ t ≤ 59` and
  `4 ≤ s ≤ 2t`. The check also covers `t = 2, 3` and `s = 1, 2, 3`, at no real cost. It fails only
  at `t = 1`, where `E(2) ≈ 1.13` at `n = 5`.
* `QCode.hamming_bound_at_n0` is a special case of Zhang–Chen, arXiv:2606.15558, Theorem 1. It
  covers only `n = 6t - 1`. Other lengths `n ≥ 6t - 1` need the monotonicity of `E` in `n`
  (Step 1, Stage 3). Lengths `n < 6t - 1` need Rains' bound (Stage 6). Neither is proved here.
* Sanity check: the largest value over `4 ≤ t ≤ 59`, `4 ≤ s ≤ 2t` is `E ≈ 0.5588`, at
  `t = s = 4`. This matches §13 of the note (0.5589), and was computed outside Lean.
-/

namespace QHBStage5

theorem check_all {t : ℕ} (h2 : 2 ≤ t) (h59 : t ≤ 59) : check t = true := by
  rcases le_or_gt t 30 with h | h; · exact check_2_30 t h2 h
  rcases le_or_gt t 42 with h' | h'; · exact check_31_42 t h h'
  rcases le_or_gt t 51 with h'' | h''; · exact check_43_51 t h' h''
  exact check_52_59 t h'' h59

/-- **Stage 5**: `E(s) < 1` at `n₀ = 6t - 1` for `2 ≤ t ≤ 59` and every `1 ≤ s ≤ 2t`. -/
theorem E_lt_one_at_n0 {t : ℕ} (h2 : 2 ≤ t) (h59 : t ≤ 59) {s : ℕ} (hs : 1 ≤ s)
    (hst : s ≤ 2 * t) : QHBStage2.E t (6 * t - 1) s < 1 := by
  rw [← EQ_cast]
  exact_mod_cast EQ_lt_one_of_check (check_all h2 h59) hs hst

end QHBStage5

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **The quantum Hamming bound at `n = 6t - 1`, `2 ≤ t ≤ 59`**: every qubit code on
`n = 6t - 1` qubits of distance at least `2t + 1` and positive dimension `K` has
`K V_t(n) ≤ 2ⁿ`. This is a special case of Zhang–Chen, arXiv:2606.15558, Theorem 1. -/
theorem hamming_bound_at_n0 (t : ℕ) (h2 : 2 ≤ t) (h59 : t ≤ 59) (hQ : Q ≠ ⊥)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1)) (hn : Fintype.card ι = 6 * t - 1) :
    Module.finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι :=
  hamming_bound_of_E_le_one Q t (by omega) hQ hd (by omega) fun s hs hst =>
    (hn ▸ QHBStage5.E_lt_one_at_n0 h2 h59 hs hst).le

end QCode

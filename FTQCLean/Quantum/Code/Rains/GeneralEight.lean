/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Rains.General

/-!
# The length bound of Rains for every qubit code at distance 17

Rains (quant-ph/9611001, Theorem 15) at `t = 8`, for every qubit code with `K ≥ 2`, impure and
nonadditive ones included, by the method of `FTQCLean.Quantum.Code.Rains.General`. The
certificate at length `46` is an exact Farkas certificate of the general-code shadow linear
program (`docs/research/quantum-hamming/qhb/rains_certs/t8.json`).

## Main statements

* `QCode.not_distGE_seventeen_of_card_le_fortysix`.
-/

open Finset Module

namespace QCode

namespace RainsGeneral

/-- Bound weights excluding `((46, 2, 17))` (exact Farkas certificate, `qhb/rains_certs`). -/
def wB17 : ℕ → ℤ
  | 0 => 1153381966 | 1 => 870229184 | 2 => 392471486 | 3 => 276891104 | 4 => 120641792
  | 5 => 78625952 | 6 => 32873648 | 7 => 19423928 | 8 => 7730036 | 9 => 4019072 | 10 => 1506404
  | 11 => 654976 | 12 => 227664 | 13 => 74976 | 14 => 23488 | 15 => 4538 | 16 => 1167 | 18 => -17
  | _ => 0

/-- Shadow weights excluding `((46, 2, 17))`. -/
def wS17 : ℕ → ℤ
  | 0 => 470047688 | 2 => 155394008 | 4 => 45455144 | 5 => 1457376 | 6 => 11485880 | 7 => 1062024
  | 8 => 2416040 | 9 => 434112 | 10 => 398072 | 11 => 116960 | 12 => 45832 | 13 => 20000
  | 14 => 2776 | 15 => 1694 | _ => 0

end RainsGeneral

open RainsGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

set_option maxHeartbeats 4000000 in
-- `decide +kernel` on six lifted certificates at lengths 41-46 needs more than the default
set_option maxRecDepth 100000 in
/-- **Rains' bound at `t = 8`, for every qubit code:** there is no `((n, K, 17))` code with
`K ≥ 2` and `n ≤ 46` (Rains, quant-ph/9611001, Theorem 15, at `t = 8`; proved here from the
shadow linear program, impure and nonadditive codes included). -/
theorem not_distGE_seventeen_of_card_le_fortysix (hn : Fintype.card ι ≤ 46)
    (hK : 2 ≤ finrank ℂ Q) : ¬ DistGE (X := fun _ : ι => F2) Q 17 := by
  by_cases h : Fintype.card ι ≤ 40
  · exact fun hd => Q.not_distGE_fifteen_of_card_le_forty h hK (hd.mono (by norm_num))
  refine Q.not_distGE_of_lift (N := 46) wB17 wS17 hn (by omega) (by omega) hK
    fun n hlo hnN => ?_
  have : 41 ≤ n := by omega
  interval_cases n <;> decide +kernel

end QCode

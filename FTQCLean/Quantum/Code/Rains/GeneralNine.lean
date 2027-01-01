/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Rains.GeneralEight

/-!
# The length bound of Rains for every qubit code at distance 19, and the bound for `t ≤ 9`

Rains (quant-ph/9611001, Theorem 15) at `t = 9`, for every qubit code with `K ≥ 2`, impure and
nonadditive ones included, by the method of `FTQCLean.Quantum.Code.Rains.General`. The
certificate at length `52` is an exact Farkas certificate of the general-code shadow linear
program (`docs/research/quantum-hamming/qhb/rains_certs/t9.json`). The case `t ≥ 10` is not proved.

## Main statements

* `QCode.not_distGE_nineteen_of_card_le_fiftytwo`.
* `QCode.six_mul_sub_one_le_card`: Rains' bound `n ≥ 6 t − 1` for every qubit code with
  `K ≥ 2` and distance at least `2 t + 1`, `1 ≤ t ≤ 9`.
-/

open Finset Module

namespace QCode

namespace RainsGeneral

/-- Bound weights excluding `((52, 2, 19))` (exact Farkas certificate, `qhb/rains_certs`). -/
def wB19 : ℕ → ℤ
  | 0 => 43507796475 | 1 => 32999574300 | 2 => 14763618925 | 3 => 10559863776 | 4 => 4586613471
  | 5 => 3065423900 | 6 => 1285992675 | 7 => 792372504 | 8 => 319143209 | 9 => 177690660
  | 10 => 68207055 | 11 => 33262160 | 12 => 12050085 | 13 => 4884444 | 14 => 1645799 | 15 => 501480
  | 16 => 152805 | 17 => 27076 | 18 => 6771 | 20 => -95 | _ => 0

/-- Shadow weights excluding `((52, 2, 19))`. -/
def wS19 : ℕ → ℤ
  | 0 => 17809935000 | 2 => 5887613600 | 4 => 1754055072 | 5 => 43609104 | 6 => 462741048
  | 7 => 33286176 | 8 => 105394520 | 9 => 14747040 | 10 => 19950000 | 11 => 4560000 | 12 => 2950320
  | 13 => 998640 | 14 => 303848 | 15 => 143136 | 16 => 16392 | 17 => 10304 | _ => 0

end RainsGeneral

open RainsGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

set_option maxHeartbeats 4000000 in
-- `decide +kernel` on six lifted certificates at lengths 47-52 needs more than the default
set_option maxRecDepth 100000 in
/-- **Rains' bound at `t = 9`, for every qubit code:** there is no `((n, K, 19))` code with
`K ≥ 2` and `n ≤ 52` (Rains, quant-ph/9611001, Theorem 15, at `t = 9`; proved here from the
shadow linear program, impure and nonadditive codes included). -/
theorem not_distGE_nineteen_of_card_le_fiftytwo (hn : Fintype.card ι ≤ 52)
    (hK : 2 ≤ finrank ℂ Q) : ¬ DistGE (X := fun _ : ι => F2) Q 19 := by
  by_cases h : Fintype.card ι ≤ 46
  · exact fun hd => Q.not_distGE_seventeen_of_card_le_fortysix h hK (hd.mono (by norm_num))
  refine Q.not_distGE_of_lift (N := 52) wB19 wS19 hn (by omega) (by omega) hK
    fun n hlo hnN => ?_
  have : 47 ≤ n := by omega
  interval_cases n <;> decide +kernel

/-- **Rains' length bound for every qubit code, `1 ≤ t ≤ 9`** (Rains, quant-ph/9611001,
Theorem 15, odd distance): a code with `K ≥ 2` and distance at least `2 t + 1` has at least
`6 t − 1` qubits. Impure and nonadditive codes are included. The case `t ≥ 10` is not proved
here. -/
theorem six_mul_sub_one_le_card (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 9) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1)) : 6 * t - 1 ≤ Fintype.card ι := by
  by_contra hlt
  interval_cases t
  · exact Q.not_distGE_three_of_card_le_four (by omega) hK hd
  · exact Q.not_distGE_five_of_card_le_ten (by omega) hK hd
  · exact Q.not_distGE_seven_of_card_le_sixteen (by omega) hK hd
  · exact Q.not_distGE_nine_of_card_le_twentytwo (by omega) hK hd
  · exact Q.not_distGE_eleven_of_card_le_twentyeight (by omega) hK hd
  · exact Q.not_distGE_thirteen_of_card_le_thirtyfour (by omega) hK hd
  · exact Q.not_distGE_fifteen_of_card_le_forty (by omega) hK hd
  · exact Q.not_distGE_seventeen_of_card_le_fortysix (by omega) hK hd
  · exact Q.not_distGE_nineteen_of_card_le_fiftytwo (by omega) hK hd

end QCode

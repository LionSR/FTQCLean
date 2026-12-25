/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingSmall

/-!
# The length bound of Rains for every qubit code, up to distance 19

E. M. Rains, *Quantum shadow enumerators* (arXiv:quant-ph/9611001v2; IEEE Trans. Inform.
Theory 45 (1999)), Theorem 15:

> If a ((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1 for l < 5, and
> d ≤ 2m + 2 for l = 5.

For `d = 2 t + 1` this says `n ≥ 6 t − 1`. Rains gives no proof in the paper: the theorem is
taken "from [6]" (his *Shadow bounds for self-dual codes*), and the extension to impure codes
was added in the second arXiv version (see `docs/paper-gaps/rains99_thm15_impure.md`). Here the
bound is **proved for every qubit code, impure and nonadditive ones included, for `t ≤ 9`**,
from the shadow linear program for general codes (`QCode.not_distGE_of_shadowLP_le`). The case
`t ≥ 10` is not proved.

**The certificates.** For `t = 4, …, 7` the certificates are those of the stabilizer case at the
critical length `N = 6 t − 2` (`StabCode.not_distGE_9_of_card_22`, …,
`StabCode.not_distGE_15_of_card_40`). For `t = 8, 9` they are exact Farkas certificates of the
same linear program (`docs/research/qhb/rains_certs`). A code of length `n = N − m` becomes a
code of length `N` after adding `m` qubits in `|0⟩`; its enumerators become `A (x + y)^m`,
`B (x + y)^m` and `S (2 y)^m`. Transporting the certificate along this map gives the certificate
at length `n`: `wB'_l = 2^m ∑_k (m choose k) wB_{l + k}` (`QCode.RainsGeneral.liftB`) and
`wS'_l = 4^m wS_{l + m}` (`QCode.RainsGeneral.liftS`). The lifted certificates are checked here
by `decide +kernel`, so the lengthening itself is not needed in Lean. Lengths below `6 t − 7`
follow from the case `t − 1` (`QCode.DistGE.mono`).

## Main statements

* `QCode.not_distGE_nine_of_card_le_twentytwo`,
  `QCode.not_distGE_eleven_of_card_le_twentyeight`,
  `QCode.not_distGE_thirteen_of_card_le_thirtyfour`,
  `QCode.not_distGE_fifteen_of_card_le_forty`, `QCode.not_distGE_seventeen_of_card_le_fortysix`,
  `QCode.not_distGE_nineteen_of_card_le_fiftytwo`: there is no `((n, K, 2 t + 1))` qubit code
  with `K ≥ 2` and `n ≤ 6 t − 2`, for `t = 4, …, 9`.
* `QCode.six_mul_sub_one_le_card`: Rains' bound `n ≥ 6 t − 1` for every qubit code with
  `K ≥ 2` and distance at least `2 t + 1`, `1 ≤ t ≤ 9`.
-/

open Finset Module

namespace QCode

namespace RainsGeneral

/-- The bound weights of a certificate at length `n + m`, transported to length `n`. -/
def liftB (m : ℕ) (wB : ℕ → ℤ) (l : ℕ) : ℤ :=
  2 ^ m * ∑ k ∈ range (m + 1), (m.choose k : ℤ) * wB (l + k)

/-- The shadow weights of a certificate at length `n + m`, transported to length `n`. -/
def liftS (m : ℕ) (wS : ℕ → ℤ) (l : ℕ) : ℤ := 4 ^ m * wS (l + m)

/-- Bound weights excluding `((22, 2, 9))` (as in `StabCode.not_distGE_9_of_card_22`). -/
def wB9 : ℕ → ℤ
  | 0 => 2640 | 1 => 2400 | 2 => 840 | 3 => 684 | 4 => 216 | 5 => 144 | 6 => 40 | 7 => 17
  | 8 => 4 | _ => 0

/-- Shadow weights excluding `((22, 2, 9))`. -/
def wS9 : ℕ → ℤ
  | 0 => 1320 | 2 => 360 | 3 => 108 | 4 => 72 | 5 => 48 | 6 => 8 | 7 => 9 | _ => 0

/-- Bound weights excluding `((28, 2, 11))` (as in `StabCode.not_distGE_11_of_card_28`). -/
def wB11 : ℕ → ℤ
  | 0 => 20020 | 1 => 18590 | 2 => 6435 | 3 => 5500 | 4 => 1760 | 5 => 1320 | 6 => 385
  | 7 => 230 | 8 => 60 | 9 => 22 | 10 => 5 | _ => 0

/-- Shadow weights excluding `((28, 2, 11))`. -/
def wS11 : ℕ → ℤ
  | 0 => 10010 | 2 => 2860 | 3 => 660 | 4 => 660 | 5 => 330 | 6 => 110 | 7 => 90 | 8 => 10
  | 9 => 12 | _ => 0

/-- Bound weights excluding `((34, 2, 13))` (as in `StabCode.not_distGE_13_of_card_34`). -/
def wB13 : ℕ → ℤ
  | 0 => 49504 | 1 => 46592 | 2 => 16016 | 3 => 14105 | 4 => 4550 | 5 => 3640 | 6 => 1092
  | 7 => 754 | 8 => 208 | 9 => 112 | 10 => 28 | 11 => 9 | 12 => 2 | _ => 0

/-- Shadow weights excluding `((34, 2, 13))`. -/
def wS13 : ℕ → ℤ
  | 0 => 24752 | 2 => 7280 | 3 => 1365 | 4 => 1820 | 5 => 728 | 6 => 364 | 7 => 234 | 8 => 52
  | 9 => 48 | 10 => 4 | 11 => 5 | _ => 0

/-- Bound weights excluding `((40, 2, 15))` (as in `StabCode.not_distGE_15_of_card_40`). -/
def wB15 : ℕ → ℤ
  | 0 => 1085280 | 1 => 1031016 | 2 => 352716 | 3 => 317016 | 4 => 102816 | 5 => 85680
  | 6 => 26180 | 7 => 19600 | 8 => 5600 | 9 => 3570 | 10 => 945 | 11 => 462 | 12 => 112
  | 13 => 32 | 14 => 7 | _ => 0

/-- Shadow weights excluding `((40, 2, 15))`. -/
def wS15 : ℕ → ℤ
  | 0 => 542640 | 2 => 162792 | 3 => 25704 | 4 => 42840 | 5 => 14280 | 6 => 9520 | 7 => 5040
  | 8 => 1680 | 9 => 1260 | 10 => 210 | 11 => 210 | 12 => 14 | 13 => 18 | _ => 0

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

/-- The shadow linear program with the transported certificate, for `N - 5 ≤ n ≤ N`: no code of
dimension at least `2` and distance at least `d` on `n` qubits. -/
theorem not_distGE_of_lift {N d : ℕ} (wB wS : ℕ → ℤ) (hn : Fintype.card ι ≤ N)
    (hlo : N ≤ Fintype.card ι + 5) (hpos : 0 < Fintype.card ι) (hK : 2 ≤ finrank ℂ Q)
    (hcert : ∀ n, N ≤ n + 5 → n ≤ N →
      (∀ j ∈ range (n + 1), d ≤ j → liftB (N - n) wB j ≤ 0) ∧
      (∀ j ∈ range (n + 1), 0 ≤ liftS (N - n) wS j) ∧
      0 < StabCode.shadowLPWeight n (n - 1) (liftB (N - n) wB) (liftS (N - n) wS) 0 ∧
      ∀ i ∈ range (n + 1), 0 < i →
        0 ≤ StabCode.shadowLPWeight n (n - 1) (liftB (N - n) wB) (liftS (N - n) wS) i) :
    ¬ DistGE (X := fun _ : ι => F2) Q d := by
  obtain ⟨h1, h2, h3, h4⟩ := hcert _ hlo hn
  refine Q.not_distGE_of_shadowLP_le (r := Fintype.card ι - 1) (by omega)
    (by rw [show Fintype.card ι - (Fintype.card ι - 1) = 1 by omega]; simpa using hK)
    _ _ h1 h2 h3 h4

/-- **Rains' bound at `t = 4`, for every qubit code:** there is no `((n, K, 9))` code with
`K ≥ 2` and `n ≤ 22` (Rains, quant-ph/9611001, Theorem 15, at `t = 4`; proved here from the
shadow linear program, impure and nonadditive codes included). -/
theorem not_distGE_nine_of_card_le_twentytwo (hn : Fintype.card ι ≤ 22)
    (hK : 2 ≤ finrank ℂ Q) : ¬ DistGE (X := fun _ : ι => F2) Q 9 := by
  by_cases h : Fintype.card ι ≤ 16
  · exact fun hd => Q.not_distGE_seven_of_card_le_sixteen h hK (hd.mono (by norm_num))
  refine Q.not_distGE_of_lift (N := 22) wB9 wS9 hn (by omega) (by omega) hK
    fun n hlo hnN => ?_
  have : 17 ≤ n := by omega
  interval_cases n <;> decide +kernel

set_option maxRecDepth 100000 in
/-- **Rains' bound at `t = 5`, for every qubit code:** there is no `((n, K, 11))` code with
`K ≥ 2` and `n ≤ 28` (Rains, quant-ph/9611001, Theorem 15, at `t = 5`; proved here from the
shadow linear program, impure and nonadditive codes included). -/
theorem not_distGE_eleven_of_card_le_twentyeight (hn : Fintype.card ι ≤ 28)
    (hK : 2 ≤ finrank ℂ Q) : ¬ DistGE (X := fun _ : ι => F2) Q 11 := by
  by_cases h : Fintype.card ι ≤ 22
  · exact fun hd => Q.not_distGE_nine_of_card_le_twentytwo h hK (hd.mono (by norm_num))
  refine Q.not_distGE_of_lift (N := 28) wB11 wS11 hn (by omega) (by omega) hK
    fun n hlo hnN => ?_
  have : 23 ≤ n := by omega
  interval_cases n <;> decide +kernel

set_option maxRecDepth 100000 in
/-- **Rains' bound at `t = 6`, for every qubit code:** there is no `((n, K, 13))` code with
`K ≥ 2` and `n ≤ 34` (Rains, quant-ph/9611001, Theorem 15, at `t = 6`; proved here from the
shadow linear program, impure and nonadditive codes included). -/
theorem not_distGE_thirteen_of_card_le_thirtyfour (hn : Fintype.card ι ≤ 34)
    (hK : 2 ≤ finrank ℂ Q) : ¬ DistGE (X := fun _ : ι => F2) Q 13 := by
  by_cases h : Fintype.card ι ≤ 28
  · exact fun hd => Q.not_distGE_eleven_of_card_le_twentyeight h hK (hd.mono (by norm_num))
  refine Q.not_distGE_of_lift (N := 34) wB13 wS13 hn (by omega) (by omega) hK
    fun n hlo hnN => ?_
  have : 29 ≤ n := by omega
  interval_cases n <;> decide +kernel

set_option maxHeartbeats 1000000 in
-- `decide +kernel` on six lifted certificates at lengths 35-40 needs more than the default
set_option maxRecDepth 100000 in
/-- **Rains' bound at `t = 7`, for every qubit code:** there is no `((n, K, 15))` code with
`K ≥ 2` and `n ≤ 40` (Rains, quant-ph/9611001, Theorem 15, at `t = 7`; proved here from the
shadow linear program, impure and nonadditive codes included). -/
theorem not_distGE_fifteen_of_card_le_forty (hn : Fintype.card ι ≤ 40)
    (hK : 2 ≤ finrank ℂ Q) : ¬ DistGE (X := fun _ : ι => F2) Q 15 := by
  by_cases h : Fintype.card ι ≤ 34
  · exact fun hd => Q.not_distGE_thirteen_of_card_le_thirtyfour h hK (hd.mono (by norm_num))
  refine Q.not_distGE_of_lift (N := 40) wB15 wS15 hn (by omega) (by omega) hK
    fun n hlo hnN => ?_
  have : 35 ≤ n := by omega
  interval_cases n <;> decide +kernel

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

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.PropagationRules
import FTQCLean.Stabilizer.Bounds.ShadowEnumerator

/-!
# The bound of Rains for small distances

A stabilizer code on `n` qubits with `k ≥ 1` encoded qubits and distance `d` has
`n ≥ 6 ⌊(d - 1) / 2⌋ - 1` for odd `d` and `n ≥ 6 ⌊(d - 1) / 2⌋` for even `d`: at most
`⌊(n + 1) / 6⌋` errors can be corrected (E. M. Rains, *Quantum shadow enumerators*, IEEE Trans.
Inform. Theory 45 (1999), Theorem 15; the proof is in Rains, *Shadow bounds for self-dual codes*,
IEEE Trans. Inform. Theory 44 (1998)). Here the bound is proved for `d ≤ 16`, for stabilizer codes,
degenerate ones included.

For every `t ≤ 7` an exact certificate of the shadow linear program
(`StabCode.not_distGE_of_shadowLP_le`) excludes `[[6 t - 2, ≥ 1, 2 t + 1]]` and
`[[6 t - 1, ≥ 1, 2 t + 2]]`. The certificates were found by an exact rational simplex method and
are checked by `decide`. Shorter codes are excluded by adding qubits in `|0⟩`
(`StabCode.exists_lengthen`). The general case, for all `d`, is not proved: certificates were
found for every `t ≤ 8`, but no formula for them in `t`, and those for `t = 8` exceed the default
limits of the elaborator.

## Main statements

* `StabCode.not_distGE_of_card_le`: a code that cannot exist at length `N` cannot exist at a
  shorter length.
* `StabCode.rains_odd`, `StabCode.rains_even`: the bound for `d = 2 t + 1` and `d = 2 t + 2`,
  `1 ≤ t ≤ 7`.
-/

namespace StabCode

variable {ι : Type} [Fintype ι]

/-- No `[[4, k, 3]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_3_of_card_4 (S : StabCode ι) (hn : Fintype.card ι = 4)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 3 := by
  have hr : S.rank ≤ 3 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with | 0 => 4 | 1 => 2 | 2 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 2 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[5, k, 4]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_4_of_card_5 (S : StabCode ι) (hn : Fintype.card ι = 5)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 4 := by
  have hr : S.rank ≤ 4 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with | 0 => 20 | 1 => 10 | 2 => 4 | 3 => 1 | _ => 0
  let wS : ℕ → ℤ := fun _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[10, k, 5]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_5_of_card_10 (S : StabCode ι) (hn : Fintype.card ι = 10)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 5 := by
  have hr : S.rank ≤ 9 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with | 0 => 40 | 1 => 32 | 2 => 12 | 3 => 7 | 4 => 2 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 20 | 2 => 4 | 3 => 3 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[11, k, 6]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_6_of_card_11 (S : StabCode ι) (hn : Fintype.card ι = 11)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 6 := by
  have hr : S.rank ≤ 10 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 540 | 1 => 270 | 2 => 144 | 3 => 56 | 4 => 22 | 5 => 5 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 120 | 3 => 8 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[16, k, 7]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_7_of_card_16 (S : StabCode ι) (hn : Fintype.card ι = 16)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 7 := by
  have hr : S.rank ≤ 15 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 112 | 1 => 98 | 2 => 35 | 3 => 26 | 4 => 8 | 5 => 4 | 6 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 56 | 2 => 14 | 3 => 6 | 4 => 2 | 5 => 2 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[17, k, 8]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_8_of_card_17 (S : StabCode ι) (hn : Fintype.card ι = 17)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 8 := by
  have hr : S.rank ≤ 16 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 4368 | 1 => 2184 | 2 => 1260 | 3 => 539 | 4 => 268 | 5 => 90 | 6 => 32 | 7 => 7 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 1344 | 2 => 168 | 3 => 56 | 5 => 16 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[22, k, 9]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_9_of_card_22 (S : StabCode ι) (hn : Fintype.card ι = 22)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 9 := by
  have hr : S.rank ≤ 21 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 2640 | 1 => 2400 | 2 => 840 | 3 => 684 | 4 => 216 | 5 => 144 | 6 => 40 | 7 => 17 | 8 => 4
    | _ => 0
  let wS : ℕ → ℤ := fun j => match j with
    | 0 => 1320 | 2 => 360 | 3 => 108 | 4 => 72 | 5 => 48 | 6 => 8 | 7 => 9 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

set_option maxRecDepth 100000 in
/-- No `[[23, k, 10]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_10_of_card_23 (S : StabCode ι) (hn : Fintype.card ι = 23)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 10 := by
  have hr : S.rank ≤ 22 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 11220 | 1 => 5610 | 2 => 3360 | 3 => 1500 | 4 => 816 | 5 => 312 | 6 => 144 | 7 => 44
    | 8 => 14 | 9 => 3 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with
    | 0 => 3960 | 2 => 720 | 3 => 120 | 4 => 72 | 5 => 48 | 7 => 8 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

set_option maxRecDepth 100000 in
/-- No `[[28, k, 11]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_11_of_card_28 (S : StabCode ι) (hn : Fintype.card ι = 28)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 11 := by
  have hr : S.rank ≤ 27 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 20020 | 1 => 18590 | 2 => 6435 | 3 => 5500 | 4 => 1760 | 5 => 1320 | 6 => 385 | 7 => 230
    | 8 => 60 | 9 => 22 | 10 => 5 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with
    | 0 => 10010 | 2 => 2860 | 3 => 660 | 4 => 660 | 5 => 330 | 6 => 110 | 7 => 90 | 8 => 10
    | 9 => 12 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

set_option maxRecDepth 100000 in
/-- No `[[29, k, 12]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_12_of_card_29 (S : StabCode ι) (hn : Fintype.card ι = 29)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 12 := by
  have hr : S.rank ≤ 28 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 1453452 | 1 => 798798 | 2 => 449592 | 3 => 224653 | 4 => 118712 | 5 => 52228 | 6 => 25212
    | 7 => 9273 | 8 => 3852 | 9 => 1078 | 10 => 320 | 11 => 55 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with
    | 0 => 288288 | 2 => 51480 | 3 => 11440 | 4 => 5280 | 5 => 5280 | 7 => 1320 | 9 => 160
    | 10 => 24 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

set_option maxRecDepth 100000 in
/-- No `[[34, k, 13]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_13_of_card_34 (S : StabCode ι) (hn : Fintype.card ι = 34)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 13 := by
  have hr : S.rank ≤ 33 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 49504 | 1 => 46592 | 2 => 16016 | 3 => 14105 | 4 => 4550 | 5 => 3640 | 6 => 1092
    | 7 => 754 | 8 => 208 | 9 => 112 | 10 => 28 | 11 => 9 | 12 => 2 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with
    | 0 => 24752 | 2 => 7280 | 3 => 1365 | 4 => 1820 | 5 => 728 | 6 => 364 | 7 => 234 | 8 => 52
    | 9 => 48 | 10 => 4 | 11 => 5 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

set_option maxRecDepth 100000 in
/-- No `[[35, k, 14]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_14_of_card_35 (S : StabCode ι) (hn : Fintype.card ι = 35)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 14 := by
  have hr : S.rank ≤ 34 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 2103920 | 1 => 1126216 | 2 => 658112 | 3 => 326144 | 4 => 181090 | 5 => 81445
    | 6 => 42224 | 7 => 16744 | 8 => 7852 | 9 => 2626 | 10 => 1040 | 11 => 272 | 12 => 74 | 13 => 13
    | _ => 0
  let wS : ℕ → ℤ := fun j => match j with
    | 0 => 495040 | 2 => 104832 | 3 => 14560 | 4 => 16380 | 5 => 7280 | 6 => 1456 | 7 => 2184
    | 9 => 416 | 11 => 40 | 12 => 4 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

set_option maxRecDepth 100000 in
/-- No `[[40, k, 15]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_15_of_card_40 (S : StabCode ι) (hn : Fintype.card ι = 40)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 15 := by
  have hr : S.rank ≤ 39 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 1085280 | 1 => 1031016 | 2 => 352716 | 3 => 317016 | 4 => 102816 | 5 => 85680
    | 6 => 26180 | 7 => 19600 | 8 => 5600 | 9 => 3570 | 10 => 945 | 11 => 462 | 12 => 112 | 13 => 32
    | 14 => 7 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with
    | 0 => 542640 | 2 => 162792 | 3 => 25704 | 4 => 42840 | 5 => 14280 | 6 => 9520 | 7 => 5040
    | 8 => 1680 | 9 => 1260 | 10 => 210 | 11 => 210 | 12 => 14 | 13 => 18 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

set_option maxRecDepth 100000 in
/-- No `[[41, k, 16]]` stabilizer code with `k ≥ 1`, by an exact shadow certificate. -/
theorem not_distGE_16_of_card_41 (S : StabCode ι) (hn : Fintype.card ι = 41)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 16 := by
  have hr : S.rank ≤ 40 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with
    | 0 => 35194080 | 1 => 18527280 | 2 => 11100864 | 3 => 5476788 | 4 => 3144048 | 5 => 1434120
    | 6 => 779280 | 7 => 322660 | 8 => 162720 | 9 => 59600 | 10 => 26920 | 11 => 8395 | 12 => 3148
    | 13 => 786 | 14 => 196 | 15 => 35 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with
    | 0 => 9302400 | 2 => 2170560 | 3 => 217056 | 4 => 411264 | 5 => 114240 | 6 => 57120
    | 7 => 38080 | 8 => 4480 | 9 => 8960 | 11 => 1400 | 13 => 112 | 14 => 8 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- **Lengthening.** If no code on `N` qubits encodes a qubit with distance `d`, neither does a code
on fewer qubits. -/
theorem not_distGE_of_card_le {N d : ℕ}
    (h : ∀ (κ : Type) [Fintype κ] (T : StabCode κ), Fintype.card κ = N → 1 ≤ T.numLogical →
      ¬ T.DistGE d) (S : StabCode ι) (hn : Fintype.card ι ≤ N) (hk : 1 ≤ S.numLogical) :
    ¬ S.DistGE d := by
  have key : ∀ (m : ℕ) (κ : Type) [Fintype κ] (T : StabCode κ), Fintype.card κ + m = N →
      1 ≤ T.numLogical → ¬ T.DistGE d := by
    intro m
    induction m with
    | zero => exact fun κ _ T hκ => h κ T (by simpa using hκ)
    | succ m ih =>
      intro κ _ T hκ hkT hT
      obtain ⟨T', hk', hT'⟩ := exists_lengthen T hT
      refine ih (κ ⊕ Unit) T' ?_ (by omega) hT'
      rw [Fintype.card_sum, Fintype.card_unit]
      omega
  exact key (N - Fintype.card ι) ι S (by omega) hk

/-- **The bound of Rains for odd distance**, `d = 2 t + 1` with `1 ≤ t ≤ 7`: a stabilizer code with
`k ≥ 1` and distance at least `2 t + 1` has at least `6 t - 1` qubits. -/
theorem rains_odd (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 7) (S : StabCode ι) (hk : 1 ≤ S.numLogical)
    (hd : S.DistGE (2 * t + 1)) : 6 * t - 1 ≤ Fintype.card ι := by
  by_contra hlt
  refine not_distGE_of_card_le (N := 6 * t - 2) (fun κ _ T hκ hkT => ?_) S (by omega) hk hd
  interval_cases t
  · exact not_distGE_3_of_card_4 T hκ hkT
  · exact not_distGE_5_of_card_10 T hκ hkT
  · exact not_distGE_7_of_card_16 T hκ hkT
  · exact not_distGE_9_of_card_22 T hκ hkT
  · exact not_distGE_11_of_card_28 T hκ hkT
  · exact not_distGE_13_of_card_34 T hκ hkT
  · exact not_distGE_15_of_card_40 T hκ hkT

/-- **The bound of Rains for even distance**, `d = 2 t + 2` with `1 ≤ t ≤ 7`: a stabilizer code
with `k ≥ 1` and distance at least `2 t + 2` has at least `6 t` qubits. -/
theorem rains_even (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 7) (S : StabCode ι) (hk : 1 ≤ S.numLogical)
    (hd : S.DistGE (2 * t + 2)) : 6 * t ≤ Fintype.card ι := by
  by_contra hlt
  refine not_distGE_of_card_le (N := 6 * t - 1) (fun κ _ T hκ hkT => ?_) S (by omega) hk hd
  interval_cases t
  · exact not_distGE_4_of_card_5 T hκ hkT
  · exact not_distGE_6_of_card_11 T hκ hkT
  · exact not_distGE_8_of_card_17 T hκ hkT
  · exact not_distGE_10_of_card_23 T hκ hkT
  · exact not_distGE_12_of_card_29 T hκ hkT
  · exact not_distGE_14_of_card_35 T hκ hkT
  · exact not_distGE_16_of_card_41 T hκ hkT

end StabCode

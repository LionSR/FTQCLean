/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCount
import FTQCLean.FT.HGPSingleShotSlotMagicTower
import FTQCLean.FT.SingleShotPairTower
import FTQCLean.FT.Tower.SlotCodeRM15

/-!
# The level of a slot tower and its size

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449, and Section 7, line 573) prepares the
ancilla of a non-Clifford gate by a circuit in a concatenated code, decoded level by level, and
asks that the ancilla fail with probability small enough to be absorbed in the failure
probability of the whole computation. The slot of a `T` gate here uses two concatenated codes at
the same level `r = towerLevel βt W`: the Steane code, for the pair on two blocks of the
single-shot code, and the concatenated 15-bit code on which the `π/8` gate is transversal, of
`15 ^ r` qubits, for the one-qubit magic state. This file collects the arithmetic of that choice
of level.

## Main statements

* `FTQCLean.Tower.slotFailBound_le`: below `min pairThreshold (1 / 8610)`, the failure bound
  `M p r(p) ^ (2 ^ r - 1) + (105 · 41 p) ^ (2 ^ r) / 105` of a slot, with `M` the locations of the
  preparation of the pair and `r(p)` the contraction ratio of the Steane tower, times `W ^ βt`, is
  at most `(M + 1) / W`.
* `FTQCLean.Tower.eventually_slotFailBound_le`: on blocks of `N ≤ K₀ (⌊log₂ W⌋ + 1)²` qubits,
  `(m + m² + 1) / W ≤ δ` eventually in `W`, with `m = 2 N + 15 ^ r`.
* `FTQCLean.Tower.slotSize_le_towerBudget`: the size bound
  `(2 m + m²) (2 ((βt + 1) ⌈log₂ W⌉ + 1)) ^ 9 + 2 · 15 ^ r + 3` with `m = 2 N + 15 ^ r` is at most
  the tower budget of every exponent `e ≥ 21`.
* `FTQCLean.Tower.card_slotMagicPT_rm15_le`: the slot tower with the concatenated 15-bit code at
  the level `towerLevel βt W` fits the tower budget of every exponent `e ≥ 21`.

The exponent: `15 ^ r ≤ (2 ^ r) ^ 4 ≤ X ^ 4` with `X = 2 ((βt + 1) ⌈log₂ W⌉ + 1)`, so the size is
`O((N + 1)² X ^ 17)`. The tower budget `16 (N + 1)² X ^ (e - 4)` charges the factor `(N + 1)²`
separately, so it dominates the size bound uniformly in `N` exactly from `e - 4 = 17`.
-/

open Filter

namespace FTQCLean.Tower

open Steane SingleShotSpace

/-- `15 ^ r ≤ (2 ^ r) ^ 4`. -/
theorem fifteen_pow_le (r : ℕ) : 15 ^ r ≤ (2 ^ r) ^ 4 := by
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) r

/-- **The failure bound of a slot at the tower level** (Gottesman `arXiv:1310.2984v3`, Section 7,
line 573). Let `0 ≤ p ≤ min pairThreshold (1 / 8610)`, so that the Steane tower contracts,
`r(p) ≤ 1/2`, and `105 · 41 p ≤ 1/2`. At the level `ℓ = towerLevel βt W`, for `W ≥ 1` and every
`M`,
`W ^ βt (M p r(p) ^ (2 ^ ℓ - 1) + (105 · 41 p) ^ (2 ^ ℓ) / 105) ≤ (M + 1) / W`. -/
theorem slotFailBound_le {βt W : ℕ} (hW : 1 ≤ W) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ min Steane.pairThreshold (1 / 8610)) (M : ℕ) :
    ((W ^ βt : ℕ) : ℝ) * (M * (p * steane.levelRatio 1 p ^ (2 ^ towerLevel βt W - 1)) +
      (105 * (41 * p)) ^ (2 ^ towerLevel βt W) / 105) ≤ (M + 1) / W := by
  set ℓ := towerLevel βt W
  have hr := levelRatio_le_of_le_pairThreshold (hp.trans (min_le_left _ _))
  have hr0 := steane.levelRatio_nonneg 1 hp0
  have hp1 : p ≤ 1 / 8610 := hp.trans (min_le_right _ _)
  have h1 : p * steane.levelRatio 1 p ^ (2 ^ ℓ - 1) ≤ (1 / 2 : ℝ) ^ (2 ^ ℓ - 1) := by
    calc p * steane.levelRatio 1 p ^ (2 ^ ℓ - 1) ≤ 1 * (1 / 2 : ℝ) ^ (2 ^ ℓ - 1) := by
          gcongr
          linarith
      _ = _ := one_mul _
  have hq0 : 0 ≤ 105 * (41 * p) := by positivity
  have hq : 105 * (41 * p) ≤ 1 / 2 := by linarith
  have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have h2 : (105 * (41 * p)) ^ (2 ^ ℓ) / 105 ≤ (1 / 2 : ℝ) ^ (2 ^ ℓ - 1) := by
    have hle : (105 * (41 * p)) ^ (2 ^ ℓ) ≤ (1 / 2 : ℝ) ^ (2 ^ ℓ) := by gcongr
    have hsplit : (1 / 2 : ℝ) ^ (2 ^ ℓ) = (1 / 2) ^ (2 ^ ℓ - 1) * (1 / 2) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    have hh : (0 : ℝ) ≤ (1 / 2) ^ (2 ^ ℓ - 1) := by positivity
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hWβ : (0 : ℝ) ≤ ((W ^ βt : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlev := pow_mul_half_pow_towerLevel_le βt hW
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  calc ((W ^ βt : ℕ) : ℝ) * (M * (p * steane.levelRatio 1 p ^ (2 ^ ℓ - 1)) +
        (105 * (41 * p)) ^ (2 ^ ℓ) / 105)
      ≤ ((W ^ βt : ℕ) : ℝ) * (M * (1 / 2 : ℝ) ^ (2 ^ ℓ - 1) + (1 / 2 : ℝ) ^ (2 ^ ℓ - 1)) := by
        gcongr
    _ = (M + 1) * (((W ^ βt : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 ^ ℓ - 1)) := by ring
    _ ≤ (M + 1) * (1 / W) := by gcongr
    _ = (M + 1) / W := by ring

/-- `2 ((βt + 1) ⌈log₂ W⌉ + 1) ≤ 4 (βt + 1) (⌊log₂ W⌋ + 1)`. -/
theorem two_mul_clog_add_one_le (βt W : ℕ) :
    2 * ((βt + 1) * Nat.clog 2 W + 1) ≤ 4 * (βt + 1) * (Nat.log 2 W + 1) := by
  have hc : Nat.clog 2 W ≤ Nat.log 2 W + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two W).le
  nlinarith

/-- **The slot level is eventually admissible** (Gottesman `arXiv:1310.2984v3`, Section 7,
eqs. (34) and (39): polylogarithmic quantities are `o(W)`). For constants `K₀ βt` and `δ > 0`,
eventually in `W`, every `N ≤ K₀ (⌊log₂ W⌋ + 1)²` has `(m + m² + 1) / W ≤ δ` with
`m = 2 N + 15 ^ r` and `r = towerLevel βt W`. -/
theorem eventually_slotFailBound_le (K₀ βt : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, ∀ N ≤ K₀ * (Nat.log 2 W + 1) ^ 2,
      (((2 * N + 15 ^ towerLevel βt W) + (2 * N + 15 ^ towerLevel βt W) ^ 2 + 1 : ℕ) : ℝ) / W
        ≤ δ := by
  set C₁ := 2 * K₀ + (4 * (βt + 1)) ^ 4 + 1 with hC₁
  filter_upwards [SingleShotCSS.eventually_mul_log_pow_le (3 * C₁ ^ 2) 8 hδ,
    eventually_ge_atTop 1] with W hW hW1 N hN
  set L := Nat.log 2 W
  have hs : 15 ^ towerLevel βt W ≤ (4 * (βt + 1)) ^ 4 * (L + 1) ^ 4 := by
    calc 15 ^ towerLevel βt W ≤ (2 ^ towerLevel βt W) ^ 4 := fifteen_pow_le _
      _ ≤ (4 * (βt + 1) * (L + 1)) ^ 4 :=
        Nat.pow_le_pow_left ((two_pow_towerLevel_le βt W).trans (two_mul_clog_add_one_le βt W)) 4
      _ = _ := mul_pow _ _ _
  have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  have hL1 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hC : C₁ * (L + 1) ^ 4 =
      2 * K₀ * (L + 1) ^ 4 + (4 * (βt + 1)) ^ 4 * (L + 1) ^ 4 + (L + 1) ^ 4 := by
    rw [hC₁]
    ring
  have h2N : 2 * N ≤ 2 * K₀ * (L + 1) ^ 4 := by nlinarith
  set m := 2 * N + 15 ^ towerLevel βt W with hm_def
  have hm : m ≤ C₁ * (L + 1) ^ 4 := by
    rw [hC, hm_def]
    linarith
  have hA : 1 ≤ C₁ * (L + 1) ^ 4 := by
    rw [hC]
    linarith
  have hnat : m + m ^ 2 + 1 ≤ 3 * C₁ ^ 2 * (L + 1) ^ 8 := by
    have h8 : (C₁ * (L + 1) ^ 4) ^ 2 = C₁ ^ 2 * (L + 1) ^ 8 := by ring
    nlinarith
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW1
  rw [div_le_iff₀ hW']
  calc (((m + m ^ 2 + 1 : ℕ)) : ℝ) ≤ ((3 * C₁ ^ 2 * (L + 1) ^ 8 : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = ((3 * C₁ ^ 2 : ℕ) : ℝ) * ((L : ℝ) + 1) ^ 8 := by push_cast; ring
    _ ≤ δ * W := hW

/-- **The size of a slot fits the tower budget of exponent `e ≥ 21`**. With
`m = 2 N + 15 ^ r`, `r = towerLevel βt W` and `X = 2 ((βt + 1) ⌈log₂ W⌉ + 1)`,
`(2 m + m²) X ^ 9 + (2 · 15 ^ r + 3) ≤ towerBudget e N βt W = 16 (N + 1)² X ^ (e - 4)`: from
`15 ^ r ≤ (2 ^ r) ^ 4 ≤ X ^ 4`, the left side is at most `16 (N + 1)² X ^ 17`. -/
theorem slotSize_le_towerBudget (N βt W : ℕ) {e : ℕ} (he : 21 ≤ e) :
    (2 * (2 * N + 15 ^ towerLevel βt W) + (2 * N + 15 ^ towerLevel βt W) ^ 2) *
        (2 * ((βt + 1) * Nat.clog 2 W + 1)) ^ 9 + (2 * 15 ^ towerLevel βt W + 3) ≤
      towerBudget e N βt W := by
  refine le_trans ?_ (towerBudget_mono he N βt W)
  rw [towerBudget, show 21 - 4 = 17 from rfl]
  set X := 2 * ((βt + 1) * Nat.clog 2 W + 1)
  set s := 15 ^ towerLevel βt W
  have hX : 1 ≤ X := by omega
  have hs : s ≤ X ^ 4 :=
    (fifteen_pow_le _).trans (Nat.pow_le_pow_left (two_pow_towerLevel_le βt W) 4)
  have h4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  have h9 : 1 ≤ X ^ 9 := Nat.one_le_pow _ _ hX
  have hm : 2 * N + s ≤ 2 * (N + 1) * X ^ 4 := by nlinarith
  have hm2 : 2 * (2 * N + s) + (2 * N + s) ^ 2 ≤ 8 * (N + 1) ^ 2 * X ^ 8 := by
    have hsq : (2 * N + s) ^ 2 ≤ (2 * (N + 1) * X ^ 4) ^ 2 := Nat.pow_le_pow_left hm 2
    have hN1 : 1 ≤ N + 1 := by omega
    have : 2 * (N + 1) * X ^ 4 ≤ 2 * (N + 1) ^ 2 * X ^ 8 := by
      have h48 : X ^ 4 ≤ X ^ 8 := Nat.pow_le_pow_right hX (by norm_num)
      have hNN : N + 1 ≤ (N + 1) ^ 2 := by nlinarith
      gcongr
    have heq : (2 * (N + 1) * X ^ 4) ^ 2 = 4 * (N + 1) ^ 2 * X ^ 8 := by ring
    nlinarith
  have hrest : 2 * s + 3 ≤ 8 * (N + 1) ^ 2 * X ^ 17 := by
    have h417 : X ^ 4 ≤ X ^ 17 := Nat.pow_le_pow_right hX (by norm_num)
    have h1 : 1 ≤ X ^ 17 := Nat.one_le_pow _ _ hX
    have hN : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  calc (2 * (2 * N + s) + (2 * N + s) ^ 2) * X ^ 9 + (2 * s + 3)
      ≤ 8 * (N + 1) ^ 2 * X ^ 8 * X ^ 9 + 8 * (N + 1) ^ 2 * X ^ 17 := by gcongr
    _ = 16 * (N + 1) ^ 2 * X ^ 17 := by ring

/-- **The slot tower with the concatenated 15-bit code fits the tower budget** (Gottesman
`arXiv:1310.2984v3`, Section 6, l.441–449, and Section 7, l.573). At the level
`r = towerLevel βt W`, with the slots of the concatenated 15-bit code on which the `π/8` gate is
transversal at the same level `r`, the slot tower of a CSS code on the qubits `Q` has at most
`towerBudget e |Q| βt W` qubits plus locations for every exponent `e ≥ 21`
(`card_slotMagicPT_le`, `card_rm15Slot_pow`, `slotSize_le_towerBudget`). -/
theorem card_slotMagicPT_rm15_le {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)
    (q : cssLogPiv C) (βt W : ℕ) {e : ℕ} (he : 21 ≤ e) :
    Fintype.card
        (slotMagicPT C q (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)).out.circ.Q +
      Fintype.card
        (slotMagicPT C q (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)).out.circ.Loc ≤
      towerBudget e (Fintype.card Q) βt W := by
  refine (card_slotMagicPT_le C q _ βt W).trans ?_
  rw [card_rm15Slot_pow]
  exact slotSize_le_towerBudget _ βt W he

end FTQCLean.Tower

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.Count
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.SlotMagicTower
import FTQCLean.FT.Tower.Codes.Steane.WaitTower
import FTQCLean.FT.Tower.Magic.SlotCodeRM15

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

## Main definitions

* `FTQCLean.Tower.slotThreshold`: the threshold `1 / (2 · 105 · slotPadConst (steaneBadConst + 1))`
  of the slot code at the tower level, the rate of the core of a slot tower being `slotPadConst`
  times the rate of the slot tower.

## Main statements

* `FTQCLean.Tower.slotFailBound_le_of_le_half`: for `x ≤ 1`, `0 ≤ r ≤ 1/2` and
  `0 ≤ q ≤ 1/2`, the failure bound `M x r ^ (2 ^ ℓ - 1) + q ^ (2 ^ ℓ) / 105` of a slot at the
  level `ℓ = towerLevel βt W`, times `W ^ βt`, is at most `(M + 1) / W`.
* `FTQCLean.Tower.slotFailBound_le_of_scale`: on blocks of `N ≤ K₀ (⌊log₂ V⌋ + 1)²` qubits,
  `((m + 1) (m + m²) + 1) / V ≤ ε / 4` at every scale `V` of a count `W` with
  `SingleShotCSS.Scale c e ε V W` for `c`, `e` large, with `m = 2 N + 15 ^ r`,
  `r = towerLevel βt V`.
* `FTQCLean.Tower.slotSize_le_towerBudget`: the size bound
  `towerBaseSize m (2 ((βt + 1) ⌈log₂ W⌉ + 1)) ^ towerGrowthLog + 2 · 15 ^ r + 3 + 4 N` with
  `m = 2 N + 15 ^ r` is at most the tower budget of every exponent `e ≥ slotBudgetExp`.
* `FTQCLean.Tower.card_slotMagicPT_rm15_le`, `FTQCLean.Tower.depth_slotMagicPT_rm15_le`: the slot
  tower with the concatenated 15-bit code at the level `towerLevel βt W` fits the tower budget of
  every exponent `e ≥ slotBudgetExp`, and so does the depth of its schedule.

The exponent: `15 ^ r ≤ (2 ^ r) ^ 4 ≤ X ^ 4` with `X = 2 ((βt + 1) ⌈log₂ W⌉ + 1)`, so the
cubic base `(m + 1) ³` is at most `8 (N + 1) ³ X ^ 12` and the size is
`O((N + 1) ³ X ^ (towerGrowthLog + 12))`. The tower budget `16 (N + 1) ³ X ^ (e - 6)` charges
the factor `(N + 1) ³` separately, so it dominates the size bound uniformly in `N` from
`e = slotBudgetExp`.
-/

namespace FTQCLean.Tower

open Steane SingleShotSpace

/-- `15 ^ r ≤ (2 ^ r) ^ 4`. -/
theorem fifteen_pow_le (r : ℕ) : 15 ^ r ≤ (2 ^ r) ^ 4 := by
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) r

/-- **The threshold of the slot code at the tower level**,
`1 / (2 · 105 · slotPadConst (steaneBadConst + 1))`: below it the rate
`(steaneBadConst + 1) k p` of the gadget of the slots in the core of a slot tower, with
`k = slotPadConst`, times the constant `105` of the concatenated 15-bit code, is at most `1/2`
(`slotRate_le_half`). -/
noncomputable def slotThreshold : ℝ :=
  1 / (2 * 105 * slotPadConst * ((steaneBadConst + 1 : ℕ) : ℝ))

theorem slotThreshold_pos : 0 < slotThreshold := by
  rw [slotThreshold]
  have := slotPadConst_pos
  positivity

/-- Below `slotThreshold`, `105 (steaneBadConst + 1) k p ≤ 1/2` with `k = slotPadConst`: the rate
of the gadget of the slots at the rate `k p` of the core of a slot tower. -/
theorem slotRate_le_half {p : ℝ} (hp : p ≤ slotThreshold) :
    105 * (((steaneBadConst + 1 : ℕ) : ℝ) * (slotPadConst * p)) ≤ 1 / 2 := by
  have hk : (0 : ℝ) < slotPadConst := Nat.cast_pos.2 slotPadConst_pos
  have hb : (0 : ℝ) < ((steaneBadConst + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  rw [slotThreshold, le_div_iff₀ (by positivity)] at hp
  nlinarith

/-- **The failure bound of a slot at the tower level** (Gottesman `arXiv:1310.2984v3`, Section 7,
line 573). For `x ≤ 1`, a contraction ratio `0 ≤ r ≤ 1/2` and `0 ≤ q ≤ 1/2`, at the level
`ℓ = towerLevel βt W`, for `W ≥ 1` and every `M`,
`W ^ βt (M x r ^ (2 ^ ℓ - 1) + q ^ (2 ^ ℓ) / 105) ≤ (M + 1) / W`. -/
theorem slotFailBound_le_of_le_half {βt W : ℕ} (hW : 1 ≤ W) {x r q : ℝ} (hx : x ≤ 1)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (M : ℕ) :
    ((W ^ βt : ℕ) : ℝ) * (M * (x * r ^ (2 ^ towerLevel βt W - 1)) +
      q ^ (2 ^ towerLevel βt W) / 105) ≤ (M + 1) / W := by
  set ℓ := towerLevel βt W
  have h1 : x * r ^ (2 ^ ℓ - 1) ≤ (1 / 2 : ℝ) ^ (2 ^ ℓ - 1) := by
    calc x * r ^ (2 ^ ℓ - 1) ≤ 1 * (1 / 2 : ℝ) ^ (2 ^ ℓ - 1) := by gcongr
      _ = _ := one_mul _
  have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have h2 : q ^ (2 ^ ℓ) / 105 ≤ (1 / 2 : ℝ) ^ (2 ^ ℓ - 1) := by
    have hle : q ^ (2 ^ ℓ) ≤ (1 / 2 : ℝ) ^ (2 ^ ℓ) := by gcongr
    have hsplit : (1 / 2 : ℝ) ^ (2 ^ ℓ) = (1 / 2) ^ (2 ^ ℓ - 1) * (1 / 2) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    have hh : (0 : ℝ) ≤ (1 / 2) ^ (2 ^ ℓ - 1) := by positivity
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hWβ : (0 : ℝ) ≤ ((W ^ βt : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlev := pow_mul_half_pow_towerLevel_le βt hW
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  calc ((W ^ βt : ℕ) : ℝ) * (M * (x * r ^ (2 ^ ℓ - 1)) + q ^ (2 ^ ℓ) / 105)
      ≤ ((W ^ βt : ℕ) : ℝ) * (M * (1 / 2 : ℝ) ^ (2 ^ ℓ - 1) + (1 / 2 : ℝ) ^ (2 ^ ℓ - 1)) := by
        gcongr
    _ = (M + 1) * (((W ^ βt : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 ^ ℓ - 1)) := by ring
    _ ≤ (M + 1) * (1 / W) := by gcongr
    _ = (M + 1) / W := by ring

/-- **The slot level is admissible at every scale** (Gottesman `arXiv:1310.2984v3`, Section 7,
eqs. (34) and (39): polylogarithmic quantities are `o(W)`; eq. (choosei): the scale is large
against `1 / ε`). For constants `K₀ βt`, every scale `V` of a count `W` with `Scale c e ε V W`,
`c ≥ 20 (2 K₀ + (4 (βt + 1)) ^ 4 + 1) ^ 3` and `e ≥ 12`, every `N ≤ K₀ (⌊log₂ V⌋ + 1)²` has
`((m + 1) (m + m²) + 1) / V ≤ ε / 4` with `m = 2 N + 15 ^ r` and `r = towerLevel βt V`. -/
theorem slotFailBound_le_of_scale {K₀ βt c e V W : ℕ} {ε : ℝ} (h : SingleShotCSS.Scale c e ε V W)
    (hc : 20 * (2 * K₀ + (4 * (βt + 1)) ^ 4 + 1) ^ 3 ≤ c) (he : 12 ≤ e) :
    ∀ N ≤ K₀ * (Nat.log 2 V + 1) ^ 2,
      ((((2 * N + 15 ^ towerLevel βt V) + 1) *
          ((2 * N + 15 ^ towerLevel βt V) + (2 * N + 15 ^ towerLevel βt V) ^ 2) + 1 : ℕ) : ℝ) /
        V ≤ ε / 4 := by
  intro N hN
  set C₁ := 2 * K₀ + (4 * (βt + 1)) ^ 4 + 1 with hC₁
  have hV1 : 1 ≤ V := (h.one_le (lt_of_lt_of_le (by positivity) hc)).trans h.le
  set L := Nat.log 2 V
  have hs : 15 ^ towerLevel βt V ≤ (4 * (βt + 1)) ^ 4 * (L + 1) ^ 4 := by
    calc 15 ^ towerLevel βt V ≤ (2 ^ towerLevel βt V) ^ 4 := fifteen_pow_le _
      _ ≤ (4 * (βt + 1) * (L + 1)) ^ 4 :=
        Nat.pow_le_pow_left ((two_pow_towerLevel_le βt V).trans (two_mul_clog_add_one_le βt V)) 4
      _ = _ := mul_pow _ _ _
  have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
  have hL1 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hC : C₁ * (L + 1) ^ 4 =
      2 * K₀ * (L + 1) ^ 4 + (4 * (βt + 1)) ^ 4 * (L + 1) ^ 4 + (L + 1) ^ 4 := by
    rw [hC₁]
    ring
  have h2N : 2 * N ≤ 2 * K₀ * (L + 1) ^ 4 := by nlinarith
  set m := 2 * N + 15 ^ towerLevel βt V with hm_def
  have hm : m ≤ C₁ * (L + 1) ^ 4 := by
    rw [hC, hm_def]
    linarith
  have hA : 1 ≤ C₁ * (L + 1) ^ 4 := by
    rw [hC]
    linarith
  have key : ∀ a : ℕ, m ≤ a → 1 ≤ a → (m + 1) * (m + m ^ 2) + 1 ≤ 5 * a ^ 3 := by
    intro a hm hA
    have hm1 : m + 1 ≤ 2 * a := by omega
    have hm2 : m + m ^ 2 ≤ 2 * a ^ 2 := by nlinarith
    have hprod : (m + 1) * (m + m ^ 2) ≤ 4 * a ^ 3 := by
      calc (m + 1) * (m + m ^ 2) ≤ (2 * a) * (2 * a ^ 2) := Nat.mul_le_mul hm1 hm2
        _ = 4 * a ^ 3 := by ring
    have ha3 : 1 ≤ a ^ 3 := Nat.one_le_pow _ _ hA
    omega
  have hnat : (m + 1) * (m + m ^ 2) + 1 ≤ 5 * C₁ ^ 3 * (L + 1) ^ 12 :=
    (key _ hm hA).trans_eq (by ring)
  have hscale := h.le_scale (C := ((5 * C₁ ^ 3 : ℕ) : ℝ)) (δ := 1 / 4) he (by norm_num) hc
    (by push_cast; ring_nf; exact le_rfl)
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV1
  rw [div_le_iff₀ hV']
  calc (((m + 1) * (m + m ^ 2) + 1 : ℕ) : ℝ) ≤ ((5 * C₁ ^ 3 * (L + 1) ^ 12 : ℕ) : ℝ) := by
        exact_mod_cast hnat
    _ = ((5 * C₁ ^ 3 : ℕ) : ℝ) * ((L : ℝ) + 1) ^ 12 := by push_cast; ring
    _ ≤ 1 / 4 * (ε * V) := hscale
    _ = ε / 4 * V := by ring

/-- **The size of a slot fits the tower budget of exponent `e ≥ slotBudgetExp`**. With
`m = 2 N + 15 ^ r`, `r = towerLevel βt W` and `X = 2 ((βt + 1) ⌈log₂ W⌉ + 1)`,
`towerBaseSize m X ^ towerGrowthLog + (2 · 15 ^ r + 3) + 4 N ≤ towerBudget e N βt W
= 16 (N + 1)³ X ^ (e - 6)`: from `15 ^ r ≤ (2 ^ r) ^ 4 ≤ X ^ 4`, the tower is at most
`8 (N + 1)³ X ^ (towerGrowthLog + 12)` (`slotBudget_le`), and the slot measurements and the waits
of the pair qubits fit in as much again (`slotBudget_tail_le`). -/
theorem slotSize_le_towerBudget (N βt W : ℕ) {e : ℕ} (he : slotBudgetExp ≤ e) :
    towerBaseSize (2 * N + 15 ^ towerLevel βt W) *
        (2 * ((βt + 1) * Nat.clog 2 W + 1)) ^ towerGrowthLog + (2 * 15 ^ towerLevel βt W + 3) +
      4 * N ≤ towerBudget e N βt W := by
  refine le_trans ?_ (towerBudget_mono he N βt W)
  rw [towerBudget, towerBaseSize_eq]
  set X := 2 * ((βt + 1) * Nat.clog 2 W + 1)
  set s := 15 ^ towerLevel βt W
  have hX : 1 ≤ X := by omega
  have hs : s ≤ X ^ 4 :=
    (fifteen_pow_le _).trans (Nat.pow_le_pow_left (two_pow_towerLevel_le βt W) 4)
  have hg := towerGrowthLog_add_eighteen_le_slotBudgetExp
  rw [towerGrowthLog] at hg ⊢
  have h := slotBudget_tail_le (N := N) (slotBudget_le hs hX le_rfl le_rfl) hs hX
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by omega)))

/-- **The slot tower with the concatenated 15-bit code fits the tower budget** (Gottesman
`arXiv:1310.2984v3`, Section 6, l.441–449, Section 7, l.573, and l.95). At the level
`r = towerLevel βt W`, with the slots of the concatenated 15-bit code on which the `π/8` gate is
transversal at the same level `r`, the slot tower of a CSS code on the qubits `Q`, waits of the
pair qubits included, has at most `towerBudget e |Q| βt W` qubits plus locations for every
exponent `e ≥ slotBudgetExp` (`card_slotMagicPT_le`, `card_rm15Slot_pow`,
`slotSize_le_towerBudget`). -/
theorem card_slotMagicPT_rm15_le {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)
    (q : cssLogPiv C) (βt W : ℕ) {e : ℕ} (he : slotBudgetExp ≤ e) :
    Fintype.card
        (slotMagicPT C q (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)).out.circ.Q +
      Fintype.card
        (slotMagicPT C q (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)).out.circ.Loc ≤
      towerBudget e (Fintype.card Q) βt W := by
  refine (card_slotMagicPT_le C q _ βt W).trans ?_
  rw [card_rm15Slot_pow]
  exact slotSize_le_towerBudget _ βt W he

/-- **The schedule of the slot tower with the concatenated 15-bit code has depth within the tower
budget**: at the level `r = towerLevel βt W` its schedule, wait complete for the pair qubits, has
depth `d + 2` with `d ≤ 327 ^ r (m + m² + 1)` the depth of the schedule of the Steane tower on
`m = 2 |Q| + 15 ^ r` qubits (`depth_slotMagicPT`, `Steane.depth_towerSched_le`), at most
`towerBudget e |Q| βt W` for every exponent `e ≥ slotBudgetExp` (`slotDepth_le`,
`slotDepth_add_two_le_budget`). -/
theorem depth_slotMagicPT_rm15_le {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)
    (q : cssLogPiv C) (βt W : ℕ) {e : ℕ} (he : slotBudgetExp ≤ e) :
    (slotMagicPT C q (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)).sched.depth ≤
      towerBudget e (Fintype.card Q) βt W := by
  refine le_trans ?_ (towerBudget_mono he _ βt W)
  rw [depth_slotMagicPT, towerBudget]
  set X := 2 * ((βt + 1) * Nat.clog 2 W + 1)
  have hX : 1 ≤ X := by omega
  have hs : 15 ^ towerLevel βt W ≤ X ^ 4 :=
    (fifteen_pow_le _).trans (Nat.pow_le_pow_left (two_pow_towerLevel_le βt W) 4)
  have hl := card_cssState_loc_le (slotChoiCode (bellXCode C) (pairLogZ C q)
    (rm15Slot.pow (towerLevel βt W)))
  rw [Fintype.card_sum, Fintype.card_sum, ← two_mul, card_rm15Slot_pow] at hl
  have hk : 327 ^ towerLevel βt W ≤ X ^ 9 :=
    (waitDepthGrowth_pow_le _).trans (Nat.pow_le_pow_left (two_pow_towerLevel_le βt W) 9)
  have h := slotDepth_add_two_le_budget (slotDepth_le hs hX hl hk) hX
  have hg := towerGrowthLog_add_eighteen_le_slotBudgetExp
  rw [towerGrowthLog] at hg
  exact le_trans (Nat.add_le_add_right (Steane.depth_towerSched_le _ _) 2)
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by omega))))

end FTQCLean.Tower

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.GenericThreshold
import FTQCLean.FT.Threshold.SpaceTimeOverhead

/-!
# Size and depth overheads of concatenation with a code correcting `t` errors

Aliferis, Gottesman and Preskill (quant-ph/0504218v3, §9, Theorem 4): for gadgets based on a code
that corrects `t` errors, whose extended rectangles have at most `A` locations, whose rectangles
have at most `B` locations and depth at most `D`, the threshold is at least
`p_th = A.choose (t + 1) ^ (-1 / t)`, and below it a circuit with `T` locations is simulated to
accuracy `ε` with size overhead `O((log (T / ε)) ^ (log B / log (t + 1)))` and depth overhead
`O((log (T / ε)) ^ (log D / log (t + 1)))`.

The statements are about any tower `N k` of noisy circuits whose consecutive levels are related by
`LevelReduces` with rate `c * q ^ (t + 1)`, or by a `LevelReduction` whose malignant sets are sets
of `t + 1` locations of extended rectangles. For `t = 1` they are the bounds of
`CircuitLayout.exists_level_statDist_le_and_overheads_le`.

## Main statements

* `statDist_le_of_pow_ge`: accuracy `ε` at every level `l` with
  `(t + 1) ^ l ≥ log (T p_th / ε) / log (p_th / p)`.
* `exists_level_statDist_le_and_card_le_rpow`: accuracy `ε` with polylogarithmic size overhead.
* `CircuitLayout.exists_level_statDist_le_and_overheads_le_of_exRecs`: **AGP Theorem 4**, with the
  size, qubit and depth overheads.

Source: P. Aliferis, D. Gottesman, J. Preskill, quant-ph/0504218v3, §9, Theorem 4;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Theorem 10.4,
Section 14.7.1 (eqs. (14.58)–(14.60), p. 272).
-/

open Finset

section Tower

variable {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)] {Out : Type*} [Fintype Out]
  {I : Type*} [Fintype I] {c : ℝ} {t : ℕ}

/-- **The number of levels** (Gottesman, eq. (14.58), for a code correcting `t` errors): below the
threshold, `0 < p < p_th = c ^ (-1 / t)`, the accuracy `ε > 0` is reached at every level `l` with
`(t + 1) ^ l ≥ log (T p_th / ε) / log (p_th / p)`, `T` the number of locations of the original
circuit. -/
theorem statDist_le_of_pow_ge [Fintype (Loc 0)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (hc : 0 < c) (ht : t ≠ 0) {p : ℝ} (hp : 0 < p) (hpp : p < thresholdRate c t)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    {ε : ℝ} (hε : 0 < ε) {l : ℕ}
    (hl : Real.log (Fintype.card (Loc 0) * thresholdRate c t / ε) /
      Real.log (thresholdRate c t / p) ≤ ((t + 1) ^ l : ℕ))
    (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ p) : statDist ν.out (N 0).ideal ≤ ε := by
  refine (statDist_le_thresholdRate_pow N hc ht hp.le hpp.le hred l ν hν).trans ?_
  set pth := thresholdRate c t with hpth_def
  have hpth : 0 < pth := thresholdRate_pos hc
  rcases Nat.eq_zero_or_pos (Fintype.card (Loc 0)) with hT | hT
  · simp [hT, hε.le]
  have hT' : (0 : ℝ) < Fintype.card (Loc 0) := Nat.cast_pos.mpr hT
  have hx0 : 0 < p / pth := div_pos hp hpth
  have hx1 : p / pth < 1 := (div_lt_one hpth).mpr hpp
  have hδ : 0 < ε / (Fintype.card (Loc 0) * pth) := div_pos hε (mul_pos hT' hpth)
  have hlog : Real.log (ε / (Fintype.card (Loc 0) * pth)) / Real.log (p / pth) =
      Real.log (Fintype.card (Loc 0) * pth / ε) / Real.log (pth / p) := by
    rw [← neg_div_neg_eq, ← Real.log_inv, ← Real.log_inv, inv_div, inv_div]
  have hpow : (p / pth) ^ ((t + 1) ^ l) ≤ ε / (Fintype.card (Loc 0) * pth) :=
    pow_le_of_log_div_log_le hx0 hx1 hδ (by rw [hlog]; exact hl)
  calc (Fintype.card (Loc 0) : ℝ) * (pth * (p / pth) ^ ((t + 1) ^ l))
      ≤ Fintype.card (Loc 0) * (pth * (ε / (Fintype.card (Loc 0) * pth))) := by gcongr
    _ = ε := by field_simp

/-- **The level `⌈log_{t+1} x⌉` is accurate** (Gottesman, Theorem 14.7, eq. (14.58)), for every
`x ≥ 1` that is at least `log (T p_th / ε) / log (p_th / p)`. -/
theorem statDist_le_at_natCeil_logb [Fintype (Loc 0)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (hc : 0 < c) (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p) (hpp : p < thresholdRate c t)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx1 : 1 ≤ x)
    (hx : Real.log (Fintype.card (Loc 0) * thresholdRate c t / ε) /
      Real.log (thresholdRate c t / p) ≤ x)
    (ν : AdvNoise (N ⌈Real.logb (t + 1) x⌉₊) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (N 0).ideal ≤ ε := by
  have hb : (1 : ℝ) < t + 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  refine statDist_le_of_pow_ge N hc (by omega) hp hpp hred hε (hx.trans ?_) ν hν
  calc x = ((t : ℝ) + 1) ^ Real.logb (t + 1) x :=
        (Real.rpow_logb (by linarith) hb.ne' (by linarith)).symm
    _ ≤ ((t : ℝ) + 1) ^ ((⌈Real.logb (t + 1) x⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)
    _ = (((t + 1) ^ ⌈Real.logb (t + 1) x⌉₊ : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; ring

/-- The `⌈log_{t+1} x⌉` levels of a tower with per-level factor `B ≥ 1` multiply by at most
`B * x ^ (log B / log (t + 1))` (Gottesman, eq. (14.60)). -/
theorem le_mul_rpow_of_le_pow_natCeil_logb (ht : 1 ≤ t) {B : ℕ} (hB : 1 ≤ B) {x : ℝ}
    (hx : 1 ≤ x) {n m : ℕ} (h : n ≤ B ^ ⌈Real.logb (t + 1) x⌉₊ * m) :
    (n : ℝ) ≤ B * x ^ Real.logb (t + 1) B * m := by
  have hb : (1 : ℝ) < t + 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have h1 : (n : ℝ) ≤ (B : ℝ) ^ ⌈Real.logb (t + 1) x⌉₊ * m := by exact_mod_cast h
  exact h1.trans (mul_le_mul_of_nonneg_right
    (pow_natCeil_logb_le hb (by exact_mod_cast hB) hx) (Nat.cast_nonneg _))

/-- **Accuracy `ε` with polylogarithmic size overhead** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §9, Theorem 4, without the depth). Let every level of a tower reduce the rate
`q ≤ p` to `c q ^ (t + 1)`, with `t ≥ 1` and `0 < p < p_th = c ^ (-1 / t)`, and multiply the number
of locations by at most `B ≥ 1`. Then for every `ε > 0` some level is within `ε` of the ideal
outcome distribution under every noise of rate `p`, and has at most `B x ^ (log B / log (t + 1))`
times the `T` locations of the original circuit, where
`x = max 1 (log (T p_th / ε) / log (p_th / p))`. -/
theorem exists_level_statDist_le_and_card_le_rpow [∀ k, Fintype (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (hc : 0 < c) (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p)
    (hpp : p < thresholdRate c t)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ B * Fintype.card (Loc k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ p) → statDist ν.out (N 0).ideal ≤ ε) ∧
      (Fintype.card (Loc l) : ℝ) ≤ B *
        max 1 (Real.log (Fintype.card (Loc 0) * thresholdRate c t / ε) /
          Real.log (thresholdRate c t / p)) ^ Real.logb (t + 1) B * Fintype.card (Loc 0) :=
  ⟨_, fun ν hν => statDist_le_at_natCeil_logb N hc ht hp hpp hred hε (le_max_left _ _)
      (le_max_right _ _) ν hν,
    le_mul_rpow_of_le_pow_natCeil_logb ht hB1 (le_max_left _ _) (card_loc_le_pow_mul hB _)⟩

/-- **AGP Theorem 4 for towers of extended rectangles** (quant-ph/0504218v3, §9): threshold and
size overhead. Every level is a `LevelReduction` whose malignant sets are sets of `t + 1`
locations of extended rectangles of at most `A` locations, and multiplies the number of locations
by at most `B`. -/
theorem exists_level_statDist_le_and_card_le_of_exRecs [∀ k, Fintype (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (R : ∀ k, LevelReduction (N (k + 1)) (N k)) {A : ℕ}
    (ht : 1 ≤ t) (hAt : t + 1 ≤ A) (E : ∀ k, Loc k → Finset (Loc (k + 1)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard (t + 1)) (hA : ∀ k L, #(E k L) ≤ A)
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ B * Fintype.card (Loc k))
    {p : ℝ} (hp : 0 < p) (hpp : p < thresholdRate (A.choose (t + 1)) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ p) → statDist ν.out (N 0).ideal ≤ ε) ∧
      (Fintype.card (Loc l) : ℝ) ≤ B *
        max 1 (Real.log (Fintype.card (Loc 0) * thresholdRate (A.choose (t + 1)) t / ε) /
          Real.log (thresholdRate (A.choose (t + 1)) t / p)) ^ Real.logb (t + 1) B *
            Fintype.card (Loc 0) :=
  exists_level_statDist_le_and_card_le_rpow N (by exact_mod_cast Nat.choose_pos hAt) ht hp hpp
    (fun k _ hq _ => (R k).levelReduces_choose (E k) (hE k) (hA k) hq) hB1 hB hε

end Tower

namespace CircuitLayout

variable {Loc : ℕ → Type*} [∀ k, Fintype (Loc k)] [∀ k, DecidableEq (Loc k)] {Q : ℕ → Type*}
  [∀ k, DecidableEq (Q k)] (S : ∀ k, CircuitLayout (Loc k) (Q k)) {Out : Type*} [Fintype Out]
  {I : Type*} [Fintype I] {t : ℕ}

/-- **Aliferis–Gottesman–Preskill, Theorem 4** (quant-ph/0504218v3, §9), with the three overheads
of Gottesman's Definition 10.6. Every level of the tower is a `LevelReduction` whose malignant sets
are sets of `t + 1` locations of extended rectangles of at most `A` locations, multiplies the
number of locations by at most `B`, and is a simulation of layouts with qubit expansion `W` and
time dilation `D`. Then every rate `0 < p < p_th = A.choose (t + 1) ^ (-1 / t)` admits, for every
`ε > 0`, a level within `ε` of the ideal outcome distribution whose size, number of qubits and
depth are at most `B x ^ (log B / log (t + 1))`, `W x ^ (log W / log (t + 1))` and
`D x ^ (log D / log (t + 1))` times those of the original circuit, where
`x = max 1 (log (T p_th / ε) / log (p_th / p))`. -/
theorem exists_level_statDist_le_and_overheads_le_of_exRecs (N : ∀ k, NoisyCircuit (Loc k) Out)
    (R : ∀ k, LevelReduction (N (k + 1)) (N k)) {A : ℕ} (ht : 1 ≤ t) (hAt : t + 1 ≤ A)
    (E : ∀ k, Loc k → Finset (Loc (k + 1)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard (t + 1)) (hA : ∀ k L, #(E k L) ≤ A)
    {B W D : ℕ} (hB1 : 1 ≤ B) (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ B * Fintype.card (Loc k))
    (hW : 1 ≤ W) (hD : 1 ≤ D) (σ : ∀ k, Sim (S (k + 1)) (S k) W D) {p : ℝ} (hp : 0 < p)
    (hpp : p < thresholdRate (A.choose (t + 1)) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ p) → statDist ν.out (N 0).ideal ≤ ε) ∧
      let x := max 1 (Real.log (Fintype.card (Loc 0) * thresholdRate (A.choose (t + 1)) t / ε) /
        Real.log (thresholdRate (A.choose (t + 1)) t / p))
      (Fintype.card (Loc l) : ℝ) ≤ B * x ^ Real.logb (t + 1) B * Fintype.card (Loc 0) ∧
      ((S l).qubitCount : ℝ) ≤ W * x ^ Real.logb (t + 1) W * (S 0).qubitCount ∧
      ((S l).depth : ℝ) ≤ D * x ^ Real.logb (t + 1) D * (S 0).depth :=
  ⟨_, fun ν hν => statDist_le_at_natCeil_logb N (by exact_mod_cast Nat.choose_pos hAt) ht hp hpp
      (fun k _ hq _ => (R k).levelReduces_choose (E k) (hE k) (hA k) hq) hε (le_max_left _ _)
      (le_max_right _ _) ν hν,
    le_mul_rpow_of_le_pow_natCeil_logb ht hB1 (le_max_left _ _) (card_loc_le_pow_mul hB _),
    le_mul_rpow_of_le_pow_natCeil_logb ht hW (le_max_left _ _) (qubitCount_le_pow_mul S σ _),
    le_mul_rpow_of_le_pow_natCeil_logb ht hD (le_max_left _ _) (depth_le_pow_mul S σ _)⟩

end CircuitLayout

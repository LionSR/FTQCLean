/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.VotePauli
import Mathlib.Data.Nat.Log

/-!
# Trading time resolution for toric memory size

Choose a number `b ≥ 1` of certified bits of suppression per two sites.
A vote of `B` rounds works when `20 B δ² ≥ 73 + 7 b` and
`1156 B p 2^b ≤ 1`. This check needs no large powers of real readout
probabilities. An integer search over side lengths then returns the
smallest side certified for *both* sectors by this bound.

There is also a closed-form upper bound. For `k` target bits and `M`
windows, write `s = k + ⌈log₂ M⌉`. The leading side cost is `2s/b`
with a logarithmic correction in `s`. The data qubit count is twice
the square of the side. This counts the phenomenological memory.
-/

open Finset IsLocalStochastic

namespace Toric.Spacetime.Vote

variable {L T B M b k : ℕ} {p q : ℝ}

/-- Arithmetic conditions on the vote length and targeted suppression. -/
def Supports (B b : ℕ) (p q : ℝ) : Prop :=
  1 ≤ B ∧ 1 ≤ b ∧ 73 + 7 * (b : ℝ) ≤ 20 * B * (1 / 2 - q) ^ 2 ∧
  1156 * (B : ℝ) * p * 2 ^ b ≤ 1

private theorem exp_step : 2 ≤ Real.exp (7 / 10) := by
  refine (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos _).le
    (by decide : (10 : ℕ) ≠ 0)).mp ?_
  rw [← Real.exp_natCast_mul, show ((10 : ℕ) : ℝ) * (7 / 10) = ((7 : ℕ) : ℝ) * 1 by norm_num,
    Real.exp_natCast_mul]
  exact le_trans (by norm_num : (2 : ℝ) ^ 10 ≤ (27 / 10) ^ 7)
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)

private theorem exp_bound (hb : 1 ≤ b) : 1156 * 2 ^ b ≤ Real.exp ((73 + 7 * b) / 10) := by
  obtain _ | j := b
  · omega
  have hx : (2312 : ℝ) ≤ Real.exp 8 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    exact le_trans (by norm_num : (2312 : ℝ) ≤ (27 / 10) ^ 8)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  rw [show (73 + 7 * ((j + 1 : ℕ) : ℝ)) / 10 = 8 + (j : ℝ) * (7 / 10) by push_cast; ring,
    Real.exp_add, Real.exp_natCast_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul hx (pow_le_pow_left₀ (by norm_num) exp_step j)
    (by positivity) (Real.exp_pos _).le)
  rw [pow_succ]
  ring

theorem Supports.ratio (h : Supports B b p q) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    1156 * rate B p q ≤ 1 / 2 ^ b := by
  obtain ⟨-,hb,hw,hp⟩ := h
  rw [rate, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1156), max_le_iff]
  constructor
  · rw [le_div_iff₀ (by positivity), ← mul_assoc]
    exact hp
  have he : voteFactor q ≤ Real.exp (-(2 * (1 / 2 - q) ^ 2)) := by
    unfold voteFactor
    linarith [Real.add_one_le_exp (-(2 * (1 / 2 - q) ^ 2))]
  have hr := pow_le_pow_left₀ (voteFactor_nonneg hq hq') he B
  rw [← Real.exp_natCast_mul, mul_neg, Real.exp_neg] at hr
  refine (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 1156)).trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  exact (exp_bound hb).trans (Real.exp_le_exp.mpr (by linarith))

/-- Sizing test for a target failure probability `2⁻ᵏ` after both corrections. -/
def Fits (M k b L : ℕ) : Prop :=
  2 ≤ L ∧ 4 * L * M * 2 ^ k ≤ 2 ^ (b * ((L + 1) / 2))

instance : Decidable (Fits M k b L) := by unfold Fits; infer_instance

theorem Fits.bound (fit : Fits M k b L) (hb : 1 ≤ b)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2 ^ b) :
    (L : ℝ) * M * r ^ ((L + 1) / 2) / (1 - r) ≤ 1 / 2 ^ k / 2 := by
  have hhalf : r ≤ 1 / 2 := hr'.trans (one_div_le_one_div_of_le (by norm_num)
    (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb))
  rw [div_le_iff₀ (by linarith : 0 < 1 - r)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (1 : ℝ) / 2 ≤ 1 - r by linarith) (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' ((L + 1) / 2))
    (by positivity : 0 ≤ (L : ℝ) * M)) ?_
  have budget : 4 * (L : ℝ) * M * 2 ^ k ≤ 2 ^ (b * ((L + 1) / 2)) := by
    exact_mod_cast fit.2
  rw [one_div_pow, ← pow_mul]
  field_simp
  linarith

/-- A side bound with explicit logarithmic correction. -/
def sideBound (M k b : ℕ) : ℕ :=
  let s := k + Nat.clog 2 M
  let d := (s + Nat.clog 2 (s + 4) + 4 + b - 1) / b
  max 2 (2 * d - 1)

theorem sideBound_fits (M k : ℕ) (hb : 1 ≤ b) : Fits M k b (sideBound M k b) := by
  let s := k + Nat.clog 2 M
  let j := Nat.clog 2 (s + 4)
  let d := (s + j + 4 + b - 1) / b
  have hj : j ≤ s + 4 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := s + 4)).le
  have hlow : s + j + 4 ≤ b * d := by
    have h : (s + j + 4 + b - 1) / b < d + 1 := Nat.lt_succ_self d
    rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul, mul_comm d] at h
    omega
  have hhigh : d ≤ 2 * (s + 4) := by
    rw [← Nat.lt_succ_iff, show d = _ from rfl, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
    have := Nat.le_mul_of_pos_right (2 * (s + 4)) hb
    omega
  have hs : sideBound M k b ≤ 4 * (s + 4) := by
    change max 2 (2 * d - 1) ≤ _
    omega
  have hd : d ≤ (sideBound M k b + 1) / 2 := by
    change d ≤ (max 2 (2 * d - 1) + 1) / 2
    omega
  have hm : M * 2 ^ k ≤ 2 ^ s := by
    rw [mul_comm, show s = k + Nat.clog 2 M from rfl, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) M)
  refine ⟨le_max_left _ _, ?_⟩
  calc
    _ = 4 * sideBound M k b * (M * 2 ^ k) := by ring
    _ ≤ 4 * (4 * (s + 4)) * 2 ^ s := by gcongr
    _ ≤ 4 * (4 * 2 ^ j) * 2 ^ s := by
      have : s + 4 ≤ 2 ^ j := Nat.le_pow_clog (by decide) _
      gcongr
    _ = 2 ^ (s + j + 4) := by rw [pow_add, pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (hlow.trans (Nat.mul_le_mul_left b hd))

/-- First side passing the sufficient integer test. -/
def sideFor (M k b : ℕ) (hb : 1 ≤ b) :=
  Nat.find (show ∃ L, Fits M k b L from ⟨_,sideBound_fits M k hb⟩)

theorem sideFor_fits (M k b : ℕ) (hb : 1 ≤ b) : Fits M k b (sideFor M k b hb) :=
  Nat.find_spec _

theorem sideFor_min (hb : 1 ≤ b) (fit : Fits M k b L) : sideFor M k b hb ≤ L :=
  Nat.find_min' _ fit

theorem dataQubits_le (M k b : ℕ) (hb : 1 ≤ b) :
    Fintype.card (Edge (sideFor M k b hb)) ≤ 2 * sideBound M k b ^ 2 := by
  simp only [Edge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    pow_two, two_mul]
  have := sideFor_min hb (sideBound_fits M k hb)
  gcongr

private theorem ratio_lt (hb : 1 ≤ b) {r : ℝ} (hr : r ≤ 1 / 2 ^ b) : r < 1 := by
  have h₂ : (1 : ℝ) < 2 ^ b := one_lt_pow₀ (by norm_num) (by omega)
  exact hr.trans_lt ((div_lt_one (by positivity)).mpr h₂)

theorem failure_vote_of_fits {w : Finset (Location L T) → ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) fun _ => q))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (windowOK : Supports B b p q) (fit : Fits (bins T B) k b L) :
    failure fit.1 (correct B) w ≤ 1 / 2 ^ k / 2 := by
  have hr := windowOK.ratio hq hq'
  have lt := ratio_lt windowOK.2.1 hr
  have h₀ := rate_nonneg (q := q) (B := B) hp
  exact (prob_failure_le fit.1 windowOK.1 noise hp hq hq' lt).trans
    ((cutBound_le _ _ h₀ lt).trans (fit.bound windowOK.2.1 (by positivity) hr))

theorem failure_terminal_of_fits {w : Finset (Location L T) → ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) fun _ => q))
    (hp : 0 ≤ p) (hb : 1 ≤ b) (hr : 36 * (T * p) * 2 ^ b ≤ 1) (fit : Fits 1 k b L) :
    failure fit.1 terminal w ≤ 1 / 2 ^ k / 2 := by
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ b)).mpr hr
  refine (failure_terminal_le fit.1 noise hp (ratio_lt hb h)).trans ?_
  simpa only [Nat.cast_one, mul_one] using fit.bound hb (by positivity) h

open Classical in
/-- **Certified Pauli sizing.** Supply a window, a number of bits per two
sites, and an integer side certificate. The bound is for the physical
Pauli correction and both error sectors together. -/
theorem prob_fails_of_fits {Ω : Type*} [Fintype Ω] (run : Ω → PauliRun L T) {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω)
    (zNoise : IsLocalStochastic (fiberWeight (fun ω => (run ω).sectorSupports.1) w)
      (Sum.elim (fun _ => p) fun _ => q))
    (xNoise : IsLocalStochastic (fiberWeight (fun ω => (run ω).sectorSupports.2) w)
      (Sum.elim (fun _ => p) fun _ => q))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (windowOK : Supports B b p q) (fit : Fits (bins T B) k b L) :
    ∑ ω with fails fit.1 (correction (correct B) (correct B)) (run ω), w ω ≤ 1 / 2 ^ k := by
  refine (prob_fails_le run hw fit.1 _ _).trans ?_
  exact (add_le_add (failure_vote_of_fits zNoise hp hq hq' windowOK fit)
    (failure_vote_of_fits xNoise hp hq hq' windowOK fit)).trans_eq (by ring)

end Toric.Spacetime.Vote

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Aligned
import FTQCLean.FT.Memory.BlockSize.Run

/-!
# Finite storage costs for a small number of errors

A logarithmic test forces at least `t` whole steps in the converse.
A second one suffices for an aligned power-check construction at
that radius. These bounds retain the one-step shift in the tail.
They therefore apply even if the number of steps stays bounded.
-/

open Real QCode.PowerChecks IsLocalStochastic.Count

namespace StabCode.Memory

variable {a m n t : ℕ} {p ε : ℝ}
  {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B] {block : J → B}

/-- Log inverse nominal load. This is the leading exponent far
below the critical load. -/
noncomputable def depth (a : ℕ) (p : ℝ) := log ((load a p)⁻¹)

private theorem lower_factor (ha : 16 ≤ a) :
    unitSites a ≤ 4 * lowerStep a (Nat.log 2 a) := by
  let w := Nat.log 2 a
  have hw : 4 ≤ w := Nat.le_log_of_pow_le (by decide) ha
  have h₁ : price w ≤ 2 * w := by
    have h := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le : w ≤ 2 ^ w)
    unfold price
    omega
  have h₂ := (lowerBudget_bounds hw).1
  change a * price w ≤ 4 * ((a - 1) * lowerBudget w)
  calc
    _ ≤ 2 * (a - 1) * (2 * lowerBudget w) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- **Discrete lower bound.** A failure probability larger than the
budget on layer `t` forces the full price of `t` check steps. -/
theorem AtDensity.force_steps [Nonempty J] (h : AtDensity n a block p ε)
    (ha : 16 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : load a p ≤ 1)
    (he : ε < 1 / 2) (hact : 2 * ε < Fintype.card J * p)
    (ht : 2 * ε < Fintype.card J * (load a p / 8) ^ t) :
    a * lowerBudget (Nat.log 2 a) * t ≤ n := by
  obtain ⟨S,M,hM,hk,hR,hrel⟩ := h
  have hw : 4 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide) ha
  have ha' := Nat.pow_log_le_self 2 (by omega : a ≠ 0)
  obtain ⟨s,hs,hn,hl⟩ := hrel.crowded_layer hM.isGeneratedBy hk hw ha'
    (by simpa) hp hp' he hact
  rw [Fintype.card_fin] at hn
  let g := lowerStep a (Nat.log 2 a)
  have hg : 2 ≤ g := lowerStep_ge hw ha'
  have hst : t ≤ s := by
    by_contra! hf
    have hz : 0 ≤ load a p / 8 := by unfold load; positivity
    have hz' : load a p / 8 ≤ 1 := by linarith
    have h₁ := pow_le_pow_of_le_one hz hz' (show s + 1 ≤ t from hf)
    have h₂ : s + 1 ≤ g * s := by nlinarith
    have hc : (s + 1 : ℝ) * (load a p / 8) ≤ ↑(g * s) * p := by
      have hh : (s + 1) * unitSites a ≤ 8 * (g * s) := by
        exact (Nat.mul_le_mul (by omega : s + 1 ≤ 2 * s) (lower_factor ha)).trans_eq
          (by unfold g; ring)
      have hh' : (s + 1 : ℝ) * unitSites a ≤ 8 * ↑(g * s) := by exact_mod_cast hh
      unfold load
      linarith only [mul_le_mul_of_nonneg_right hh' hp]
    exact ht.not_ge ((mul_le_mul_of_nonneg_left
      (h₁.trans (pow_le_of_mean h₂ hp hp' hz hz' (by simpa only [Nat.cast_add,Nat.cast_one]
        using hc))) (Nat.cast_nonneg _)).trans hl)
  exact (Nat.mul_le_mul_left _ hst).trans hn

theorem force_of_log (hm : 1 ≤ m) (he : 0 < ε) (hu : 0 < load a p)
    (ht : log 2 + t * (depth a p + log 8) < demand m ε) :
    2 * ε < m * (load a p / 8) ^ t := by
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) he.ne',log_mul (by positivity) (by positivity),log_pow,
    log_div hu.ne' (by norm_num)]
  rw [demand,log_div (by positivity) he.ne',depth,log_inv] at ht
  linarith

theorem fits_of_log (hm : 1 ≤ m) (he : 0 < ε) (hu : 0 < load a p)
    (ht : demand m ε ≤ ((t : ℝ) + 1) * (depth a p - log 12)) :
    m * (12 * load a p) ^ (t + 1) ≤ ε := by
  rw [← log_le_log_iff (by positivity) he,log_mul (by positivity) (by positivity),
    log_pow,log_mul (by norm_num) hu.ne',Nat.cast_add,Nat.cast_one]
  rw [demand,log_div (by positivity) he.ne',depth,log_inv] at ht
  linarith

/-- A size interval for integer, possibly distinct, lower and upper
radii. The rate target has no dyadic restriction. -/
theorem sparse_interval [Nonempty J] {s : ℕ} (block : J → B) (ha : 16 ≤ a)
    (hp : 0 < p) (hp' : p ≤ 1) (hρ : 0 < load a p) (hu : load a p ≤ 1)
    (he : 0 < ε) (he' : ε < 1 / 2) (hact : 2 * ε < Fintype.card J * p)
    (ht : 1 ≤ t) (hd : dimension 2 t ≤ Nat.log 2 a) (hx : RateGrid.extra t ≤ Nat.log 2 a)
    (hl : log 2 + s * (depth a p + log 8) < demand (Fintype.card J) ε)
    (hh : demand (Fintype.card J) ε ≤ ((t : ℝ) + 1) * (depth a p - log 12)) :
    let n := minimumBlock a block p ε
    AtDensity n a block p ε ∧ AtDensity (RateGrid.plan a t) a block p ε ∧
      a * lowerBudget (Nat.log 2 a) * s ≤ n ∧ n ≤ RateGrid.plan a t := by
  have hm : 1 ≤ Fintype.card J := Fintype.card_pos
  have h := RateGrid.works (block := block) ha ht hd hx hp.le hp' (fits_of_log hm he hρ hh)
  obtain ⟨h₁,h₂⟩ := minimumBlock_spec h
  exact ⟨h₁,h,h₁.force_steps ha hp.le hp' hu he' hact (force_of_log hm he hρ hl),h₂⟩

end StabCode.Memory

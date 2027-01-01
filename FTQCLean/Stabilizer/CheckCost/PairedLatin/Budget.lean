/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Plan
import FTQCLean.Stabilizer.CheckCost.LatinSquare.TrimBudget

/-!
# Covering every payload with fourth-root corrections

Take an even parameter as large as the payload safely allows,
then use at most two trimmed Latin blocks on the remainder.
Small payloads can use the trimmed construction alone.
-/

open StabCode

namespace Symp.Checks.PairedLatin

/-- Sufficient physical redundancy, including any unused
logical qubits of the last block. -/
def room (k : ℕ) :=
  3 * k.sqrt + 3 * (13 * k.sqrt).sqrt + 5 * (2 * (13 * k.sqrt).sqrt).sqrt + 15

/-- Excess above one per site plus two per logical qubit. -/
def cost (k : ℕ) :=
  23 * k.sqrt / 3 + 9 * (13 * k.sqrt).sqrt + 12 * (2 * (13 * k.sqrt).sqrt).sqrt + 39

/-- The worst of the simultaneous block clocks. -/
def ticks (k : ℕ) :=
  if 256 ≤ k.sqrt / 6 then 3 * k.sqrt + 1 else 3 * (k.sqrt + 4)

theorem ticks_pos (k : ℕ) : 1 ≤ ticks k := by unfold ticks; split <;> omega

theorem ticks_bounds (k : ℕ) : 3 * k.sqrt + 1 ≤ ticks k ∧ ticks k ≤ 3 * k.sqrt + 12 := by
  unfold ticks
  split <;> omega

theorem Plan.work {k u e : ℕ} (p : Plan k u e) :
    Work.Fits k (9 * u + 1) e := by
  obtain ⟨-, J, hJ, a, b, h, ha, hb, hu, hh, hs, hk, he⟩ := p
  have hw := Rectangles.work a b ha hb hu hh hs
  have := Nat.le_self_pow (by decide : 2 ≠ 0) u
  exact ⟨_, by omega, hw.mono (by omega) (by omega)⟩

/-- The large-payload branch returns the two certificates and
their joint space, gate and time budgets. -/
theorem split_large (k : ℕ) (hm : 256 ≤ k.sqrt / 6) :
    ∃ l u e w R f, l ≤ k ∧ Plan (k - l) u e ∧ Batched.Fits l w R f ∧
      9 * u + 1 + R ≤ room k ∧ e + f ≤ cost k ∧
      9 * u + 1 ≤ ticks k ∧ 0 < w ∧ 3 * w ≤ ticks k := by
  let m := k.sqrt / 6
  have hm' : 256 ≤ m := hm
  have hl : 6 * m ≤ k.sqrt := by unfold m; omega
  have hu : k.sqrt + 1 ≤ 6 * m + 6 := by unfold m; omega
  have ha := Nat.pow_le_pow_left hl 2
  have hb := Nat.pow_le_pow_left hu 2
  have h₀ := Nat.lt_succ_sqrt' k
  rw [Nat.succ_eq_add_one] at h₀
  let p := (6 * m) ^ 2 + 2 - 4 * m
  have hp : p + 4 * m = (6 * m) ^ 2 + 2 := Nat.sub_add_cancel (by nlinarith)
  have hp' : p ≤ k := by have := Nat.sqrt_le' k; omega
  have he : 6 * m.sqrt ≤ (13 * k.sqrt).sqrt := Nat.le_sqrt.mpr (by
    nlinarith [Nat.sqrt_le' m])
  have hl' : k - p ≤ 13 * k.sqrt := Nat.sub_le_iff_le_add.mpr (by linarith)
  have hs := Nat.sqrt_le_sqrt hl'
  have hs' := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 hs)
  have ht : (13 * k.sqrt).sqrt + 4 ≤ k.sqrt := by
    by_contra! h
    have ht' : k.sqrt ≤ (13 * k.sqrt).sqrt + 4 := h.le
    nlinarith only [Nat.sqrt_le' (13 * k.sqrt), Nat.pow_le_pow_left ht' 2, ht',
      show 1536 ≤ k.sqrt by omega]
  have hplan : Plan (k - (k - p)) (2 * m) (46 * m + 6 * m.sqrt + 8) := by
    rw [Nat.sub_sub_self hp']
    exact Plan.even hm'
  refine ⟨k - p, _, _, _, _, _, Nat.sub_le _ _, hplan, Batched.Fits.trim_two _, ?_⟩
  unfold room cost ticks
  rw [ite_eq_left hm]
  omega

private theorem small (t : ℕ) (h : t < 1536) :
    t ≤ 12 * (13 * t).sqrt + 12 ∧ 12 * (2 * t).sqrt ≤ 5 * (13 * t).sqrt + 5 := by
  have hl := Nat.lt_succ_sqrt' (13 * t)
  rw [Nat.succ_eq_add_one] at hl
  constructor
  · by_contra! hh
    have ht : 12 * ((13 * t).sqrt + 1) ≤ t := by omega
    nlinarith [Nat.pow_le_pow_left ht 2]
  by_contra! hh
  have ht : 5 * ((13 * t).sqrt + 1) ≤ 12 * (2 * t).sqrt := by omega
  nlinarith [Nat.pow_le_pow_left ht 2, Nat.sqrt_le' (2 * t)]

/-- The elementary small-payload fallback. -/
theorem split_small (k : ℕ) (hm : ¬256 ≤ k.sqrt / 6) :
    Batched.Fits k (k.sqrt + 4) (room k) (cost k) := by
  unfold room cost
  obtain ⟨h, hu⟩ := small k.sqrt (by omega)
  rcases Nat.eq_zero_or_pos k.sqrt with ht | ht
  · exact (Batched.Fits.trim_two k).mono le_rfl (by simp [ht]) (by simp [ht])
  have ha : 3 ≤ (13 * k.sqrt).sqrt := Nat.le_sqrt.mpr (by omega)
  exact (Batched.Fits.trim_two k).mono le_rfl (by omega) (by omega)

end Symp.Checks.PairedLatin

open Symp.Checks.PairedLatin

namespace StabCode.Work

/-- **A fourth-root correction for every payload.** The leading
space and excess work are `3√k` and `(23/3)√k` respectively. -/
theorem Fits.paired (k : ℕ) : Fits k (room k) (cost k) := by
  by_cases hm : 256 ≤ k.sqrt / 6
  · obtain ⟨l, _, _, _, _, _, hl, p, h, hr, he, -⟩ := split_large k hm
    have hp := p.work.add h.work
    rw [Nat.sub_add_cancel hl] at hp
    exact hp.mono hr he
  exact (split_small k hm).work

end StabCode.Work

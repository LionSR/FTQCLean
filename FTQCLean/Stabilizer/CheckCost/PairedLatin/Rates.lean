/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Budget
import FTQCLean.Stabilizer.CheckCost.CornerParity.Onset
import FTQCLean.ForMathlib.Analysis.FourthRootError

/-!
# Exact leading premium and the first length attaining it

The functions being optimized range over all lengths and
distance-three stabilizers. All limits use real square roots.
The fourth-root corrections have integer versions useful in
finite estimates as well.
-/

open Filter Real Topology StabCode.Work

namespace Symp.Checks.PairedLatin

variable {k e : ℕ}

private theorem terms (t : ℕ) : (13 * t).sqrt ≤ 4 * (t.sqrt + 1) ∧
    (2 * (13 * t).sqrt).sqrt ≤ 3 * (t.sqrt + 1) := by
  have h : t < (t.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hx : (13 * t).sqrt ≤ 4 * (t.sqrt + 1) := by
    by_contra! hh
    linarith only [Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0), Nat.sqrt_le' (13 * t),
      h, Nat.zero_le t]
  refine ⟨hx, ?_⟩
  by_contra! hh
  linarith only [Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0),
    Nat.sqrt_le' (2 * (13 * t).sqrt), hx, Nat.zero_le t.sqrt, Nat.zero_le (t.sqrt ^ 2)]

theorem cost_bounds (k : ℕ) :
    23 * k.sqrt ≤ 3 * cost k ∧ 3 * cost k ≤ 23 * k.sqrt + 216 * k.sqrt.sqrt + 333 := by
  obtain ⟨h, h'⟩ := terms k.sqrt
  unfold cost
  omega

theorem room_bounds (k : ℕ) : 3 * k.sqrt ≤ room k ∧
    room k ≤ 3 * k.sqrt + 27 * k.sqrt.sqrt + 42 := by
  obtain ⟨h, h'⟩ := terms k.sqrt
  unfold room
  omega

theorem slack_bound (he : e ≤ cost k) : slack k e ≤ 216 * k.sqrt.sqrt + 693 := by
  have := (cost_bounds k).2
  unfold slack
  omega

/-- A tighter fourth-root bound once the integer fourth root
passes one thousand. -/
theorem slack_large (he : e ≤ cost k) (ht : 1000 ≤ k.sqrt.sqrt) :
    slack k e ≤ 102 * k.sqrt.sqrt := by
  let t := k.sqrt
  have hx : 1000 ≤ t.sqrt := ht
  have hx' := Nat.mul_le_mul_right t.sqrt hx
  have hh : t < (t.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hu : 500 * (13 * t).sqrt ≤ 1806 * t.sqrt := by
    by_contra! h
    linarith only [Nat.pow_lt_pow_left h (by decide : 2 ≠ 0), Nat.sqrt_le' (13 * t),
      hx', hx, hh]
  have hv : 1000 * (2 * (13 * t).sqrt).sqrt ≤ 86 * t.sqrt := by
    by_contra! h
    linarith only [Nat.pow_lt_pow_left h (by decide : 2 ≠ 0),
      Nat.sqrt_le' (2 * (13 * t).sqrt), hu, hx', Nat.zero_le t.sqrt]
  unfold t at *
  unfold cost at he
  unfold slack
  omega

theorem cost_limit : Tendsto (fun k : ℕ => (cost k : ℝ) / √(k : ℝ)) atTop (𝓝 (23 / 3)) := by
  norm_cast
  refine Nat.tendsto_of_fourth_root_error (a := 3) (b := 23) (c := 216) (d := 333)
    (by decide) (Eventually.of_forall fun k => ?_)
  have := cost_bounds k
  omega

theorem room_limit : Tendsto (fun k : ℕ => (room k : ℝ) / √(k : ℝ)) atTop (𝓝 3) := by
  have h : Tendsto (fun k : ℕ => (room k : ℝ) / √(k : ℝ)) atTop (𝓝 ((3 : ℕ) / (1 : ℝ))) := by
    refine Nat.tendsto_of_fourth_root_error (a := 1) (b := 3) (c := 27) (d := 42)
      (by decide) (Eventually.of_forall fun k => ?_)
    have := room_bounds k
    omega
  simpa using h

theorem ticks_limit : Tendsto (fun k : ℕ => (ticks k : ℝ) / √(k : ℝ)) atTop (𝓝 3) := by
  have h : Tendsto (fun k : ℕ => (ticks k : ℝ) / √(k : ℝ)) atTop (𝓝 ((3 : ℕ) / (1 : ℝ))) := by
    refine Nat.tendsto_of_fourth_root_error (a := 1) (b := 3) (c := 0) (d := 12)
      (by decide) (Eventually.of_forall fun k => ?_)
    have := ticks_bounds k
    omega
  simpa using h

end Symp.Checks.PairedLatin

open Symp.Checks.PairedLatin

namespace StabCode.Work

/-- Finite upper and lower bounds on the excess of the minimum
above its square-root term. -/
theorem premium_paired (k : ℕ) : 23 * k.sqrt ≤ 3 * premium k + 270 ∧
    3 * premium k ≤ 23 * k.sqrt + 216 * k.sqrt.sqrt + 333 :=
  ⟨premium_parity_lower k,
    (Nat.mul_le_mul_left 3 (Fits.paired k).premium_le).trans (cost_bounds k).2⟩

/-- **The optimal premium has coefficient `23/3`.** -/
theorem premium_limit :
    Tendsto (fun k : ℕ => (premium k : ℝ) / √(k : ℝ)) atTop (𝓝 (23 / 3)) := by
  refine Nat.tendsto_of_fourth_root_error (a := 3) (b := 23) (c := 216) (d := 333)
    (by decide) (Eventually.of_forall fun k => ?_)
  have := premium_paired k
  omega

/-- **The exact affine price starts at coefficient three.**
This is the least number of spare sites where the optimum can
be achieved, regardless of the number of available controls. -/
theorem onset_limit : Tendsto (fun k : ℕ => (onset k : ℝ) / √(k : ℝ)) atTop (𝓝 3) := by
  have h : Tendsto (fun k : ℕ => (onset k : ℝ) / √(k : ℝ)) atTop (𝓝 ((3 : ℕ) / (1 : ℝ))) := by
    refine Nat.tendsto_of_fourth_root_error (a := 1) (b := 3) (c := 7128) (d := 22869)
      (by decide) (Eventually.of_forall fun k => ?_)
    have := onset_bounds k
    have := premium_paired k
    have := slack_bound (Fits.paired k).premium_le
    omega
  simpa using h

end StabCode.Work

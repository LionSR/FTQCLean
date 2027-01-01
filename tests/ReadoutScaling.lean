/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.ReadoutScaling

/-!
# Regression checks for the variable-width readout results
-/

open PauliReadout Filter Topology

/-- No divisibility condition on either register. -/
example : Direct 1000000 999972 999992 22000776 39 := by
  obtain ⟨S, M, d, hM, hd, _, hk, hd', hb, hi, hj⟩ :=
    Symp.Checks.Packed.capacities (s := 11) (l := 1) (n := 1000000)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 : d ≤ 21 := by omega
  obtain ⟨P, hS, hA, hG, hT, _⟩ :=
    balanced_plan (c := 35714) hM hd (by decide) hd' hi hj (by decide) (by decide)
  have hh : d * 1000000 ⌈/⌉ ((2 * 11 + 6) * 35714) ≤ 22 :=
    (ceilDiv_le_iff_le_mul (by decide)).mpr
      ((Nat.mul_le_mul_right 1000000 h21).trans (by decide))
  have ht : Nat.clog 2 35714 = 16 := le_antisymm
    (Nat.clog_le_of_le_pow (by decide)) (by
      change 15 < Nat.clog 2 35714
      exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide))
  have he : (2 * 11 + 6) ⌈/⌉ (35714 : ℕ) = 1 := by decide
  rw [ht, he] at hT
  exact ⟨P, by rw [hS]; omega, hA.le, by omega, by omega⟩

example : Tendsto (fun n => (leastDepth n (payload n) n : ℝ) / Nat.clog 2 n)
    atTop (𝓝 (7 / 4)) :=
  full_limit (Eventually.of_forall fun _ => le_rfl)

example : Tendsto (fun n => (leastGates n (payload n) (2 * level n + 6) : ℝ) /
    (n * (Nat.clog 2 n : ℝ))) atTop (𝓝 (3 / 4)) :=
  gate_limit (Eventually.of_forall fun _ => le_rfl)

example : Tendsto (fun n => adjusted n (2 * level n + 6)) atTop (𝓝 (3 / 4)) := by
  refine adjusted_limit (Eventually.of_forall fun _ => le_rfl) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (4 ^ 14)] with n hn
  have h := (scale_of_large hn).rows_le
  simp [Scale.loss, Scale.width, min_eq_left h, Nat.div_self (show 0 < 2 * level n + 6 by omega)]

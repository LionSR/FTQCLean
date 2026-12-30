/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Pipeline
import Mathlib.Data.Nat.Log

/-!
# Exact capacity of a single growing control group

For a row with `a` copies, let `q = ⌈log₂ a⌉`. Once the budget `T`
includes at least one full tick, the optimum interaction count is
`2^q + (T - q - 1) * a`. The lower bound allows arbitrary interleaving.
An explicit doubling tree attains the bound, using every free port.
-/

open Finset

namespace PauliReadout

/-- Available interaction slots when doubling to width `a`. -/
def slots (a t : ℕ) := min a (2 ^ (t + 1) - a)

/-- Number of direct interactions at the optimum for one row,
provided `T ≥ ⌈log₂ a⌉ + 1`. -/
def throughput (a T : ℕ) := 2 ^ Nat.clog 2 a + (T - (Nat.clog 2 a + 1)) * a

variable {a T q : ℕ}

theorem slots_full {t : ℕ} (ha : a ≤ 2 ^ t) : slots a t = a := by
  rw [slots, pow_succ]
  omega

theorem slots_live (a t : ℕ) : slots a t ≤ min a (2 ^ t) := by
  rw [slots, pow_succ]
  omega

theorem slots_growth (a t : ℕ) :
    slots a t + min a (2 ^ (t + 1)) = 2 * min a (2 ^ t) := by
  rw [slots, pow_succ]
  omega

theorem slots_canGrow (a : ℕ) : CanGrow (slots a) :=
  ⟨fun t => min a (2 ^ t), by simp, slots_live a, fun t => (slots_growth a t).le⟩

/-- Saturation of the early-time work bound. -/
theorem slots_first (ha : 0 < a) (hq : q ≤ Nat.clog 2 a) :
    (∑ t ∈ range q, slots a t) + min a (2 ^ q) = 2 ^ q := by
  induction q with
  | zero => simpa using (show 1 ≤ a from ha)
  | succ q ih =>
    have hh := ih (Nat.le_of_succ_le hq)
    have hp : 2 ^ q < a := Nat.pow_lt_of_lt_clog hq
    rw [min_eq_right hp.le] at hh
    rw [sum_range_succ, add_assoc, slots_growth, min_eq_right hp.le, pow_succ']
    omega

/-- A sum over individual free ports equals the closed form, with
all integer rounding retained. -/
theorem slots_sum (ha : 0 < a) (ht : Nat.clog 2 a < T) :
    ∑ t ∈ range T, slots a t = throughput a T := by
  let q := Nat.clog 2 a
  let s := T - (q + 1)
  have hu : a ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have he : T = q + 1 + s := (Nat.add_sub_of_le ht).symm
  have hl (i : ℕ) : slots a (q + 1 + i) = a :=
    slots_full (hu.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hh := slots_first (q := q) ha le_rfl
  rw [min_eq_left hu] at hh
  change _ = 2 ^ q + s * a
  conv_lhs => rw [he, sum_range_add, sum_range_succ, slots_full hu, hh]
  simp [hl]

/-- **Universal single-row converse.** Cutting the schedule at
any tick gives an upper bound. -/
theorem CanGrow.cut {u : ℕ → ℕ} (hu : CanGrow u) (hw : ∀ t, u t ≤ a) (T q : ℕ) :
    ∑ t ∈ range T, u t ≤ 2 ^ q + (T - (q + 1)) * a := by
  let h := T - (q + 1)
  calc
    _ ≤ ∑ t ∈ range (q + 1 + h), u t := sum_le_sum_of_subset
      (range_mono (by dsimp only [h]; omega))
    _ ≤ _ := by
      rw [sum_range_add]
      refine Nat.add_le_add (hu.first q) ?_
      simpa only [card_range, smul_eq_mul] using sum_le_card_nsmul (range h)
        (fun t => u (q + 1 + t)) a (fun _ _ => hw _)

/-- The cut at `⌈log₂ a⌉` is a minimizer over all cuts. -/
theorem throughput_le_cut (ha : 0 < a) (ht : Nat.clog 2 a < T) (q : ℕ) :
    throughput a T ≤ 2 ^ q + (T - (q + 1)) * a := by
  rw [← slots_sum ha ht]
  exact (slots_canGrow a).cut (fun _ => min_le_left _ _) T q

theorem throughput_mono {b : ℕ} (ha : 0 < a) (hab : a ≤ b) (ht : Nat.clog 2 a < T) :
    throughput a T ≤ throughput b T := by
  exact (throughput_le_cut ha ht (Nat.clog 2 b)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) _)

/-- **Exact logarithmic penalty.** Relative to using `a` copies
for all `T` ticks, preparation costs between `(q - 1)a` and `qa`
slots, uniformly in the time horizon. -/
theorem startup_cost (ha : 0 < a) (ht : Nat.clog 2 a < T) :
    (T - Nat.clog 2 a) * a ≤ throughput a T ∧
      throughput a T ≤ (T - (Nat.clog 2 a - 1)) * a := by
  let q := Nat.clog 2 a
  by_cases h : q = 0
  · have ha' : a ≤ 1 := by simpa [h] using (show a ≤ 2 ^ q from Nat.le_pow_clog (by decide) _)
    have := show a = 1 by omega
    subst a
    simp [throughput] at ht ⊢
    omega
  have h₁ : a ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have h₂ : 2 ^ q ≤ 2 * a := by
    have he : q - 1 < Nat.clog 2 a := by change q - 1 < q; omega
    have hh := Nat.pow_lt_of_lt_clog he
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ q by omega), pow_succ']
    omega
  change (T - q) * a ≤ 2 ^ q + (T - (q + 1)) * a ∧
    2 ^ q + (T - (q + 1)) * a ≤ (T - (q - 1)) * a
  have hh : q < T := ht
  rw [show T - q = T - (q + 1) + 1 by omega, show T - (q - 1) = T - (q + 1) + 2 by omega,
    add_mul, add_mul, one_mul]
  omega

end PauliReadout

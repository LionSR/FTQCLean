/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.SharedBlock

/-!
# The cost of a partial batch of shared squares

Choose the number of slopes after the payload is known. The
number of checks is then at most `3√k + O(b)` and the number
of controls at most `k/b + O(√k+b)`, for `3(b+1)` data slots.
-/

open Symp.Checks.Latin.Sharing

namespace PauliReadout.Shared

variable {b z k h : ℕ}

/-- This many controls per row can handle the entire payload. -/
def radius (b k : ℕ) := (k.sqrt + 2) / (3 * b) + 1

theorem radius_bounds (k : ℕ) (hb : 1 ≤ b) :
    k.sqrt + 3 ≤ 3 * radius b k * b ∧ 3 * radius b k * b ≤ k.sqrt + 3 * b + 2 := by
  have hh := Nat.div_add_mod' (k.sqrt + 2) (3 * b)
  have ht := Nat.mod_lt (k.sqrt + 2) (by positivity : 0 < 3 * b)
  rw [show 3 * radius b k * b = (k.sqrt + 2) / (3 * b) * (3 * b) + 3 * b by
    unfold radius
    ring]
  omega

theorem full_length (hb : 1 ≤ b) (hz : 1 ≤ z) :
    rows b z * z * (b - 1) + rows b z ≤ length b (tiles z) := by
  have hx : z * (b - 1) + 1 ≤ z * b := by
    have := congrArg (z * ·) (show b - 1 + 1 = b by omega)
    rw [mul_add, mul_one] at this
    omega
  calc
    _ = rows b z * (z * (b - 1) + 1) := by ring
    _ ≤ rows b z * (z * b) := Nat.mul_le_mul_left _ hx
    _ ≤ _ := by
      unfold rows length tiles
      nlinarith [Nat.zero_le (z * period z)]

theorem capacity_radius (k : ℕ) (hb : 1 ≤ b) : k ≤ capacity b (radius b k) := by
  let a := radius b k
  have ha : 1 ≤ a := Nat.succ_pos _
  have ht : k.sqrt + 3 ≤ 3 * a * b := (radius_bounds k hb).1
  have hv : 3 * b ≤ 3 * a * (b ^ 2 + 1) := by
    nlinarith [Nat.mul_le_mul_right (b ^ 2 + 1) ha]
  have he := Nat.mul_le_mul_right (3 * a * (b ^ 2 + 1) - 3 * b) (le_period a)
  rw [Nat.mul_sub, Nat.mul_sub] at he
  have h₁ := Nat.mul_le_mul_left (3 * a) hv
  have h₂ := Nat.mul_le_mul_left (period a) hv
  have hs : 3 * a * (3 * a * (b ^ 2 + 1)) + period a * (3 * b) ≤
      period a * (3 * a * (b ^ 2 + 1)) + 3 * a * (3 * b) := by omega
  have hi : k + rows b a ≤ length b (tiles a) := by
    unfold rows length tiles
    have hk := Nat.lt_succ_sqrt k
    have hg := Nat.mul_le_mul_right (3 * a * b + k.sqrt) ht
    nlinarith
  exact Nat.le_sub_of_add_le hi

theorem row_budget (hb : 9 ≤ b) (hz : z ≤ radius b k) :
    rows b z ≤ 3 * k.sqrt + 13 * b := by
  have hh := (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 3 hz)).trans
    (radius_bounds k (by omega : 1 ≤ b)).2
  unfold rows
  linarith [Nat.mul_le_mul_right b (period_le z)]

theorem wire_budget (hb : 9 ≤ b) (hz : z ≤ radius b k) :
    rows b z * z * b ≤ k + (8 * k.sqrt + 14 * b) * b := by
  have hh := (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 3 hz)).trans
    (radius_bounds k (by omega : 1 ≤ b)).2
  have hp : period z * b ≤ k.sqrt + 4 * b + 2 := by
    linarith [Nat.mul_le_mul_right b (period_le z)]
  have he := Nat.mul_le_mul hh hp
  have hk := Nat.sqrt_le' k
  unfold rows
  nlinarith [Nat.mul_le_mul_left k.sqrt hb]

theorem price_budget (hb : 9 ≤ b) (hz : z ≤ radius b k) :
    price b z (count b z k) * b ≤ 4 * k + (12 * k.sqrt + 32 * b) * b := by
  let l := count b z k
  have hl : l * (b ^ 2 + 1) ≤ k + rows b z := Nat.div_mul_le_self _ _
  have hu : 3 * l * (b - 1) * b ≤ 3 * (k + rows b z) := by
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left 3 ((Nat.mul_le_mul_left l
      (show (b - 1) * b ≤ b ^ 2 + 1 by nlinarith [Nat.sub_le b 1])).trans hl)
  have hr := row_budget hb hz
  have ht : 3 * rows b z ≤ (k.sqrt + 5 * b) * b := by
    nlinarith [Nat.mul_le_mul_left k.sqrt hb]
  unfold price
  rw [add_mul, add_mul]
  linarith [wire_budget hb hz, Nat.mul_le_mul_right b hr]

/-- Choose the number of slopes within the cap. The cost of
rounding is uniform in the allowed fanout. -/
theorem batch (hb : 9 ≤ b) (hz : 1 ≤ z) (hc : z ≤ 2 ^ h) (hk : k ≤ capacity b z) :
    ∃ R C e, Paced.Fits k h (3 * (b + 1)) R C e ∧ R ≤ 3 * k.sqrt + 22 * b ∧
      (R + C) * b ≤ k + (8 * k.sqrt + 23 * b) * b ∧
      e * b ≤ 4 * k + (12 * k.sqrt + 54 * b) * b := by
  let a := min z (radius b k)
  have ha : 1 ≤ a := le_min hz (Nat.succ_pos _)
  have hl : a ≤ radius b k := min_le_right _ _
  have ht : k ≤ capacity b a := by
    unfold a
    rcases min_choice z (radius b k) with he | he
    · rwa [he]
    rw [he]
    exact capacity_radius k (by omega)
  refine ⟨_, _, _, partial_block hb ha ((min_le_left _ _).trans hc) ht, ?_, ?_, ?_⟩
  · have := row_budget hb hl
    omega
  · rw [add_right_comm, controls b ha]
    linarith [wire_budget hb hl]
  linarith [price_budget hb hl]

/-- In particular, once the fanout window is large enough,
`3√k + O(b)` spare sites suffice. -/
theorem one_batch (hb : 9 ≤ b) (hc : radius b k ≤ 2 ^ h) :
    ∃ R C e, Paced.Fits k h (3 * (b + 1)) R C e ∧ R ≤ 3 * k.sqrt + 22 * b ∧
      (R + C) * b ≤ k + (8 * k.sqrt + 23 * b) * b ∧
      e * b ≤ 4 * k + (12 * k.sqrt + 54 * b) * b :=
  batch hb (Nat.succ_pos _) hc (capacity_radius k (by omega))

/-- A completely filled batch. -/
theorem full (hb : 2 ≤ b) (hz : 1 ≤ z) (hc : z ≤ 2 ^ h) :
    Paced.Fits (capacity b z) h (3 * (b + 1)) (rows b z) (extra b z)
      (price b z (tiles z)) :=
  selection hb hz hc le_rfl (by have := full_length (by omega : 1 ≤ b) hz; omega)

theorem full_bounds (hb : 1 ≤ b) (hz : 1 ≤ z) :
    rows b z * (z * (b - 1)) ≤ capacity b z ∧
      (rows b z + extra b z) * (b - 1) ≤ capacity b z ∧
      price b z (tiles z) * (z * (b - 1)) ≤ (4 * z + 1) * capacity b z := by
  have hr : rows b z * (z * (b - 1)) ≤ capacity b z := by
    rw [← mul_assoc]
    exact Nat.le_sub_of_add_le (full_length hb hz)
  refine ⟨hr, by rwa [controls _ hz, mul_assoc], ?_⟩
  have he : price b z (tiles z) ≤ (4 * z + 1) * rows b z := by
    unfold price tiles rows
    linarith [Nat.mul_le_mul_left (3 * (3 * z * period z)) (Nat.sub_le b 1)]
  exact (Nat.mul_le_mul_right _ he).trans (by rw [mul_assoc]; gcongr)

private theorem reduce_factor {x y f : ℕ} (h : x * b ≤ y + f * b) :
    x * (b - 1) ≤ y + f * (b - 1) := by
  rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one]
  rcases le_total x f with hl | hl
  · have := Nat.mul_le_mul_right (b - 1) hl
    rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one] at this
    omega
  omega

private theorem join_cost {m u t x y d a f : ℕ}
    (hk : m * u + t = k) (hx : x * d ≤ a * u)
    (hy : y * d ≤ a * t + f * d) : (m * x + y) * d ≤ a * k + f * d := by
  rw [← hk]
  linarith [Nat.mul_le_mul_left m hx]

/-- **Finite simultaneous budgets at any fanout cap.** Use as
many full blocks as fit. The final block is charged at its own
scale. Both the gate and control estimates hold for the same
readout circuit. -/
theorem pack (k : ℕ) (hb : 9 ≤ b) (hz : 1 ≤ z) (hc : z ≤ 2 ^ h) :
    ∃ R C e, Paced.Fits k h (3 * (b + 1)) R C e ∧
      R * (z * (b - 1)) ≤ k + (3 * k.sqrt + 22 * b) * (z * (b - 1)) ∧
      (R + C) * (b - 1) ≤ k + (8 * k.sqrt + 23 * b) * (b - 1) ∧
      e * (z * (b - 1)) ≤ (4 * z + 1) * k + (12 * k.sqrt + 54 * b) * (z * (b - 1)) := by
  let u := capacity b z
  let t := k % u
  let m := k / u
  have ht : t ≤ u := by
    have hu : 0 < u := by
      have hr : 0 < rows b z * (z * (b - 1)) := by
        have : 0 < b - 1 := by omega
        have := NeZero.pos (period z)
        unfold rows
        positivity
      exact hr.trans_le (full_bounds (by omega : 1 ≤ b) hz).1
    exact (Nat.mod_lt k hu).le
  have hs : t.sqrt ≤ k.sqrt := Nat.sqrt_le_sqrt (Nat.mod_le _ _)
  have hm : m * u + t = k := Nat.div_add_mod' _ _
  obtain ⟨R, C, e, hp, hr, ha, he⟩ := batch hb hz hc ht
  have hh := (full (by omega : 2 ≤ b) hz hc).repeat_add hp (by omega) m
  rw [show m * capacity b z + t = k from hm] at hh
  obtain ⟨h₁, h₂, h₃⟩ := full_bounds (by omega : 1 ≤ b) hz
  refine ⟨_, _, _, hh, ?_, ?_, ?_⟩
  · nth_rw 1 [← one_mul k]
    apply join_cost hm (by rwa [one_mul])
    exact le_add_left (Nat.mul_le_mul_right _ (by omega))
  · rw [show m * rows b z + R + (m * extra b z + C) =
        m * (rows b z + extra b z) + (R + C) by ring]
    have hi := join_cost (a := 1) (f := 8 * k.sqrt + 23 * b) hm
      (show (rows b z + extra b z) * (b - 1) ≤ 1 * u by rwa [one_mul])
      ((reduce_factor ha).trans (by rw [one_mul]; gcongr))
    simpa only [one_mul] using hi
  apply join_cost hm h₃
  have hi := Nat.mul_le_mul_left z (reduce_factor he)
  linarith [Nat.mul_le_mul_left (z * (b - 1)) (Nat.mul_le_mul_left 12 hs)]

end PauliReadout.Shared

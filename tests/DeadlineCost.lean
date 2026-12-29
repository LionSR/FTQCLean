/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.DeadlineCost

/-!
# Two clocks for one million logical qubits

A tenfold deadline cut forces at least 19,736 extra two-qubit
gates at the same width, independently of the fast code and
schedule. Both upper bounds include actual direct clocks.
-/

open PauliReadout StabCode

namespace DeadlineCostTests

/-- Orders 1001, 33 and 5. -/
theorem long_design : Batched.Fits 1000000 1002 3118 8302 := by
  have h₁ : Batched.Fits 999000 1002 3002 8002 :=
    .trim (b := 1001) (by decide) (by decide) (by decide) (by decide) le_rfl
  have h₂ : Batched.Fits 992 1002 98 258 :=
    .trim (b := 33) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ : Batched.Fits 8 1002 18 42 :=
    .trim (b := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (h₁.add h₂).add h₃

/-- 105 blocks of order 99 plus orders 44 and 10. -/
theorem short_design : Batched.Fits 1000000 100 31248 82966 := by
  have h₁ : Batched.Fits 9506 100 296 786 :=
    .trim (b := 99) (by decide) (by decide) (by decide) (by decide) le_rfl
  have h₂ : Batched.Fits 1806 100 131 346 :=
    .trim (b := 44) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ : Batched.Fits 64 100 37 90 :=
    .trim (b := 10) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h₁.repeat_add (h₂.add h₃) 105

theorem small : Direct 1003118 1000000 3118 3011420 3006 :=
  Direct.three_batches long_design (by decide) le_rfl le_rfl

theorem fast : Direct 1031248 1000000 31248 3114214 300 :=
  Direct.three_batches short_design (by decide) le_rfl le_rfl

theorem slow : Direct 1031248 1000000 31248 3039550 3006 :=
  Direct.three_batches long_design (by decide) (by decide) le_rfl

theorem long_price {A G : ℕ} (h : Direct 1031248 1000000 A G 3006) : 3038674 ≤ G := by
  have hl := h.payload_bound
  by_contra! hh
  have he := Nat.pow_le_pow_left (show Work.premium 1000000 ≤ 7425 by omega) 2
  have := Work.premium_moment_lower 1000000
  omega

theorem price {A G : ℕ} (h : Direct 1031248 1000000 A G 300) : 3059286 ≤ G := by
  have hl := h.payload_bound
  have he : G = 1031248 + 2 * 1000000 + (G - 3031248) := by omega
  rw [he] at h
  have := h.deadline_charge
  rw [show max 54 (300 + 21) = 321 by decide] at this
  omega

theorem surcharge {A : ℕ} (ha : 31248 ≤ A) :
    deadlineGates 1031248 1000000 A 3006 + 19736 ≤ deadlineGates 1031248 1000000 A 300 :=
  (Nat.add_le_add_right (deadlineGates_spec (slow.mono le_rfl ha le_rfl le_rfl)).2 19736).trans
    (price (deadlineGates_spec (fast.mono le_rfl ha le_rfl le_rfl)).1)

end DeadlineCostTests

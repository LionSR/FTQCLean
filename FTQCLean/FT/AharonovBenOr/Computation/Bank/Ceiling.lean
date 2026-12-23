/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Logarithm

/-!
# Amortize the memory across all descendants of one input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

theorem power_five (n : ℕ) : n ≤ n ^ 5 :=
  Nat.le_self_pow (by decide) _

theorem one_column (hl : s ≤ n) (ht : t ≤ n) (hn : 1 ≤ n) (a b : ℕ) :
    a * s * (Stored.allowance t + b) ≤ a * (5 + b) * n ^ 5 := by
  have hh : Stored.allowance t + b ≤ (5 + b) * n ^ 4 := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
      (Nat.le_mul_of_pos_right _ (pow_pos hn _))
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left a hl) hh).trans (le_of_eq (by ring))

theorem raw_bound (hl : s ≤ n) (ht : t ≤ n) (hn : 1 ≤ n) (a : ℕ) :
    a * s * Stored.allowance t ≤ a * (5 * n ^ 5) := by
  simpa only [add_zero, mul_assoc] using one_column hl ht hn a 0

theorem width_bound {i a : ℕ} (hi : i ≤ a * k * n) (ha : b ≤ a)
    (hl : s ≤ n) (ht : t ≤ n) (hn : 1 ≤ n) (e : ℕ) :
    (i + b * s * (Stored.allowance t + (1 + k))) * e ≤
      a * (((k + (5 + (1 + k))) * e) * n ^ 5) := by
  have hh := (one_column hl ht hn b (1 + k)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha))
  have hi' := hi.trans (Nat.mul_le_mul_left _ (power_five n))
  refine (Nat.mul_le_mul_right e (Nat.add_le_add hi' hh)).trans ?_
  exact le_of_eq (by ring)

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

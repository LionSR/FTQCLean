/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Ceiling

/-!
# Amortize the two extra logical layers and the timed selector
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

theorem time_bound {i a : ℕ} (hi : i ≤ (1 + (1 + a)) * n)
    (ha : 1 ≤ a) (hn : 1 ≤ n) (e : ℕ) :
    (i + 1) * e ≤ a * ((4 * e) * n ^ 5) := by
  have hh : i ≤ (3 * a) * n ^ 5 :=
    hi.trans (Nat.mul_le_mul (by omega) (power_five n))
  have he : 1 ≤ a * n ^ 5 := Nat.mul_pos ha (pow_pos hn _)
  refine (Nat.mul_le_mul_right e (Nat.add_le_add hh he)).trans ?_
  exact le_of_eq (by ring)

theorem volume_bound {i a : ℕ} (hi : i ≤ volume k a * n) (ha : b ≤ k * a)
    (hl : s ≤ n) (ht : t ≤ n) (hn : 1 ≤ n) (e : ℕ) :
    (i + b * s * (Stored.allowance t + 1)) * e ≤ a * (((multiple k + k * 6) * e) * n ^ 5) := by
  have hh := (one_column hl ht hn b 1).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha))
  have hi' := hi.trans (Nat.mul_le_mul_left _ (power_five n))
  refine (Nat.mul_le_mul_right e (Nat.add_le_add hi' hh)).trans ?_
  unfold volume
  exact le_of_eq (by ring)

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

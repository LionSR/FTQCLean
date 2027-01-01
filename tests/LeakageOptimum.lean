/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Optimum

/-!
# Certified savings against the best possible record-only decoder

Ten million rounds, lifetime ten. Mechanisms have their exact product
law with no ordinary noise, and Pauli labels are arbitrary on covered
sites. The constructive sides with flags use only coarse block flags.
The lower bounds with flags allow every exact start to be reported.
-/

open Toric Toric.Extraction Toric.Extraction.Leakage

namespace LeakageOptimumTests

private theorem feasible {L k b : ℕ} {f : Bool} (hr : factor f * 10 < b)
    (fit : Sufficient f (factor f * 10) b 1000000 k L) :
    Feasible 10000000 10 f (1 / b) k L := by
  have h : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  refine Sufficient.feasible (m := 10) fit (by decide) (by decide) (by positivity)
    ((div_le_one (by linarith)).mpr h) hr ?_
  push_cast
  rw [mul_one_div]

private theorem bounds {L j k b : ℕ} {f : Bool} (hk : 2 ≤ k)
    (hr : factor f * 10 < b) (fit : Sufficient f (factor f * 10) b 1000000 k L)
    (test : ∀ i : Fin j, 2 ≤ i.val → ¬ Necessary f 1 b 10000000 10 k i.val) :
    j ≤ optimum 10000000 10 f (1 / b) k ∧ optimum 10000000 10 f (1 / b) k ≤ L := by
  obtain ⟨hd, hu⟩ := (feasible hr fit).optimal
  refine ⟨?_,hu⟩
  simpa only [Nat.cast_one] using Feasible.lower (a := 1) (b := b)
    (by simpa only [Nat.cast_one] using hd :
      Feasible 10000000 10 f ((1 : ℕ) / (b : ℝ)) k (optimum 10000000 10 f (1 / b) k))
    (by omega) (by omega) hk (by decide : 2 ≤ 10) (by decide) (by decide) test

-- Sufficient with flags is already smaller than necessary without flags.
theorem blind :
    13 ≤ optimum 10000000 10 false (1 / 10 ^ 7) 40 ∧
    optimum 10000000 10 false (1 / 10 ^ 7) 40 ≤ 405 := by
  have h := bounds (b := 10 ^ 7)
    (f := false) (L := 405) (j := 13) (k := 40) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem flags :
    7 ≤ optimum 10000000 10 true (1 / 10 ^ 7) 40 ∧
    optimum 10000000 10 true (1 / 10 ^ 7) 40 ≤ 11 := by
  have h := bounds (b := 10 ^ 7)
    (f := true) (L := 11) (j := 7) (k := 40) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

example : Fintype.card (Wire (optimum 10000000 10 true (1 / 10 ^ 7) 40)) ≤ 484 ∧
    676 ≤ Fintype.card (Wire (optimum 10000000 10 false (1 / 10 ^ 7) 40)) := by
  rw [card_wire,card_wire]
  constructor
  · exact le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left flags.2 2)) (by decide)
  · exact le_trans (by decide) (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left blind.1 2))

-- At this rate, even extra information down to the exact leak times
-- cannot improve the width achieved by the coarse flags.
example : optimum 10000000 10 true (1 / 10 ^ 10) 40 = 5 := by
  have h := bounds (b := 10 ^ 10) (f := true) (L := 5) (j := 5) (k := 40)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using le_antisymm h.2 h.1

example : 9 ≤ optimum 10000000 10 false (1 / 10 ^ 10) 40 := by
  have h := bounds (b := 10 ^ 10) (f := false) (L := 21) (j := 9) (k := 40)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.1

-- Exact optima for both information models.
example : optimum 10000000 10 false (1 / 10 ^ 16) 40 = 5 ∧
    optimum 10000000 10 true (1 / 10 ^ 16) 40 = 3 := by
  have h := bounds (b := 10 ^ 16) (f := false) (L := 5) (j := 5) (k := 40)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have g := bounds (b := 10 ^ 16) (f := true) (L := 3) (j := 3) (k := 40)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    And.intro (le_antisymm h.2 h.1) (le_antisymm g.2 g.1)

end LeakageOptimumTests

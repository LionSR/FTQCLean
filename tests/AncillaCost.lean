/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.AncillaCost

/-!
# A million logical qubits with variable physical space

The cost bounds quantify over all sufficiently wide direct
measurement circuits. The first estimate already applies at
1,003,236 physical sites. The exact affine law starts no later
than 1,019,226 such sites.
-/

open PauliReadout StabCode.Work

namespace AncillaCostTests

theorem price : 1225 ≤ premium 1000000 ∧ premium 1000000 ≤ 9613 := by
  refine ⟨?_, (premium_upper _).trans (by decide +kernel)⟩
  by_contra! h
  have hh := (premium_lower 1000000).trans
    (Nat.mul_le_mul (show premium 1000000 ≤ 1224 by omega)
      (show 2 * premium 1000000 + 1 ≤ 2449 by omega))
  omega

theorem compact {A : ℕ} (ha : 3236 ≤ A) :
    3004461 ≤ leastGates 1003236 1000000 A ∧ leastGates 1003236 1000000 A ≤ 3012849 := by
  obtain ⟨hl, hu⟩ := leastGates_squares (n := 1003236) (k := 1000000) (by decide +kernel) ha
  exact ⟨by have := price.1; omega, hu.trans (by decide +kernel)⟩

theorem extra {m A B : ℕ} (ha : 19226 ≤ A) (hb : 19226 + m ≤ B) :
    leastGates (1019226 + m) 1000000 B = leastGates 1019226 1000000 A + m :=
  leastGates_extra m (by have := price.2; omega) ha (by omega)

end AncillaCostTests

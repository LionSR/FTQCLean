/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Thirds
import FTQCLean.FT.Readout.PairedLatin.Limits
import FTQCLean.FT.Readout.Bounds.FourthRoot

/-!
# Finite prices at and between paired Latin block sizes

One panel yields a timing certificate at a natural block size.
Two panels and three small trimmed blocks hit a trillion logical
qubits. All work prices count two-qubit gates in the direct model.
-/

open PauliReadout Symp.Checks.PairedLatin StabCode.Work

namespace PairedLatinTests

/-- A single panel of dimensions 26 by 26. -/
theorem square : Paced.Fits 1027521 0 3043 3043 0 7823 :=
  .of_panels (u := 338) (.square (s := 13) (by decide) (by decide) (by decide) (by decide))

theorem at_square : Direct 1030564 1027521 3043 3093429 3043 :=
  square.direct (by decide) (by decide) (by decide)

/-- The lower bound is independent of the width or clock. -/
theorem square_lower {n A G T : ℕ} (h : Direct n 1027521 A G T) :
    n + 2 * 1027521 + 7683 ≤ G := by
  have := h.payload_bound
  have hh := premium_parity 1027521
  by_contra! hn
  have := Nat.pow_le_pow_left (show premium 1027521 + 3 ≤ 7685 by omega) 2
  omega

theorem mainBlock : Paced.Fits 999991333354 0 2999989 2999989 0 7668272 :=
  .of_panels (u := 333332) (.two (x := 394) (y := 423) (t := 2) (h := 1642)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide))

theorem remainder : StabCode.Batched.Fits 8666646 2946 8999 23986 := by
  have ha : StabCode.Batched.Fits 8664192 2946 8834 23554 :=
    .trim (b := 2945) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb : StabCode.Batched.Fits 2450 2946 152 402 :=
    .trim (b := 51) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc : StabCode.Batched.Fits 4 2946 13 30 :=
    .trim (b := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (ha.add hb).add hc

theorem trillion : Direct 1000003008988 1000000000000 3008988 3000010701246 2999989 := by
  have hr := (Paced.Fits.of_batched remainder (by decide)).pad le_rfl
    (by decide : 3 * 2946 ≤ 2999989)
  exact (mainBlock.add hr (by decide)).direct (by decide) (by decide) (by decide)

/-- The fourth-root obstruction adds 1,277 gates to the earlier linear lower bound. -/
theorem trillion_price : 7667854 ≤ premium 1000000000000 ∧ premium 1000000000000 ≤ 7692258 := by
  have hr : Nat.sqrt 1000000000000 = 1000000 := Nat.sqrt_eq 1000000
  have hh := premium_uniform_lower (k := 1000000000000) (by rw [hr]; decide)
  rw [hr, show Nat.sqrt (14 * 1000000 - 1) = 3741 by decide +kernel] at hh
  have := trillion.payload_bound
  omega

/-- Even with free sign corrections and unlimited controls. -/
example {A G T : ℕ} (h : Relaxed 1000003008988 1000000000000 A G T) :
    3000010676842 ≤ G := by
  have := h.payload_bound
  have := trillion_price.1
  omega

/-- At most 16,662 further sites suffice to reach the exact
affine law with no deadline. -/
example {n A : ℕ} (hn : 1000003025650 ≤ n) (ha : n - 1000000000000 ≤ A) :
    leastGates n 1000000000000 A = n + 2000000000000 + premium 1000000000000 :=
  leastGates_compressed trillion_price.2
    ((by decide +kernel : 1000000000000 + allowance 1000000000000 7692258 ≤ 1000003025650).trans hn)
    ha

/-- Even with arbitrary interleaving, a trillion logical
qubits at this work price require all three resources. -/
theorem trillion_limits {n A T : ℕ}
    (h : Relaxed n 1000000000000 A (n + 2000000000000 + 7692258) T) :
    2998652 ≤ T ∧ 2998652 ≤ A ∧ 2998652 ≤ n - 1000000000000 :=
  h.resources_ge (b := 88904) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The interval contains the true optimum over lengths and
control counts, with a difference of 1,337 layers. -/
example : 2998652 ≤ depthAtPremium 1000000000000 7692258 ∧
    depthAtPremium 1000000000000 7692258 ≤ 2999989 := by
  obtain ⟨n, A, h⟩ := depthAtPremium_spec trillion_price.2
  refine ⟨(trillion_limits h.relaxed).1, ?_⟩
  exact Direct.depth_le (n := 1000003008988) (k := 1000000000000)
    (A := 3008988) (e := 7692258) trillion

end PairedLatinTests

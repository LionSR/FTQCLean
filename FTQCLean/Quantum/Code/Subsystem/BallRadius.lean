/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.BallVolume
import Mathlib.Data.Nat.Find

/-!
# The radius corresponding to a dimension

The integer radius of a nonzero subspace of n qubits is the largest
r ≤ n for which a binary Hamming ball of radius r has at most as many
basis vectors as the dimension of the subspace. This number depends
only on the dimension. The subspace need not be spanned by words.
-/

namespace Reliability.Harper

/-- The largest complete ball whose volume fits in g dimensions.
Use zero by convention if the space is zero. -/
def radius (n g : ℕ) : ℕ := Nat.findGreatest (fun r ↦ hammingBallCard 2 n r ≤ g) n

variable {n g m r : ℕ}

theorem volume_radius (n : ℕ) (hg : 0 < g) : hammingBallCard 2 n (radius n g) ≤ g :=
  Nat.findGreatest_spec (P := fun r ↦ hammingBallCard 2 n r ≤ g) (Nat.zero_le n)
    (by rw [hammingBallCard_zero]; exact hg)

theorem le_radius (hr : r ≤ n) (hg : hammingBallCard 2 n r ≤ g) : r ≤ radius n g :=
  Nat.le_findGreatest hr hg

theorem radius_mono (n : ℕ) (h : g ≤ m) : radius n g ≤ radius n m :=
  Nat.findGreatest_mono_left (fun _ hh ↦ hh.trans h) n

theorem under_half (hr : hammingBallCard 2 n r ≤ g) (hg : 2 * g ≤ 2 ^ n) :
    2 * r < n := by
  by_contra! hle
  have := half_lt hle
  omega

theorem radius_lt_half (hg : 0 < g) (h : 2 * g ≤ 2 ^ n) :
    2 * radius n g < n :=
  under_half (volume_radius n hg) h

theorem lt_next (hg : 0 < g) (h : 2 * g ≤ 2 ^ n) :
    g < hammingBallCard 2 n (radius n g + 1) := by
  have := radius_lt_half hg h
  by_contra! hle
  exact Nat.not_succ_le_self _ (le_radius (by omega) hle)

end Reliability.Harper

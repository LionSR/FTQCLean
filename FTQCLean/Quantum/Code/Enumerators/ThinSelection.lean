/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.PowerSelection
import FTQCLean.Quantum.Code.Enumerators.EvenSelection

/-!
# An additive supply of spare positions for exact zero sums

A new combination of the power-of-two and Krawtchouk arguments.
Remove multiples of a power of two, leaving a small final block
to be chosen on the shell of relative weight two fifths. The
number of spare positions depends only on the codimension, not on
the size of the ambient list.
-/

namespace F2

open Finset

variable {ι κ : Type*} [Fintype κ] {h : ℕ}

/-- Number of spare positions used by `selects_even`. -/
def spare (d : ℕ) := 3 * (20 * (d / 2 + 1) + d)

theorem spare_le (d : ℕ) : spare d ≤ 33 * d + 60 := by
  unfold spare
  omega

/-- Any list of `2h + 33d + 60` binary `d`-vectors has an exact
`2h`-element zero sum as soon as `h ≥ 20(⌊d/2⌋+1)`. -/
theorem selects_even (v : ι → κ → F2) (hd : 20 * (Fintype.card κ / 2 + 1) ≤ h) :
    Selects v (2 * h) (spare (Fintype.card κ)) := by
  let d := Fintype.card κ
  let k := Nat.log 2 (d + 1)
  let b := 2 ^ k
  let a := 20 * (d / 2 + 1)
  let r := (h - a) % b
  let q := (h - a) / b
  have hb : b ≤ d + 1 := Nat.pow_log_le_self 2 (by omega)
  have hr : r < b := Nat.mod_lt _ (by unfold b; positivity)
  have hh : r + b * q = h - a := Nat.mod_add_div _ _
  have hk : d < 2 ^ (k + 1) := lt_trans (Nat.lt_add_one d)
    (Nat.lt_pow_succ_log_self (by decide) _)
  have h₁ : Selects v (2 * (b * q)) d := selects_power v hk (by
    rw [pow_succ', ← mul_assoc]
    exact dvd_mul_right _ _)
  have h₂ : Selects v (2 * (a + r)) (3 * (a + r)) := by
    refine Selects.of_exact v fun s hs => ?_
    exact BinaryShell.select_exact (fun i : s => v i)
      (by rw [Fintype.card_coe, hs]; omega) (Nat.le_add_right a r)
  change a ≤ h at hd
  rw [show 2 * h = 2 * (b * q) + 2 * (a + r) by omega]
  change Selects v _ (3 * (a + d))
  exact (h₁.mono (by omega)).add (h₂.mono (by omega))

end F2

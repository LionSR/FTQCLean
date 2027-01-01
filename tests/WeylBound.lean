/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.WeylAdjacency

/-!
# Checks of the normalization of the Weyl bounds

The five-qubit example uses the intersection sizes of two balls of radius one.
For displacements of weights zero, one and two these sizes are sixteen, four and two.
The transform vanishes at weight four. The bound is two without any purity hypothesis.
-/

open Matrix Finset Module QuditPauli

namespace WeylBoundTest

private def ballPair (j : ℕ) : ℝ :=
  if j = 0 then 16 else if j = 1 then 4 else if j = 2 then 2 else 0

private abbrev Label := Symp (Fin 5) (ZMod 2)

private theorem ballPair_transform (x : Label) :
    weylFourier (fun y : Label => ballPair (Symp.weight y)) x =
      (16 - 4 * (Symp.weight x : ℝ)) ^ 2 / 1024 := by
  rw [weylFourier_weight, Fintype.card_fin]
  have hw : Symp.weight x ≤ 5 := by simpa using Symp.weight_le_card x
  generalize Symp.weight x = j at *
  interval_cases j <;> norm_num [sum_range_succ, ballPair, krawtchouk, Nat.choose]

example {Q : QCode (Fin 5 → ZMod 2)} (hQ : Q ≠ ⊥)
    (hd : QCode.DistGE (X := fun _ : Fin 5 => ZMod 2) Q 3) : finrank ℂ Q ≤ 2 := by
  have hb : (finrank ℂ Q : ℝ) ≤ 64 / (2 : ℝ) ^ Fintype.card (Fin 5) := by
    refine QCode.finrank_le_of_weylFourier (f := fun x => ballPair (Symp.weight x))
      (M := 64) hQ hd ?_ ?_ ?_ ?_
    · intro x
      rw [ballPair_transform]
      positivity
    · rw [ballPair_transform]
      norm_num
    · intro x hx
      simp [ballPair, show Symp.weight x ≠ 0 by omega, show Symp.weight x ≠ 1 by omega,
        show Symp.weight x ≠ 2 by omega]
    · intro x hx
      rw [ballPair_transform]
      generalize Symp.weight x = j at *
      interval_cases j <;> norm_num [ballPair]
  norm_num at hb
  exact_mod_cast hb

/-- A classical code attaining the bound on a one-site alphabet of composite dimension. -/
example : (Fintype.card (Symp (Fin 1) (ZMod 4)) : ℝ) =
    1 / weylFourier (fun x : Symp (Fin 1) (ZMod 4) => if x = 0 then 1 else 0) 0 := by
  rw [weylFourier_zero]
  norm_num [Symp, Fintype.card_fun, Fintype.card_sum, ZMod.card]

/-- With no required corrections, the whole two-ququart space attains the Hamming bound. -/
example : let Q : QCode (Fin 2 → ZMod 4) := ⊤
    finrank ℂ Q * QCode.quditVolume 4 0 2 = 4 ^ 2 := by
  let Q : QCode (Fin 2 → ZMod 4) := ⊤
  have hp : Q.IsQuditPure (2 * 0 + 1) := by
    intro j hj hw
    omega
  have hb := hp.quditHammingBound (show Q ≠ ⊥ from top_ne_bot)
  rw [Fintype.card_fin] at hb
  refine le_antisymm hb ?_
  simp [QCode.quditVolume, Module.finrank_fintype_fun_eq_card, ZMod.card]

end WeylBoundTest

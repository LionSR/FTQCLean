/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCSS

/-!
# Polynomial CSS code examples

Use seven distinct nonzero points in the prime field of order eleven.
Degree two gives one logical qudit and corrects an error at any one site.
The two endpoint degrees exercise the opposite distance constraints.
-/

open FTQCLean.AharonovBenOr Matrix

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def points : Fin 7 → ZMod 11 := fun i => (i.val + 1 : ℕ)
private theorem points_nonzero : ∀ i, points i ≠ 0 := by decide
private theorem points_injective : Function.Injective points := by decide

example : (polynomialCSS points points_nonzero 2).numLogical = 1 :=
  polynomialCSS_numLogical points points_nonzero points_injective (by decide)

example : (polynomialCSS points points_nonzero 2).distance = 3 :=
  polynomialCSS_distance points points_nonzero points_injective (by decide)

example : (polynomialCSS points points_nonzero 0).distance = 1 :=
  polynomialCSS_distance points points_nonzero points_injective (by decide)

example : (polynomialCSS points points_nonzero 6).distance = 1 :=
  polynomialCSS_distance points points_nonzero points_injective (by decide)

example : QCode.Corrects (polynomialCSS points points_nonzero 2).codeSpace
    (ManyBody.weightAtMostOperators (fun _ : Fin 7 => ZMod 11) 1 :
      Set (Matrix (Fin 7 → ZMod 11) (Fin 7 → ZMod 11) ℂ)) :=
  polynomialCSS_corrects_siteErrors points points_nonzero points_injective (by decide)

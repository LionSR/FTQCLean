/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.LogicalChoiCertificate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! # Phase and non-faithful-probe controls for the shared decoder seam -/

open Finset
open scoped BigOperators
open FTQCLean.LogicalChoiCertificate

namespace FTQCLean.AharonovBenOr.Tests

/-- A controlled Z in the retained syndrome frame. It passes population
tests in the logical computational basis, but not a faithful Choi test. -/
def hiddenPhase : Coeff Bool Bool Unit Unit :=
  fun _ (b, _) (a, s) => if b = a then if s && a then -1 else 1 else 0

example (a : Bool) : hiddenPhase () (a, ()) (a, false) = 1 := by
  simp [hiddenPhase]

example : hiddenPhase () (false, ()) (false, true) ≠
    hiddenPhase () (true, ()) (true, true) := by
  norm_num [hiddenPhase]

/-- A probe that never visits the bad sector misses the phase. -/
example : probeLeak (fun s : Bool => if s then 0 else 1) hiddenPhase = 0 := by
  norm_num [probeLeak, FTQCLean.LogicalChoiCertificate.residual, meanDiag, productCoeff,
    hiddenPhase, Fintype.sum_bool]

example : probeLeak (fun _ : Bool => (1 / 2 : ℝ)) hiddenPhase ≠ 0 := by
  intro h
  have he := coeff_eq_product_of_zero_on (fun _ : Bool => (1 / 2 : ℝ))
    (fun _ => by norm_num) hiddenPhase h (s := true) (by norm_num) () () false false
  norm_num [hiddenPhase, productCoeff, meanDiag, Fintype.sum_bool] at he

/-- The nonconstant monomials of the degree-two polynomial code on
evaluation points 1 through 7 determine the two phase syndromes. -/
def phaseSyndrome (z : Fin 7 → ZMod 11) : ZMod 11 × ZMod 11 :=
  let α (i : Fin 7) : ZMod 11 := (i.val + 1 : ℕ)
  (∑ i, α i * z i, ∑ i, α i ^ 2 * z i)

def shiftAt (i : Fin 7) (t : ZMod 11) : Fin 7 → ZMod 11 :=
  fun j => if j = i then t else 0

theorem phaseSyndrome_shiftAt (i : Fin 7) (t : ZMod 11) :
    phaseSyndrome (shiftAt i t) =
      (((i.val + 1 : ℕ) : ZMod 11) * t, ((i.val + 1 : ℕ) : ZMod 11) ^ 2 * t) := by
  simp [phaseSyndrome, shiftAt, mul_ite]

theorem phaseSyndrome_sub (x y : Fin 7 → ZMod 11) :
    phaseSyndrome (x - y) = phaseSyndrome x - phaseSyndrome y := by
  simp only [phaseSyndrome, Prod.sub_def, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- No gate fault: reverse phase propagation through transversal SUM
moves a target shift back onto the control. -/
def controlAfterSum : Fin 7 → ZMod 11 := shiftAt 0 3 - shiftAt 1 3

def radiusOneRepresentative : Fin 7 → ZMod 11 := shiftAt 2 (-1)

example : phaseSyndrome controlAfterSum = (8, 2) := by
  rw [controlAfterSum, phaseSyndrome_sub, phaseSyndrome_shiftAt, phaseSyndrome_shiftAt]
  decide

example : phaseSyndrome radiusOneRepresentative = phaseSyndrome controlAfterSum := by
  rw [radiusOneRepresentative, controlAfterSum, phaseSyndrome_sub,
    phaseSyndrome_shiftAt, phaseSyndrome_shiftAt, phaseSyndrome_shiftAt]
  decide

/-- Among the single-coordinate candidates the ambiguous syndrome
selects exactly the third coordinate and coefficient minus one. -/
example (i : Fin 7) (t : ZMod 11) (h : phaseSyndrome (shiftAt i t) = (8, 2)) :
    i = 2 ∧ t = -1 := by
  rw [phaseSyndrome_shiftAt] at h
  have ht : ∀ (j : Fin 7) (z : ZMod 11),
      (((j.val + 1 : ℕ) : ZMod 11) * z, ((j.val + 1 : ℕ) : ZMod 11) ^ 2 * z) = (8, 2) →
        j = 2 ∧ z = -1 := by decide
  exact ht i t h

/-- The correction leaves zero syndrome but logical Z exponent one. -/
example : phaseSyndrome (controlAfterSum - radiusOneRepresentative) = 0 ∧
    (∑ i : Fin 7, (controlAfterSum - radiusOneRepresentative) i) = 1 := by
  constructor
  · rw [phaseSyndrome_sub, radiusOneRepresentative, controlAfterSum, phaseSyndrome_sub,
      phaseSyndrome_shiftAt, phaseSyndrome_shiftAt, phaseSyndrome_shiftAt]
    decide
  · norm_num [controlAfterSum, radiusOneRepresentative, shiftAt, Pi.sub_apply, sum_sub_distrib]

end FTQCLean.AharonovBenOr.Tests

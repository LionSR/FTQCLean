/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.PhysicalRecordWitness

/-! Regression tests for signed chronological record interfaces. -/

open Finset Matrix
open scoped Matrix BigOperators ComplexOrder MatrixOrder
open FTQCLean.RecordChronology FTQCLean.HermitianRecordChronology
open FTQCLean.SignedExpansion

private def levels : ℕ → Type
  | 0 => ℝ
  | 1 => ℝ × ℝ
  | _ => ℝ

private instance (i : ℕ) : AddCommGroup (levels i) := by
  cases i with
  | zero => exact inferInstanceAs (AddCommGroup ℝ)
  | succ i =>
    cases i with
    | zero => exact inferInstanceAs (AddCommGroup (ℝ × ℝ))
    | succ i => exact inferInstanceAs (AddCommGroup ℝ)

private instance (i : ℕ) : Module ℝ (levels i) := by
  cases i with
  | zero => exact inferInstanceAs (Module ℝ ℝ)
  | succ i =>
    cases i with
    | zero => exact inferInstanceAs (Module ℝ (ℝ × ℝ))
    | succ i => exact inferInstanceAs (Module ℝ ℝ)

private def split : levels 0 →ₗ[ℝ] levels 1 :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod (-LinearMap.id)

private def selectSecond : levels 1 →ₗ[ℝ] levels 2 :=
  LinearMap.snd ℝ ℝ ℝ

private def schedule : ∀ i : Fin 2, Slot levels i :=
  Fin.cases split (Fin.cases selectSecond (fun i => False.elim (Nat.not_lt_zero _ i.isLt)))

-- The first step changes the interface; the second reads the signed branch.
example (x : ℝ) : eval levels 2 x schedule = -x := by
  rfl

private def overlaps : List (Finset (Fin 3)) := [{0, 1}, {1, 2}]

-- The shared time slot 1 occurs once in each support, including the intersection term.
example : witnessCoefficients overlaps ({0, 1} : Finset (Fin 3)) = 1 := by decide
example : witnessCoefficients overlaps ({1, 2} : Finset (Fin 3)) = 1 := by decide
example : witnessCoefficients overlaps (univ : Finset (Fin 3)) = -1 := by decide
example : witnessCoefficients overlaps ({1} : Finset (Fin 3)) = 0 := by decide

-- On a one-level reference+system with admissible jumps the *entire*
-- raw signed column has the linear physical bound, even for signed X.
example (L : Bool → Matrix (Fin 2) (Fin 2) ℂ)
    {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (h : ∑ o, (L o)ᴴ * L o ≤ p • 1)
    (X : Hermitian 2) :
    ∑ o, (traceGauge 2).size (sandwich (waitActual L o) X -
      sandwich (waitIdeal o) X) ≤ 2 * p * (traceGauge 2).size X :=
  waitRawBudget_le L h₀ h₁ h X

private def hideJump (i : Bool) (_ : Option Bool) : Bool := i

-- Classical routing may forget the jump outcome and retain only the old history.
example (L : Bool → Matrix (Fin 2) (Fin 2) ℂ) {p : ℝ}
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (h : ∑ o, (L o)ᴴ * L o ≤ p • 1)
    (x : Bool → Hermitian 2) :
    (Gauge.record fun _ : Bool => traceGauge 2).size
      (routedStep (m := 2) (n := 2) (fun _ => waitActual L) hideJump x -
        routedStep (m := 2) (n := 2) (fun _ => waitIdeal) hideJump x) ≤
      2 * p * (Gauge.record fun _ : Bool => traceGauge 2).size x :=
  routedStep_sub_le (m := 2) (n := 2) (fun _ => waitActual L) (fun _ => waitIdeal) hideJump (2 * p)
    (fun _ X => waitRawBudget_le L h₀ h₁ h X) x

-- The budget is imposed on the addressed factor, not on all spectators.
example {R : Type} [Finite R] [DecidableEq R] {u : ℕ} (e : Fin u ≃ R × Fin 2)
    (L : Bool → Matrix (Fin 2) (Fin 2) ℂ) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (h : ∑ o, (L o)ᴴ * L o ≤ p • 1) (X : Hermitian u) :
    ∑ o, (traceGauge u).size
      (sandwich (FTQCLean.KrausRecordTraceNorm.referenced e e (waitActual L o)) X -
        sandwich (FTQCLean.KrausRecordTraceNorm.referenced e e (waitIdeal o)) X) ≤
      2 * p * (traceGauge u).size X :=
  referencedWaitRawBudget_le e L h₀ h₁ h X

private noncomputable def deterministicReport (b : Bool) :
    (Unit → Hermitian 2) →ₗ[ℝ] (Bool → Hermitian 2) :=
  routedStep (fun _ _ : Unit => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ _ => b)

private theorem deterministicReport_apply (b j : Bool) (x : Unit → Hermitian 2) :
    deterministicReport b x j = if b = j then x () else 0 := by
  unfold deterministicReport routedStep
  simp only [stream_apply, routedColumn_apply]
  by_cases hb : b = j
  · simp [hb, Subtype.ext_iff]
  · simp [hb]

-- The quantum operation is the same in both runs. Flipping only the
-- physical report costs twice the signed block norm, not zero or once.
example (x : Unit → Hermitian 2) :
    (Gauge.record fun _ : Bool => traceGauge 2).size
      (deterministicReport false x - deterministicReport true x) =
      2 * (traceGauge 2).size (x ()) := by
  change (∑ j : Bool, (traceGauge 2).size
    (deterministicReport false x j - deterministicReport true x j)) = _
  rw [Fintype.sum_bool]
  simp only [deterministicReport_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    sub_zero, zero_sub]
  have h : (traceGauge 2).size (-x ()) = (traceGauge 2).size (x ()) := by
    change traceNorm (-(x ()).val) = traceNorm (x ()).val
    rw [← neg_one_smul ℂ, traceNorm_smul]
    simp
  rw [h, two_mul]

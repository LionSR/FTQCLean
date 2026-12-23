/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMHistories

/-! Regression checks for complete observation of live native records. -/

open Matrix FTQCLean.HermitianRecordChronology FTQCLean.RecordChronology
open FTQCLean.AharonovBenOr.NativeCleanStack
open FTQCLean.AharonovBenOr.NativeSUMSignedCut
open scoped BigOperators Matrix

noncomputable section

private def keepBit (a : ℂ) :
    (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Bool → ℂ) where
  toFun u x := if x.2 then a * u x.1 else 0
  map_add' u v := by ext x; cases hx : x.2 <;> simp [hx, mul_add]
  map_smul' c u := by ext x; simp [mul_left_comm]

private theorem keepBit_trace (u v : Fin 2 → ℂ) :
    (crossGram (keepBit 1 u) (keepBit 1 v)).trace = (dyad u v).trace := by
  simp [Matrix.trace, Matrix.diag, crossGram, dyad, keepBit]

example (X : Bool → Hermitian 2) :
    (traceGauge 2).size (decodeRecord (keepBit 1) X) ≤
      (Gauge.record fun _ : Bool => traceGauge 2).size X :=
  decodeRecord_contracts (keepBit 1) keepBit_trace X

example (u : Fin 2 → ℂ) :
    (decodeRecord (keepBit 1) (fun _ : Unit => pureBlock u)).val = dyad u u := by
  rw [decodeRecord_pure]
  ext i j
  simp [crossGram, dyad, keepBit]

example (u : Fin 2 → ℂ) :
    decodeRecord (keepBit 1) (fun o : Bool => pureBlock (if o then u else 0)) =
      decodeRecord (keepBit 1) (fun _ : Unit => pureBlock u) := by
  apply Subtype.ext
  rw [decodeRecord_pure, decodeRecord_pure]
  ext i j
  simp [crossGram, keepBit]

/-- First outcome controls whether the second slot preserves or erases
the unnormalized amplitude. Both resulting history leaves remain present. -/
example (u : Fin 2 → ℂ) :
    routedStep (fun h : Unit × Bool => fun _ : Unit =>
        if h.2 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) Prod.mk
      (routedStep (fun _ : Unit => fun _ : Bool => (1 : Matrix (Fin 2) (Fin 2) ℂ)) Prod.mk
        (fun _ => pureBlock u)) (((), false), ()) =
      pureBlock (0 : Fin 2 → ℂ) := by
  rw [routedStep_two_full_histories]
  simp

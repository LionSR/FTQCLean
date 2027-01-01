/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.FlaggedGate

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.Regression.FlaggedGate

open HermitianRecordChronology KrausRecordTraceNorm

example (U : Matrix (Fin 3) (Fin 2) ℂ) (L : Bool → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : Uᴴ * U = 1) (hL : ∑ o, (L o)ᴴ * L o ≤ 1) :
    ∑ o, (gateActual U L o)ᴴ * gateActual U L o = 1 :=
  gateActual_complete U L hU hL

example (U : Matrix (Fin 3) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
    ∑ o : Option Bool, (gateIdeal U o)ᴴ * gateIdeal U o = 1 :=
  gateIdeal_complete U hU

example (i : Fin 4 ≃ Bool × Fin 2) (j : Fin 6 ≃ Bool × Fin 3)
    (U : Matrix (Fin 3) (Fin 2) ℂ) (L : Bool → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : Uᴴ * U = 1) (hL : ∑ o, (L o)ᴴ * L o ≤ (1 / 4 : ℝ) • 1)
    (X : Hermitian 4) :
    ∑ o, (traceGauge 6).size (sandwich (referenced i j (gateActual U L o)) X -
      sandwich (referenced i j (gateIdeal U o)) X) ≤ (1 / 2 : ℝ) * (traceGauge 4).size X := by
  convert referencedGateRawBudget_le i j U L hU (by norm_num) (by norm_num) hL X using 1
  norm_num

example (U : Matrix (Fin 3) (Fin 2) ℂ) : gateIdeal (O := Bool) U (some true) = 0 := by
  simp [gateIdeal, waitIdeal]

example (U : Matrix (Fin 3) (Fin 2) ℂ) : gateIdeal (O := Bool) U none = U := by
  simp [gateIdeal, waitIdeal]


end FTQCLean.Regression.FlaggedGate

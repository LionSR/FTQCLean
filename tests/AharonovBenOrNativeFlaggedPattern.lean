/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.FlaggedHistories

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.NativeFlaggedPattern.Regression

open AddressedFaultSupport HermitianRecordChronology
open ManyBody (Config)

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] (g : Gate X)

example : LocalFamily.alignedLabel (O := Bool) false () =
    LocalFamily.alignedLabel (O := Bool) true none := rfl

example (L : LocalFamily g Bool) : L.raw false (some true) = 0 := rfl

example (L : LocalFamily g Bool) : L.replacement none ∈ ManyBody.supportedOperators X g.ports :=
  L.replacement_supported none

example (L : LocalFamily g Bool) (hm : L.mass = 1) : L.replacement none = 0 := by
  simp [LocalFamily.replacement, hm]

example (L : LocalFamily g Bool) (hm : L.mass = 0) : L.replacement none = g.op := by
  simp [LocalFamily.replacement, hm]

example (L : LocalFamily g (Fin 3)) :
    ∑ o, (L.replacement o)ᴴ * L.replacement o = 1 := L.replacement_complete

example (L : LocalFamily g Bool) {m : ℕ} (e : Fin m ≃ Config X)
    {u : ℕ} (i : Fin u ≃ Bool × Fin m) (Y : Hermitian u) :
    ∑ o, (traceGauge u).size
      (sandwich (KrausRecordTraceNorm.referenced i i ((L.raw true o).submatrix e e)) Y -
      sandwich (KrausRecordTraceNorm.referenced i i ((L.raw false o).submatrix e e)) Y) ≤
      2 * L.mass * (traceGauge u).size Y :=
  L.raw_budget_at e true i Y

end FTQCLean.AharonovBenOr.NativeFlaggedPattern.Regression

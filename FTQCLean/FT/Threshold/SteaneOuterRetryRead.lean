/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterRetryLayout
import FTQCLean.FT.Threshold.SteaneOuterResidentRead

/-! # Destructive read of the delivered zero or plus preparation

Append the 49 ideal QICLean leaf measurements in the matching basis.
Each fixed factory and EC transcript retains its complex coefficient.
The one-charge release guarantee suffices for a correct displayed eigenbit. -/

open Matrix Finset QuantumCircuit Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Syndrome.Extraction Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer.Retry

private theorem clean_read (a : Axis) :
    BareRead.Nested.readTwice a 1 = piKron fun _ : Wire => basisBlock a := by
  have one : Bare.matrix 1 = 1 := by
    ext x y
    simp [Bare.matrix,Matrix.one_apply,funext_iff]
  apply congrArg piKron
  funext j
  ext m x
  unfold BareRead.Nested.rows BareRead.circuit
  rw [Matrix.of_apply,Circuit.kraus_ofLayer]
  unfold BareRead.layer
  rw [Layer.kraus_ofOnsite]
  change (∏ i, (BareRead.basis a * Bare.matrix 1) (m i) (x i)) = _
  simp [one,basisBlock,piKron_apply]

end Steane713.Ancilla.Preparation.Outer.Retry

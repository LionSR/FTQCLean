/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.MemoryError

/-!
# The CSS code of an extraction schedule

An extraction schedule `CSSExtraction.Sched V` lists, for every `X` check and every `Z` check,
the qubits it touches in each time slot; its check vectors are `Sched.hX a` and `Sched.hZ b`. A
memory (`TVExtraction.IsMemory`) asks that these checks commute and that the logical operators
commute with the `X` checks. This file gives the `CSSCode` of such a schedule, so that the facts
proved for `CSSCode` apply to the memories of `FTQCLean.FT.CircuitMemory`.

## Main definitions

* `CSSExtraction.Sched.checkX`, `checkZ`: the check matrices of a schedule.
* `CSSExtraction.Sched.toCSSCode`: the CSS code of a schedule whose checks commute.
* `TVExtraction.IsMemory.toCSSCode`: the CSS code of a memory.

## Main statements

* `TVExtraction.IsMemory.zL_mem_C_X_dual`: the logical operators of a memory commute with its
  `X` checks.
-/

open Matrix

namespace CSSExtraction.Sched

variable {V : Type} [Fintype V] [DecidableEq V] (S : Sched V)

/-- The `X` check matrix of a schedule: row `a` is the check vector `S.hX a`. -/
def checkX : Matrix (Fin S.nX) V F2 := Matrix.of S.hX

/-- The `Z` check matrix of a schedule: row `b` is the check vector `S.hZ b`. -/
def checkZ : Matrix (Fin S.nZ) V F2 := Matrix.of S.hZ

/-- The checks commute exactly when the check matrices are orthogonal. -/
theorem checkX_mul_checkZ_transpose_eq_zero {S : Sched V} (h : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) :
    S.checkX * S.checkZᵀ = 0 := by
  ext a b
  exact h a b

/-- **The CSS code of a schedule whose checks commute.** -/
def toCSSCode (h : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) : CSSCode V :=
  CSSCode.ofCheck S.checkX S.checkZ (checkX_mul_checkZ_transpose_eq_zero h)

@[simp] theorem toCSSCode_C_X (h : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) :
    (S.toCSSCode h).C_X = LinearCode.ofGenerator S.checkX := rfl

@[simp] theorem toCSSCode_C_Z (h : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) :
    (S.toCSSCode h).C_Z = LinearCode.ofGenerator S.checkZ := rfl

end CSSExtraction.Sched

namespace TVExtraction

variable {V : Type} [DecidableEq V] [Fintype V] {O : Type}
  {sh : CSSExtraction.Sched V} {zL : O → V → F2} {cX cZ : ℕ}

/-- **The CSS code of a memory**: the CSS code of its schedule. -/
def IsMemory.toCSSCode (h : IsMemory sh zL cX cZ) : CSSCode V :=
  sh.toCSSCode h.orth

/-- The logical operators of a memory commute with its `X` checks. -/
theorem IsMemory.zL_mem_C_X_dual (h : IsMemory sh zL cX cZ) (o : O) :
    zL o ∈ h.toCSSCode.C_X.dual := by
  rw [IsMemory.toCSSCode, CSSExtraction.Sched.toCSSCode_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext a
  exact h.logical o a

end TVExtraction

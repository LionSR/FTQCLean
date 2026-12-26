/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.CSSReindex

/-!
# Composing relabellings of CSS codes

Relabelling the qubits of a CSS code (`CSSCode.reindex`) along the identity does nothing, and
relabelling twice is relabelling along the composite bijection. These are the two laws used to
chain several identifications of a code with relabelled presentations.

## Main results

* `CSSCode.reindex_refl`: relabelling along the identity.
* `CSSCode.reindex_reindex`: relabelling along `e` and then `f` is relabelling along
  `e.trans f`.
* `CSSCode.eq_reindex_iff`: moving a relabelling to the other side of an equation.
-/

namespace CSSCode

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Relabelling the qubits along the identity gives the same code. -/
@[simp] theorem reindex_refl (C : CSSCode ι) : C.reindex (Equiv.refl ι) = C := by
  ext <;> rfl

/-- Relabelling along `e` and then along `f` is relabelling along the composite `e.trans f`. -/
@[simp] theorem reindex_reindex (e : ι ≃ κ) (f : κ ≃ μ) (C : CSSCode ι) :
    (C.reindex e).reindex f = C.reindex (e.trans f) := by
  ext <;> rfl

/-- A code is the relabelling of `D` along `e` exactly when `D` is its relabelling along
`e.symm`. -/
theorem eq_reindex_iff {e : ι ≃ κ} {C : CSSCode κ} {D : CSSCode ι} :
    C = D.reindex e ↔ C.reindex e.symm = D := by
  constructor
  · rintro rfl
    rw [reindex_reindex, Equiv.self_trans_symm, reindex_refl]
  · rintro rfl
    rw [reindex_reindex, Equiv.symm_trans_self, reindex_refl]

end CSSCode

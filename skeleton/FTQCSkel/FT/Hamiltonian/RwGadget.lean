/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillFactory

/-!
# The 15-to-1 gadget with two bad inputs, on a branch that one bad input can produce

The gadget of one round of distillation outputs `|T⟩` on every branch when all its magic inputs
but one are in `|T⟩` (`DistillTower.gadget_facT`). This file adds the two facts about the
syndrome that the record-conditional correctness of a factory needs.

* With all inputs but `j` in `|T⟩`, a branch of nonzero amplitude has syndrome `0` or the
  label of `j`: a deviation of the input `j` is a phase error on the code qubit `j`.
* With all inputs but `j₁` and `j₂` in `|T⟩`, a branch of syndrome `0` or the label of `j₁`
  still outputs `|T⟩`: of the four components of the input (no error, an error at `j₁`, at
  `j₂`, at both), only one has that syndrome, and the gadget corrects it.

## Main statements

* `DistillTower.gadget_synR_of_ne_zero`: the syndromes of the branches of one bad input.
* `DistillTower.gadget_facT_two`: the output on such a branch with two bad inputs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4 (the 15-qubit code, distillation of `|T⟩`), Section 13.5 (malignant sets).
-/

open Matrix Finset

namespace DistillTower

open CSSTower HTower STower ATower MTower MagicTwirl GateTeleportation DistillCircuit DistillCorrect

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

variable {R : Type} [Fintype R] [DecidableEq R]

-- SKEL unit=g15.rw_gadget size=M route=gadget_input, gadget_apply, summand_eq; ncnt is 0 elsewhere
/-- **The syndromes that one bad input can produce**: if all magic inputs of the gadget but `j`
are in `|T⟩` and the teleportation corrections are those of the branch `m`, then the branch has
amplitude `0` unless its syndrome is `0` or the label of `j`. -/
theorem gadget_synR_of_ne_zero (v : (DQ R → F2) → ℂ) (j : Q15)
    (h : ∀ p, p ≠ j → FacT v (.mag p)) (r m : DL → Bool) (hr : ∀ p, r (.mz p) = m (.mz p))
    (hk : kr 0 r m DistillCircuit.prog *ᵥ v ≠ 0) : synR m = 0 ∨ synR m = j.val := by
  sorry

-- SKEL unit=g15.rw_gadget size=L route=two-input summand_eq and sum_syndrome; four syndromes
/-- **The gadget with two bad inputs, on a branch of one of them**: if all magic inputs but
`j₁` and `j₂` are in `|T⟩`, the corrections are those of the branch `m`, and the syndrome of
`m` is `0` or the label of `j₁`, then the output qubit is in `|T⟩`. -/
theorem gadget_facT_two (v : (DQ R → F2) → ℂ) (j₁ j₂ : Q15)
    (h : ∀ p, p ≠ j₁ → p ≠ j₂ → FacT v (.mag p)) (r m : DL → Bool)
    (hr : ∀ p, r (.mz p) = m (.mz p)) (hs : synR r = synR m)
    (h0 : synR m = 0 ∨ synR m = j₁.val) :
    FacT (kr 0 r m DistillCircuit.prog *ᵥ v) (.info 0) := by
  sorry

end DistillTower

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.Gadgets

/-!
# Well-formedness of the gadgets of the Steane code

The preparation fragments (`Steane.prepWF_prep0`, `Steane.prepWF_prepPlus`) and the error
correction (`Steane.ecWF`) of the Steane code are well formed (Gottesman, Definition 10.1), checked
by the kernel on the lists of the kinds of the operations on each qubit
(`Frag.qubitWF_iff_touching`, `Frag.pairwise_iff_touching`). The transversal fragments are well
formed by the generic `CSS.isWellFormed`.

## Main statements

* `FTQCLean.Tower.Steane.prepWF_prep0`, `FTQCLean.Tower.Steane.prepWF_prepPlus`: the
  preparations are well formed.
* `FTQCLean.Tower.Steane.ecWF`: error correction is well formed.
-/

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The preparation fragments -/

theorem prep0_anc (a : Fin 14) : (numFrag .prep0).QubitWF (.inr a) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert a; decide +kernel

theorem prep0_data (x : Fin Kind.prep0.arity × Fin 7) :
    (numFrag .prep0).order.Pairwise fun l l' => .inl x ∈ ((numFrag .prep0).op l).support →
      .inl x ∈ ((numFrag .prep0).op l').support →
        Kind.MayPrecede ((numFrag .prep0).op l).kind ((numFrag .prep0).op l').kind := by
  rw [Frag.pairwise_iff_touching]; unfold Kind.MayPrecede; revert x; decide +kernel

theorem prep0_first (x : Fin Kind.prep0.arity × Fin 7) : ∃ l,
    (numFrag .prep0).order.find? (fun l => .inl x ∈ ((numFrag .prep0).op l).support) =
      some l ∧ ((numFrag .prep0).op l).kind.IsPrep := by
  revert x; decide +kernel

theorem prep0_not_meas (l : (numFrag .prep0).Loc) (x : Fin Kind.prep0.arity × Fin 7) :
    .inl x ∈ ((numFrag .prep0).op l).support → ¬((numFrag .prep0).op l).kind.IsMeas := by
  revert l x; decide +kernel

/-- **The preparation of `|0̄⟩` is well formed.** -/
theorem prepWF_prep0 : (numFrag .prep0).PrepWF :=
  ⟨prep0_anc, prep0_data, prep0_first, prep0_not_meas⟩

theorem prepPlus_anc (a : Fin 14) : (numFrag .prepPlus).QubitWF (.inr a) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert a; decide +kernel

theorem prepPlus_data (x : Fin Kind.prepPlus.arity × Fin 7) :
    (numFrag .prepPlus).order.Pairwise fun l l' => .inl x ∈ ((numFrag .prepPlus).op l).support →
      .inl x ∈ ((numFrag .prepPlus).op l').support →
        Kind.MayPrecede ((numFrag .prepPlus).op l).kind ((numFrag .prepPlus).op l').kind := by
  rw [Frag.pairwise_iff_touching]; unfold Kind.MayPrecede; revert x; decide +kernel

theorem prepPlus_first (x : Fin Kind.prepPlus.arity × Fin 7) : ∃ l,
    (numFrag .prepPlus).order.find? (fun l => .inl x ∈ ((numFrag .prepPlus).op l).support) =
      some l ∧ ((numFrag .prepPlus).op l).kind.IsPrep := by
  revert x; decide +kernel

theorem prepPlus_not_meas (l : (numFrag .prepPlus).Loc) (x : Fin Kind.prepPlus.arity × Fin 7) :
    .inl x ∈ ((numFrag .prepPlus).op l).support → ¬((numFrag .prepPlus).op l).kind.IsMeas := by
  revert l x; decide +kernel

/-- **The preparation of `|+̄⟩` is well formed.** -/
theorem prepWF_prepPlus : (numFrag .prepPlus).PrepWF :=
  ⟨prepPlus_anc, prepPlus_data, prepPlus_first, prepPlus_not_meas⟩

/-! ### Error correction -/

theorem ec_anc (e : Fin 35) : ecFrag.QubitWF (.inr e) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert e; decide +kernel

theorem ec_data (l : ecFrag.Loc) (b : Fin 7) :
    .inl b ∈ (ecFrag.op l).support → ¬(ecFrag.op l).kind.IsPrep ∧ ¬(ecFrag.op l).kind.IsMeas := by
  revert l b; decide +kernel

/-- **Error correction is well formed.** -/
theorem ecWF : ecFrag.ECWF := ⟨ec_anc, ec_data⟩

end FTQCLean.Tower.Steane

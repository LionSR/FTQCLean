/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Gate
import FTQCLean.FT.Tower.WellFormedTransversal

/-!
# Well-formedness of the gadgets of the Steane code

The gadgets of the Steane code (`FTQCLean.Tower.Steane.steane`) are well formed in the sense of
`FTQCLean.Tower.Gadgets.IsWellFormed` (Gottesman, Definition 10.1), through the generic reduction
`Gadgets.isWellFormed_of_transversal`: the preparation fragments (`Steane.prepWF_prep0`,
`Steane.prepWF_prepPlus`) and error correction (`Steane.ecWF`) are checked by the kernel, on the
lists of the kinds of the operations on each qubit (`Frag.qubitWF_iff_touching`,
`Frag.pairwise_iff_touching`); for the other gate fragments only transversality, the kinds of
the instructions, and the disjointness of the measured qubits are checked.

## Main statements

* `FTQCLean.Tower.Steane.steane_isWellFormed`: the gadgets are well formed.
-/

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The preparation fragments -/

theorem prep0_anc (a : Fin 14) : (gateFrag .prep0).QubitWF (.inr a) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert a; decide +kernel

theorem prep0_data (x : Fin Kind.prep0.arity × Fin 7) :
    (gateFrag .prep0).order.Pairwise fun l l' => .inl x ∈ ((gateFrag .prep0).op l).support →
      .inl x ∈ ((gateFrag .prep0).op l').support →
        Kind.MayPrecede ((gateFrag .prep0).op l).kind ((gateFrag .prep0).op l').kind := by
  rw [Frag.pairwise_iff_touching]; unfold Kind.MayPrecede; revert x; decide +kernel

theorem prep0_first (x : Fin Kind.prep0.arity × Fin 7) : ∃ l,
    (gateFrag .prep0).order.find? (fun l => .inl x ∈ ((gateFrag .prep0).op l).support) =
      some l ∧ ((gateFrag .prep0).op l).kind.IsPrep := by
  revert x; decide +kernel

theorem prep0_not_meas (l : (gateFrag .prep0).Loc) (x : Fin Kind.prep0.arity × Fin 7) :
    .inl x ∈ ((gateFrag .prep0).op l).support → ¬((gateFrag .prep0).op l).kind.IsMeas := by
  revert l x; decide +kernel

/-- **The preparation of `|0̄⟩` is well formed.** -/
theorem prepWF_prep0 : (gateFrag .prep0).PrepWF :=
  ⟨prep0_anc, prep0_data, prep0_first, prep0_not_meas⟩

theorem prepPlus_anc (a : Fin 14) : (gateFrag .prepPlus).QubitWF (.inr a) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert a; decide +kernel

theorem prepPlus_data (x : Fin Kind.prepPlus.arity × Fin 7) :
    (gateFrag .prepPlus).order.Pairwise fun l l' => .inl x ∈ ((gateFrag .prepPlus).op l).support →
      .inl x ∈ ((gateFrag .prepPlus).op l').support →
        Kind.MayPrecede ((gateFrag .prepPlus).op l).kind ((gateFrag .prepPlus).op l').kind := by
  rw [Frag.pairwise_iff_touching]; unfold Kind.MayPrecede; revert x; decide +kernel

theorem prepPlus_first (x : Fin Kind.prepPlus.arity × Fin 7) : ∃ l,
    (gateFrag .prepPlus).order.find? (fun l => .inl x ∈ ((gateFrag .prepPlus).op l).support) =
      some l ∧ ((gateFrag .prepPlus).op l).kind.IsPrep := by
  revert x; decide +kernel

theorem prepPlus_not_meas (l : (gateFrag .prepPlus).Loc) (x : Fin Kind.prepPlus.arity × Fin 7) :
    .inl x ∈ ((gateFrag .prepPlus).op l).support → ¬((gateFrag .prepPlus).op l).kind.IsMeas := by
  revert l x; decide +kernel

/-- **The preparation of `|+̄⟩` is well formed.** -/
theorem prepWF_prepPlus : (gateFrag .prepPlus).PrepWF :=
  ⟨prepPlus_anc, prepPlus_data, prepPlus_first, prepPlus_not_meas⟩

/-! ### Error correction -/

theorem ec_anc (e : Fin 35) : ecFrag.QubitWF (.inr e) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert e; decide +kernel

theorem ec_data (l : ecFrag.Loc) (b : Fin 7) :
    .inl b ∈ (ecFrag.op l).support → ¬(ecFrag.op l).kind.IsPrep ∧ ¬(ecFrag.op l).kind.IsMeas := by
  revert l b; decide +kernel

/-- **Error correction is well formed.** -/
theorem ecWF : ecFrag.ECWF := ⟨ec_anc, ec_data⟩

/-! ### The transversal fragments -/

/-- The measurement fragments are transversal. -/
theorem isTransversal_meas (k : Kind) (hk : k.IsMeas) : (gateFrag k).IsTransversal := by
  unfold Frag.IsTransversal
  cases k <;> first | exact absurd hk id | decide +kernel

/-- The gate fragments other than preparations are transversal. -/
theorem isTransversal_gate' (k : Kind) (hk : ¬k.IsPrep) : (gateFrag k).IsTransversal := by
  by_cases hm : k.IsMeas
  · exact isTransversal_meas k hm
  · exact isTransversal_gate k hm hk

/-- The kinds of the instructions of the gate fragments other than preparations. -/
theorem kind_gateOps (k : Kind) (hk : ¬k.IsPrep) :
    ∀ o ∈ gateOps k, ¬o.kind.IsPrep ∧ (¬k.IsMeas → ¬o.kind.IsMeas) := by
  revert hk; cases k <;> decide

/-- The measured qubits of a measurement fragment are pairwise distinct. -/
theorem disjoint_meas (k : Kind) (hk : k.IsMeas) : (gateFrag k).order.Pairwise fun l l' =>
    ∀ q, q ∈ ((gateFrag k).op l).support → q ∉ ((gateFrag k).op l').support := by
  cases k <;> first | exact absurd hk id | decide +kernel

/-- **The gadgets of the Steane code are well formed.** -/
theorem steane_isWellFormed : steane.IsWellFormed :=
  steane.isWellFormed_of_transversal
    (fun k hk => by cases k <;> first | exact absurd hk id | exact prepWF_prep0 |
      exact prepWF_prepPlus)
    ecWF isTransversal_gate'
    (fun k hk l => kind_gateOps k hk _ (List.getElem_mem _)) disjoint_meas

end FTQCLean.Tower.Steane

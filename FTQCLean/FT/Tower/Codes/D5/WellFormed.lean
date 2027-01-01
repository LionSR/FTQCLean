/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.ECFrag

/-!
# Well-formedness of the `[[17, 1, 5]]` fragments

The verified preparations `D5.zeroFrag`, `D5.plusFrag` (`D5.prepWF_zero`, `D5.prepWF_plus`) and
error correction `D5.ecFrag` (`D5.ecWF`) are well formed (Gottesman, Definition 10.1), checked by
the kernel on the lists of the kinds of the operations on each qubit
(`Frag.qubitWF_iff_touching`, `Frag.pairwise_iff_touching`), as for the Steane code. The
transversal fragments are well formed by the generic `CSS.isWellFormed`. The module elaborates
its kernel decisions one after another (`Elab.async false`), so that their memory does not add
up.

## Main statements

* `FTQCLean.Tower.D5.prepWF_zero`, `FTQCLean.Tower.D5.prepWF_plus`, `FTQCLean.Tower.D5.ecWF`.
-/

set_option Elab.async false

namespace FTQCLean.Tower.D5

/-! ### The preparation fragments -/

theorem wf_zero_anc (a : Fin 51) : zeroFrag.QubitWF (.inr a) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert a; decide +kernel

theorem wf_zero_data (x : Fin 1 × Fin 17) :
    zeroFrag.order.Pairwise fun l l' => .inl x ∈ (zeroFrag.op l).support →
      .inl x ∈ (zeroFrag.op l').support →
        Kind.MayPrecede (zeroFrag.op l).kind (zeroFrag.op l').kind := by
  rw [Frag.pairwise_iff_touching]; unfold Kind.MayPrecede; revert x; decide +kernel

theorem wf_zero_first (x : Fin 1 × Fin 17) : ∃ l,
    zeroFrag.order.find? (fun l => .inl x ∈ (zeroFrag.op l).support) = some l ∧
      (zeroFrag.op l).kind.IsPrep := by
  revert x; decide +kernel

theorem wf_zero_not_meas (l : zeroFrag.Loc) (x : Fin 1 × Fin 17) :
    .inl x ∈ (zeroFrag.op l).support → ¬(zeroFrag.op l).kind.IsMeas := by
  revert l x; decide +kernel

/-- **The verified preparation of `|0̄⟩` is well formed.** -/
theorem prepWF_zero : zeroFrag.PrepWF :=
  ⟨wf_zero_anc, wf_zero_data, wf_zero_first, wf_zero_not_meas⟩

theorem wf_plus_anc (a : Fin 51) : plusFrag.QubitWF (.inr a) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert a; decide +kernel

theorem wf_plus_data (x : Fin 1 × Fin 17) :
    plusFrag.order.Pairwise fun l l' => .inl x ∈ (plusFrag.op l).support →
      .inl x ∈ (plusFrag.op l').support →
        Kind.MayPrecede (plusFrag.op l).kind (plusFrag.op l').kind := by
  rw [Frag.pairwise_iff_touching]; unfold Kind.MayPrecede; revert x; decide +kernel

theorem wf_plus_first (x : Fin 1 × Fin 17) : ∃ l,
    plusFrag.order.find? (fun l => .inl x ∈ (plusFrag.op l).support) = some l ∧
      (plusFrag.op l).kind.IsPrep := by
  revert x; decide +kernel

theorem wf_plus_not_meas (l : plusFrag.Loc) (x : Fin 1 × Fin 17) :
    .inl x ∈ (plusFrag.op l).support → ¬(plusFrag.op l).kind.IsMeas := by
  revert l x; decide +kernel

/-- **The verified preparation of `|+̄⟩` is well formed.** -/
theorem prepWF_plus : plusFrag.PrepWF :=
  ⟨wf_plus_anc, wf_plus_data, wf_plus_first, wf_plus_not_meas⟩

/-! ### Error correction -/

/-- The ancillas `0 ≤ e < 34` of error correction. -/
theorem wf_ec_anc₀ (e : Fin 136) (h : e.val < 34) : ecFrag.QubitWF (.inr e) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert e; decide +kernel

/-- The ancillas `34 ≤ e < 68` of error correction. -/
theorem wf_ec_anc₁ (e : Fin 136) (h₁ : 34 ≤ e.val) (h₂ : e.val < 68) :
    ecFrag.QubitWF (.inr e) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert e; decide +kernel

/-- The ancillas `68 ≤ e < 102` of error correction. -/
theorem wf_ec_anc₂ (e : Fin 136) (h₁ : 68 ≤ e.val) (h₂ : e.val < 102) :
    ecFrag.QubitWF (.inr e) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert e; decide +kernel

/-- The ancillas `102 ≤ e < 136` of error correction. -/
theorem wf_ec_anc₃ (e : Fin 136) (h : 102 ≤ e.val) : ecFrag.QubitWF (.inr e) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert e; decide +kernel

theorem wf_ec_anc (e : Fin 136) : ecFrag.QubitWF (.inr e) := by
  by_cases h₁ : e.val < 34
  · exact wf_ec_anc₀ e h₁
  by_cases h₂ : e.val < 68
  · exact wf_ec_anc₁ e (by omega) h₂
  by_cases h₃ : e.val < 102
  · exact wf_ec_anc₂ e (by omega) h₃
  · exact wf_ec_anc₃ e (by omega)

theorem wf_ec_data (l : ecFrag.Loc) (b : Fin 17) :
    .inl b ∈ (ecFrag.op l).support →
      ¬(ecFrag.op l).kind.IsPrep ∧ ¬(ecFrag.op l).kind.IsMeas := by
  revert l b; decide +kernel

/-- **Error correction is well formed.** -/
theorem ecWF : ecFrag.ECWF := ⟨wf_ec_anc, wf_ec_data⟩

end FTQCLean.Tower.D5

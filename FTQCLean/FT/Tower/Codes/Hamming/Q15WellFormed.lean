/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15Rules

/-!
# Well-formedness of the code-specific fragments of `Q_4`

The preparation fragments (`Q15.prepWF_zero`, `Q15.prepWF_plus`) and the error-correction
fragment (`Q15.ecWF`) of the `[[15, 7, 3]]` quantum Hamming code `Q_4` are well formed
(Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1), checked by
the kernel on the lists of the kinds of the operations on each qubit
(`Frag.qubitWF_iff_touching`, `Frag.pairwise_iff_touching`), as for the Steane code
(`FTQCLean.FT.Tower.Codes.Steane.WellFormed`). The ancillas of error correction are checked in three
slices of thirty qubits each, to bound the memory of the kernel.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.prepWF_zero`, `FTQCLean.Tower.Hamming.Q15.prepWF_plus`: the
  preparations are well formed.
* `FTQCLean.Tower.Hamming.Q15.ecWF`: error correction is well formed.
-/

set_option Elab.async false

namespace FTQCLean.Tower.Hamming.Q15

open _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### The preparation of `|0̄…0̄⟩` -/

set_option maxRecDepth 100000 in
/-- The ancillas of the preparation of `|0̄…0̄⟩` are well formed. -/
theorem prepZero_anc (a : Fin 30) : (prepZeroFrag 4 hn).QubitWF (.inr a) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert a; decide +kernel

set_option maxRecDepth 100000 in
/-- The operations on a data qubit of the preparation of `|0̄…0̄⟩` may follow each other. -/
theorem prepZero_data (x : Fin 1 × Fin 15) :
    (prepZeroFrag 4 hn).order.Pairwise fun l l' => .inl x ∈ ((prepZeroFrag 4 hn).op l).support →
      .inl x ∈ ((prepZeroFrag 4 hn).op l').support →
        Kind.MayPrecede ((prepZeroFrag 4 hn).op l).kind ((prepZeroFrag 4 hn).op l').kind := by
  rw [Frag.pairwise_iff_touching]; unfold Kind.MayPrecede; revert x; decide +kernel

set_option maxRecDepth 100000 in
/-- Every data qubit of the preparation of `|0̄…0̄⟩` is first prepared. -/
theorem prepZero_first (x : Fin 1 × Fin 15) : ∃ l,
    (prepZeroFrag 4 hn).order.find? (fun l => .inl x ∈ ((prepZeroFrag 4 hn).op l).support) =
      some l ∧ ((prepZeroFrag 4 hn).op l).kind.IsPrep := by
  revert x; decide +kernel

set_option maxRecDepth 100000 in
/-- No data qubit of the preparation of `|0̄…0̄⟩` is measured. -/
theorem prepZero_not_meas (l : (prepZeroFrag 4 hn).Loc) (x : Fin 1 × Fin (blockLen 4)) :
    .inl x ∈ ((prepZeroFrag 4 hn).op l).support → ¬((prepZeroFrag 4 hn).op l).kind.IsMeas := by
  revert l x; decide +kernel

/-- **The preparation of `|0̄…0̄⟩` of `Q_4` is well formed.** -/
theorem prepWF_zero : data.prepZero.PrepWF :=
  ⟨prepZero_anc, prepZero_data, prepZero_first, prepZero_not_meas⟩

/-! ### The preparation of `|+̄…+̄⟩` -/

set_option maxRecDepth 100000 in
/-- The ancillas of the preparation of `|+̄…+̄⟩` are well formed. -/
theorem prepPlus_anc (a : Fin 30) : (prepPlusFrag 4 hn).QubitWF (.inr a) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert a; decide +kernel

set_option maxRecDepth 100000 in
/-- The operations on a data qubit of the preparation of `|+̄…+̄⟩` may follow each other. -/
theorem prepPlus_data (x : Fin 1 × Fin 15) :
    (prepPlusFrag 4 hn).order.Pairwise fun l l' => .inl x ∈ ((prepPlusFrag 4 hn).op l).support →
      .inl x ∈ ((prepPlusFrag 4 hn).op l').support →
        Kind.MayPrecede ((prepPlusFrag 4 hn).op l).kind ((prepPlusFrag 4 hn).op l').kind := by
  rw [Frag.pairwise_iff_touching]; unfold Kind.MayPrecede; revert x; decide +kernel

set_option maxRecDepth 100000 in
/-- Every data qubit of the preparation of `|+̄…+̄⟩` is first prepared. -/
theorem prepPlus_first (x : Fin 1 × Fin 15) : ∃ l,
    (prepPlusFrag 4 hn).order.find? (fun l => .inl x ∈ ((prepPlusFrag 4 hn).op l).support) =
      some l ∧ ((prepPlusFrag 4 hn).op l).kind.IsPrep := by
  revert x; decide +kernel

set_option maxRecDepth 100000 in
/-- No data qubit of the preparation of `|+̄…+̄⟩` is measured. -/
theorem prepPlus_not_meas (l : (prepPlusFrag 4 hn).Loc) (x : Fin 1 × Fin (blockLen 4)) :
    .inl x ∈ ((prepPlusFrag 4 hn).op l).support → ¬((prepPlusFrag 4 hn).op l).kind.IsMeas := by
  revert l x; decide +kernel

/-- **The preparation of `|+̄…+̄⟩` of `Q_4` is well formed.** -/
theorem prepWF_plus : data.prepPlus.PrepWF :=
  ⟨prepPlus_anc, prepPlus_data, prepPlus_first, prepPlus_not_meas⟩

/-! ### Error correction -/

set_option maxRecDepth 100000 in
/-- The ancillas `0` to `29` of error correction are well formed. -/
theorem ec_anc0 (e : Fin 30) :
    (ecFrag 4 hn).QubitWF (.inr ⟨e.val, by rw [blockLen_four]; omega⟩) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert e; decide +kernel

set_option maxRecDepth 100000 in
/-- The ancillas `30` to `59` of error correction are well formed. -/
theorem ec_anc1 (e : Fin 30) :
    (ecFrag 4 hn).QubitWF (.inr ⟨e.val + 30, by rw [blockLen_four]; omega⟩) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert e; decide +kernel

set_option maxRecDepth 100000 in
/-- The ancillas `60` to `89` of error correction are well formed. -/
theorem ec_anc2 (e : Fin 30) :
    (ecFrag 4 hn).QubitWF (.inr ⟨e.val + 60, by rw [blockLen_four]; omega⟩) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert e; decide +kernel

/-- The ancillas of error correction are well formed. -/
theorem ec_anc (e : Fin (6 * blockLen 4)) : (ecFrag 4 hn).QubitWF (.inr e) := by
  obtain ⟨n, hn⟩ := e
  have h90 : n < 90 := hn
  rcases Nat.lt_or_ge n 30 with h | h
  · exact ec_anc0 ⟨n, h⟩
  rcases Nat.lt_or_ge n 60 with h' | h'
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact ec_anc1 ⟨m, by omega⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h'
    exact ec_anc2 ⟨m, by omega⟩

set_option maxRecDepth 100000 in
/-- Error correction neither prepares nor measures its block. -/
theorem ec_data (l : (ecFrag 4 hn).Loc) (b : Fin (blockLen 4)) :
    .inl b ∈ ((ecFrag 4 hn).op l).support →
      ¬((ecFrag 4 hn).op l).kind.IsPrep ∧ ¬((ecFrag 4 hn).op l).kind.IsMeas := by
  revert l b; decide +kernel

/-- **Error correction of `Q_4` is well formed.** -/
theorem ecWF : data.ec.ECWF := ⟨ec_anc, ec_data⟩

end FTQCLean.Tower.Hamming.Q15

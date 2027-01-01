/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Preparation.Recovery

/-! # Computational records of the twice-encoded Steane zero

A terminal verifier checks all seven decoded inner bits for membership in
the outer dual Hamming code. Keeping the raw 49-bit word gives both its
amplitude and the effect of an arbitrary fixed displacement. -/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Syndrome.Extraction Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer

noncomputable def zero : Vector := BareRead.Nested.encodeTwice.col 0

def parities (m : Words) : Word := fun j => parity (m j)

def decoded (m : Words) : Word := fun j => BareRead.reported (m j)

def Valid (m : Words) : Prop := (∀ j, m j ∈ Hamming743.code) ∧ parities m ∈ S

private theorem inner_coset (x : Word) : x - (fun _ => parity x) ∈ S ↔ x ∈ Hamming743.code := by
  rw [← before_mem]
  revert x
  simp only [Hamming743.code,LinearCode.mem_ofCheck]
  decide +kernel

open Classical in
private theorem inner_entry (x : Word) :
    bitKet (parity x) x = if x ∈ Hamming743.code then scale else 0 := by
  classical
  simp [bitKet,CSSCode.cosetState,show css.C_X = S from rfl,inner_coset]

open Classical in
theorem zero_entry (u : Words) : zero u = if Valid u then scale ^ 8 else 0 := by
  rw [zero,BareRead.Nested.encodeTwice,col_mul_eq_mulVec_col]
  change (∑ x : Word, (∏ j, bitKet (x j) (u j)) * zeroKet x) = _
  rw [sum_eq_single (parities u)]
  · simp only [parities,inner_entry,Fintype.prod_ite_zero,prod_const,card_univ,
      show Fintype.card Wire = 7 from rfl,zeroKet_apply]
    unfold Valid parities
    split_ifs <;> first | rfl | simp_all [pow_succ]
  · intro x _ ne
    obtain ⟨j,off⟩ := Function.ne_iff.mp ne
    have hz : bitKet (x j) (u j) = 0 := by_contra fun nz => off (bitKet_support nz).symm
    rw [prod_eq_zero (mem_univ j) hz,zero_mul]
  · simp

theorem valid_add (m x : Words) (h : Valid x) : Valid (m+x) ↔ Valid m := by
  have add : parities (m+x) = parities m + parities x := by
    funext j
    exact dotProduct_add (1 : Word) (m j) (x j)
  simp only [Valid,Pi.add_apply,add,S.add_mem_iff_left h.2,
    Hamming743.code.add_mem_iff_left (h.1 _)]

theorem coupled_zero (x m : Words) : zero x * zero (m+x) = zero x * zero m := by
  classical
  simp only [zero_entry]
  by_cases h : Valid x
  · rw [valid_add m x h]
  · simp [h]

theorem decoded_shift {m : Words} (good : Valid m) (f : Words) :
    decoded (m + f) = parities m + decoded f := by
  funext j
  exact BareRead.report_shift (good.1 j) (f j)

theorem verified_shift {m : Words} (good : Valid m) (f : Words) :
    accepts (decoded (m+f)) = accepts (decoded f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts_iff,decoded_shift good,S.add_mem_iff_right good.2]

end Steane713.Ancilla.Preparation.Outer

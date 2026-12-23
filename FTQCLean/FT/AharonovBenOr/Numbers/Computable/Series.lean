/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Factorial

/-!
# Polynomial-size binary accumulation of factorial digits
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

def seriesBits (k j : ℕ) := ∑ i ∈ range j, binaryTerm k i

theorem binaryTerm_size (k i : ℕ) : (binaryTerm k i).size ≤ k + 1 := by
  have h : binaryTerm k i ≤ 2 ^ k := by
    unfold binaryTerm
    split
    · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    exact Nat.zero_le _
  exact (Nat.size_le_size h).trans_eq Nat.size_pow

theorem seriesBits_size (k j : ℕ) : (seriesBits k j).size ≤ j * (k + 2) := by
  induction j with
  | zero => simp [seriesBits]
  | succ i ih =>
    rw [seriesBits, sum_range_succ, Nat.succ_mul]
    apply (size_add _ _).trans
    change (seriesBits k i).size + (binaryTerm k i).size + 1 ≤ _
    have h := binaryTerm_size k i
    omega

theorem seriesBits_fast : Fast unary binary fun k => seriesBits k (k + 1) := by
  let f (k : ℕ) (q : Pair) := q.2 + binaryTerm k q.1
  have hf : Fast₂ unary (both unary binary) binary f :=
    Fast₂.binary_add.comp (Fast.snd.comp Fast.snd)
      (binaryTerm_fast.comp Fast.fst (Fast.fst.comp Fast.snd))
  have h := (Fast.identity unary).unary_bound
  have hr := ((Bound.const _ 4).mul (h.succ.mul h.succ.succ)).succ
  refine Fast.recurse (s := seriesBits) Fast.succ ?_ hf ?_ hr ?_
  · simpa [seriesBits] using (Fast.const (a := unary) (b := binary) 0)
  · intro k i _
    exact (sum_range_succ (binaryTerm k) i).symm
  intro k i hi
  rw [binary_length]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _
    ((seriesBits_size k i).trans (Nat.mul_le_mul_right _ hi)))

def seriesDigit (k : ℕ) : Digit := ((seriesBits k (k + 1), 0), 0)

theorem seriesDigit_fast : Fast unary digitCode seriesDigit :=
  (seriesBits_fast.pair (Fast.const 0)).pair (Fast.const 0)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

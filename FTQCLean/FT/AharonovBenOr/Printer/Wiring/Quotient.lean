/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Timing

/-!
# Unary row counts and addresses in polynomial time
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem quotient_step (hd : 0 < d) (i : ℕ) :
    (if (i / d + 1) * d ≤ i + 1 then i / d + 1 else i / d) = (i + 1) / d := by
  have h : i < (i / d + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (i / d))
  split
  next he =>
    apply le_antisymm ((Nat.le_div_iff_mul_le hd).mpr he)
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul (i / d + 1)]
    omega
  next he =>
    apply le_antisymm (Nat.div_le_div_right (Nat.le_succ _))
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (Nat.lt_of_not_ge he))

theorem quotient_fast (d : ℕ) (hd : 0 < d) : Fast unary unary (fun x => x / d) := by
  let f (_ : ℕ) (p : ℕ × ℕ) :=
    if decide ((p.2 + 1) * d ≤ p.1 + 1) then p.2 + 1 else p.2
  have h : Fast₂ unary (both unary unary) unary f :=
    (Fast₂.le.comp (Fast₂.mul.comp (Fast.succ.comp (Fast.snd.comp Fast.snd)) (Fast.const d))
      (Fast.succ.comp (Fast.fst.comp Fast.snd))).cond
        (Fast.succ.comp (Fast.snd.comp Fast.snd)) (Fast.snd.comp Fast.snd)
  refine Fast.recurse (s := fun _ i => i / d) (Fast.identity unary)
    (Fast.const (0 / d)) h ?_ (Bound.same _) ?_
  · intro x i _
    simpa only [f, decide_eq_true_eq] using quotient_step hd i
  intro x i hi
  rw [unary_length, FinitePrecision.BitTime.length, unary_length]
  exact (Nat.div_le_self _ _).trans hi

theorem indices_size (n : ℕ) :
    (lists unary (List.range n)).length ≤ n * (2 * n + 3) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ]
    apply (append_size _ _ _).trans
    rw [lists_cons, unary_length, lists_nil]
    nlinarith

theorem indices_fast : Fast unary (lists unary) List.range := by
  let f (_ : ℕ) (p : ℕ × List ℕ) := p.2 ++ [p.1]
  have hf : Fast₂ unary (both unary (lists unary)) (lists unary) f :=
    Fast₂.append.comp (Fast.snd.comp Fast.snd)
      (single_fast (Fast.fst.comp Fast.snd))
  have h := (Fast.identity unary).unary_bound
  refine Fast.recurse (s := fun _ i => List.range i) (Fast.identity unary)
    (Fast.const []) hf (fun _ _ _ => List.range_succ.symm)
    (h.mul (((Bound.const _ 2).mul h).add (Bound.const _ 3))).succ ?_
  intro x i hi
  exact (indices_size _).trans (Nat.succ_le_succ
    (Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)))

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

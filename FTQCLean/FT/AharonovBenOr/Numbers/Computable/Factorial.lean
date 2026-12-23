/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Matrix

/-!
# Computing a factorial capped at the requested precision
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

def cap (k i : ℕ) := min (k + 1) i.factorial

theorem cap_succ (k i : ℕ) : cap k (i + 1) =
    min (k + 1) ((i + 1) * cap k i) := by
  rw [cap, Nat.factorial_succ, cap]
  rcases le_total i.factorial (k + 1) with h | h
  · rw [min_eq_right h]
  rw [min_eq_left h, min_eq_left (h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))),
    min_eq_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))]

theorem Fast₂.minimum : Fast₂ unary unary unary (min : ℕ → ℕ → ℕ) := by
  apply Fast₂.mk
  apply (Fast₂.sub.comp Fast.fst (Fast₂.sub.comp Fast.fst Fast.snd)).of_eq
  intro p
  change p.1 - (p.1 - p.2) = min p.1 p.2
  omega

theorem cap_fast : Fast₂ unary unary unary cap := by
  let s (x : Pair) (i : ℕ) := cap x.1 i
  let f (x : Pair) (v : Pair) := min (x.1 + 1) ((v.1 + 1) * v.2)
  have hf : Fast₂ (both unary unary) (both unary unary) unary f :=
    Fast₂.minimum.comp (Fast.succ.comp (Fast.fst.comp Fast.fst))
      (Fast₂.mul.comp (Fast.succ.comp (Fast.fst.comp Fast.snd)) (Fast.snd.comp Fast.snd))
  have hk : Fast (both unary unary) unary Prod.fst := Fast.fst
  apply Fast₂.mk
  refine Fast.recurse (s := s) Fast.snd ?_ hf (fun x i _ => (cap_succ x.1 i).symm)
    hk.unary_bound.succ ?_
  · apply (Fast.const 1).of_eq
    intro x
    simp [s, cap]
  intro x i _
  rw [unary_length]
  exact min_le_left _ _

def binaryTerm (k i : ℕ) := if i.factorial ≤ k then 2 ^ (k - i.factorial) else 0

theorem binaryTerm_fast : Fast₂ unary unary binary binaryTerm := by
  apply Fast₂.mk
  have hd := Fast.isZero.comp (Fast₂.sub.comp cap_fast Fast.fst)
  have hw := Fast.power.comp (Fast₂.sub.comp Fast.fst cap_fast)
  apply (hd.cond hw (Fast.const 0)).of_eq
  rintro ⟨k, i⟩
  change (if decide (cap k i - k = 0) then 2 ^ (k - cap k i) else 0) = binaryTerm k i
  by_cases hi : i.factorial ≤ k
  · simp [binaryTerm, cap, hi, min_eq_right (hi.trans (Nat.le_succ _))]
  have h : k + 1 ≤ i.factorial := by omega
  simp [binaryTerm, cap, hi, min_eq_left h]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

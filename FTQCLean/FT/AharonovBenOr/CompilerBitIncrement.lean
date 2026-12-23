/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitDigits
import FTQCLean.FT.AharonovBenOr.CompilerBitShift

/-!
# Computing a binary successor and its carry
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def increment (p : Bool × ℕ × ℕ) :=
  (Nat.bit p.1 p.2.1, if p.1 then 2 * p.2.2 else Nat.bit true p.2.1)

theorem increment_spec (b : Bool) (n : ℕ) :
    increment (b, n, n + 1) = (Nat.bit b n, Nat.bit b n + 1) := by
  cases b <;> simp [increment]
  omega

theorem increment_fast :
    Fast (both flag (both binary binary)) (both binary binary) increment :=
  (Fast₂.bit.comp Fast.fst (Fast.fst.comp Fast.snd)).pair
    (Fast.fst.cond (Fast.double.comp (Fast.snd.comp Fast.snd))
      (Fast₂.bit.comp (Fast.const true) (Fast.fst.comp Fast.snd)))

theorem Fast.binary_succ : Fast binary binary Nat.succ := by
  let F (_ : ℕ) (j : ℕ) := (j, j + 1)
  have hf : Fast₂ binary (both flag (both binary binary)) (both binary binary)
      (fun _ p => increment p) := increment_fast.comp Fast.snd
  have hr := ((Bound.const _ 12).mul (Fast.identity binary).binary_bound).add
    (Bound.const _ 8)
  have hs (x j : ℕ) (h : j.size ≤ x.size) :
      (both binary binary (F x j)).length ≤ 12 * x.size + 8 := by
    simp only [both, F, pair_length, binary_length]
    have := size_succ j
    omega
  have hh := Fast.digits (F := F) (Fast.identity binary) (Fast.const (0, 1)) hf
    (fun _ j v => increment_spec v j) hr hs
  exact Fast.snd.comp hh

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

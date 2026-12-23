/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitAddition

/-!
# Binary multiplication by a left shift and a conditional add
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def mulStep (p : Pair) (s : Bool × ℕ) :=
  if s.1 then 2 * s.2 + p.2 else 2 * s.2

theorem mulStep_fast : Fast₂ numerals (both flag binary) binary mulStep := by
  apply Fast₂.mk
  have h : Fast (both numerals (both flag binary)) binary (fun p => 2 * p.2.2) :=
    Fast.double.comp (Fast.snd.comp Fast.snd)
  exact (Fast.fst.comp Fast.snd).cond
    (Fast₂.binary_add.comp h (Fast.snd.comp Fast.fst)) h

theorem Fast₂.binary_mul : Fast₂ binary binary binary Nat.mul := by
  let F (p : Pair) (n : ℕ) := n * p.2
  have he (p : Pair) (i : ℕ) (v : Bool) : mulStep p (v, F p i) = F p (Nat.bit v i) := by
    cases v <;> simp [F, mulStep, Nat.add_mul, Nat.mul_assoc]
  have h : Fast numerals binary Prod.fst := Fast.fst
  have k : Fast numerals binary Prod.snd := Fast.snd
  have hr := ((Bound.const _ 4).mul (h.binary_bound.add k.binary_bound)).succ
  have hz : Fast numerals binary fun p => F p 0 := by
    simpa [F] using (Fast.const (a := numerals) (b := binary) 0)
  apply Fast.digits (F := F) h hz mulStep_fast he hr
  intro p i hi
  rw [binary_length]
  exact Nat.succ_le_succ <| Nat.mul_le_mul_left _
    ((size_mul _ _).trans (Nat.add_le_add_right hi _))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

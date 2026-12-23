/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Aligned
import FTQCLean.FT.AharonovBenOr.BitMachine.Increment

/-!
# Binary addition on the four-stack machine
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def columnAdd (b : Bool × Bool) (n : ℕ) :=
  if b.1 then Nat.succ (Nat.bit b.2 n) else Nat.bit b.2 n

theorem columnAdd_fast : Fast₂ (both flag flag) binary binary columnAdd := by
  apply Fast₂.mk
  have hb : Fast (both (both flag flag) binary) binary (fun p => Nat.bit p.1.2 p.2) :=
    Fast₂.bit.comp (Fast.snd.comp Fast.fst) Fast.snd
  exact (Fast.fst.comp Fast.fst).cond (Fast.binary_succ.comp hb) hb

theorem columnAdd_spec (p : Pair) :
    columnAdd (low p) ((high p 1).1 + (high p 1).2) = p.1 + p.2 := by
  have ha := Nat.mod_two_of_bodd p.1
  have hb := Nat.mod_two_of_bodd p.2
  unfold columnAdd low high
  cases h : p.1.bodd <;> cases k : p.2.bodd <;>
    simp [h, k] at ha hb ⊢ <;> omega

theorem Fast₂.binary_add : Fast₂ binary binary binary Nat.add := by
  have h : Fast numerals binary Prod.fst := Fast.fst
  have k : Fast numerals binary Prod.snd := Fast.snd
  have hr := ((Bound.const _ 4).mul
    (h.binary_bound.add k.binary_bound).succ).succ
  apply Fast.columns_rec (F := fun p => p.1 + p.2) columnAdd_fast columnAdd_spec
  apply hr.mono
  intro p
  rw [binary_length]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (size_add _ _))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitShift

/-!
# Matching binary columns of two integers, padded by zeros
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

abbrev Pair := ℕ × ℕ

def numerals := both binary binary

def high (p : Pair) (i : ℕ) : Pair := (p.1 / 2 ^ i, p.2 / 2 ^ i)

def low (p : Pair) := (p.1.bodd, p.2.bodd)

def columns (p : Pair) := p.1.size + p.2.size

theorem high_zero (p : Pair) : high p 0 = p := by simp [high]

theorem high_succ (p : Pair) (i : ℕ) : high p (i + 1) = high (high p i) 1 := by
  simp [high, Nat.div_div_eq_div_mul, pow_succ]

theorem high_top (p : Pair) : high p (columns p) = (0, 0) := by
  have h₁ : p.1 < 2 ^ columns p := Nat.size_le.mp (Nat.le_add_right _ _)
  have h₂ : p.2 < 2 ^ columns p := Nat.size_le.mp (Nat.le_add_left _ _)
  exact Prod.ext (Nat.div_eq_of_lt h₁) (Nat.div_eq_of_lt h₂)

theorem high_size (p : Pair) (j : ℕ) : length numerals (high p j) ≤ length numerals p := by
  simp only [length, numerals, both, pair_length, high, binary_length]
  have h₁ := Nat.size_le_size (Nat.div_le_self p.1 (2 ^ j))
  have h₂ := Nat.size_le_size (Nat.div_le_self p.2 (2 ^ j))
  omega

theorem columns_fast : Fast numerals unary columns :=
  Fast₂.add.comp (Fast.binary_size.comp Fast.fst) (Fast.binary_size.comp Fast.snd)

theorem high_fast : Fast₂ numerals unary numerals high :=
  (Fast₂.divPow.comp (Fast.fst.comp Fast.fst) Fast.snd).pair
    (Fast₂.divPow.comp (Fast.snd.comp Fast.fst) Fast.snd)

theorem low_fast : Fast numerals (both flag flag) low :=
  (Fast.bodd.comp Fast.fst).pair (Fast.bodd.comp Fast.snd)

def colStep (f : Bool × Bool → β → β) (p : Pair) (s : ℕ × β) :=
  (s.1.pred, f (low (high p s.1.pred)) s.2)

theorem colStep_fast {f : Bool × Bool → β → β} (hf : Fast₂ (both flag flag) b b f) :
    Fast₂ numerals (both unary b) (both unary b) (colStep f) := by
  apply Fast₂.mk
  have hn : Fast (both numerals (both unary b)) unary (fun p => p.2.1.pred) :=
    Fast.pred.comp (Fast.fst.comp Fast.snd)
  exact hn.pair (hf.comp (low_fast.comp (high_fast.comp Fast.fst hn))
    (Fast.snd.comp Fast.snd))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

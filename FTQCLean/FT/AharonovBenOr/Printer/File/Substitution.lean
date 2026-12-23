/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Move
import FTQCLean.FT.AharonovBenOr.Printer.File.Implementation
import FTQCLean.FT.AharonovBenOr.Printer.File.Digits
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.MachineBound

/-!
# Finite bit programs for the installation and the approximation steps
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem digits_fast (a : Adapter Q (words S T)) (G : Alphabet Q)
    (e : G.Symbol ≃ Fin n) :
    Fast (file (symbol e)) (file (symbol e)) (digitFile a G) :=
  replace_fast (fixed_gate e (symbol e) (digitGate a G)) _

theorem expand_fast (Y : Implementation G H m) (e : G.Symbol ≃ Fin n)
    (b : H.Symbol → Bits) : Fast (file (symbol e)) (file b) (expandFile Y) :=
  replace_fast (fixed_gate e b (bodyFile Y)) _

theorem Bank.expand_fast (R : Bank G H w d) (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    Fast₂ unary (file (symbol e)) (file b) (fun k => expandFile (R.impl k)) := by
  have h : Fast₂ (symbol e) unary (file b) (fun g k => bodyFile (R.impl k) g) :=
    (normalize_fast _).comp (R.body_fast e b)
  exact replace_time h 1

abbrev Request (E : Type) := (ℕ × ℕ × ℕ) × List (Token E)

def input (a : E → Bits) : Request E → Bits :=
  both (both unary (both unary unary)) (file a)

def query (u : Net G J A B) (k : ℕ) : Request G.Symbol :=
  ((k, Fintype.card A, Fintype.card B), encode u)

theorem input_inj {a : E → Bits} (h : Function.Injective a) :
    Function.Injective (input a) :=
  both_inj (both_inj unary_inj (both_inj unary_inj unary_inj)) (file_inj h)

theorem query_length (u : Net G J A B) (k : ℕ) (a : G.Symbol → Bits) :
    (input a (query u k)).length =
      4 * k + 4 * Fintype.card A + 2 * Fintype.card B + (file a (encode u)).length + 5 := by
  simp only [input, query, both, pair_length, unary_length]
  omega

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

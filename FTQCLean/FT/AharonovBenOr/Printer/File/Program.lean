/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Timing
import FTQCLean.FT.AharonovBenOr.Printer.File.Substitution

/-!
# One program from an ordered source description to hardware

The only numerical inputs are the requested accuracy in bits and
the two register sizes. The program counts the operations itself
and emits every location, including both panels and padding.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d)
    (P : Book K S m) (D L' : Reader K S m)
    (Z : Implementation (g.gates K) W t)

def enter (c : ℕ) (p : Request G.Symbol) :=
  let j := localPrecision c p.1.1 (count p.2)
  expandFile (R.impl j) (digitFile a G (normalize p.2))

def shield (c : ℕ) (p : Request G.Symbol) :=
  let r := rounds c p.1.1 (count p.2)
  protect P D L' r (p.1.2.1 * Fintype.card X) (p.1.2.2 * Fintype.card X)
    (enter a R c p)

def printHardware (c : ℕ) (p : Request G.Symbol) :=
  expandFile Z (digitFile g K (shield a R P D L' c p))

variable (e : G.Symbol ≃ Fin n) (c : ℕ)

theorem enter_fast (b : K.Symbol → Bits) :
    Fast (input (symbol e)) (file b) (enter a R c) := by
  have hk : Fast (input (symbol e)) unary (fun p => p.1.1) := Fast.fst.comp Fast.fst
  have hl : Fast (input (symbol e)) (file (symbol e)) Prod.snd := Fast.snd
  exact (R.expand_fast e b).comp (local_fast c hk ((count_fast _).comp hl))
    ((digits_fast a G e).comp ((normalize_fast _).comp hl))

theorem shield_fast (f : K.Symbol ≃ Fin r) :
    Fast (input (symbol e)) (file (symbol f)) (shield a R P D L' c) := by
  have hk : Fast (input (symbol e)) unary (fun p => p.1.1) := Fast.fst.comp Fast.fst
  have hx : Fast (input (symbol e)) unary (fun p => p.1.2.1) :=
    Fast.fst.comp (Fast.snd.comp Fast.fst)
  have hy : Fast (input (symbol e)) unary (fun p => p.1.2.2) :=
    Fast.snd.comp (Fast.snd.comp Fast.fst)
  have hv : Fast (input (symbol e)) unary (fun p => count p.2) := (count_fast _).comp Fast.snd
  exact protect_fast P D L' f (enter_fast a R e c _)
    (Fast₂.mul.comp hx (Fast.const _)) (Fast₂.mul.comp hy (Fast.const _))
    (rounds_fast c hk hv) (rounds_bound c hk hv)

theorem hardware_fast [Finite K.Symbol] (b : W.Symbol → Bits) :
    Fast (input (symbol e)) (file b) (printHardware a g R P D L' Z c) := by
  let := Fintype.ofFinite K.Symbol
  let f := Fintype.equivFin K.Symbol
  exact (expand_fast Z f b).comp ((digits_fast g K f).comp (shield_fast a R P D L' e c f))

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

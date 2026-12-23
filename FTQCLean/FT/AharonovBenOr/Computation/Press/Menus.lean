/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Inclusion
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Labels

/-!
# Alphabet inclusions for the source, bank and control lanes
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Selector

variable (G : Alphabet Q) (x : Q)

def source : Inclusion G (Launch.symbols G x) where
  inj := Sum.inl
  run := Launch.includeNet x
  leaf j g := Spells.gate (G := Launch.symbols G x) j (Sum.inl g)
  index u a := by
    induction u <;> simp_all only [Net.index, Launch.includeNet]
    rfl
  seq _ _ := rfl
  par _ _ := rfl
  wires _ _ _ := rfl

def controls : Inclusion (alphabet x) (menu G x) where
  inj := (fun g => Sum.inr (some g))
  run := storeOn G
  leaf j g := Spells.gate (G := menu G x) j ((fun g => Sum.inr (some g)) g)
  index u a := by
    induction u <;> simp_all only [Net.index, storeOn]
    rfl
  seq _ _ := rfl
  par _ _ := rfl
  wires _ _ _ := rfl

def candidates : Inclusion G (menu G x) where
  inj := Sum.inl
  run := embed x
  leaf j g := Spells.gate (G := menu G x) j (Sum.inl g)
  index u a := by
    induction u <;> simp_all only [Net.index, embed]
    rfl
  seq _ _ := rfl
  par _ _ := rfl
  wires _ _ _ := rfl

def inputFile (n : ℕ) : List (Token (Launch.symbols G x).Symbol) :=
  repeatFile n [.inl (Sum.inr false)]

def useFile (n : ℕ) (l : List (Token G.Symbol)) :=
  repeatFile (E := (Launch.symbols G x).Symbol) n [.inl (Sum.inr true)] ++
    (source G x).translate l ++ [CircuitCode.serial]

theorem input_fast (b : (Launch.symbols G x).Symbol → Bits) :
    Fast unary (file b) (inputFile G x) :=
  repeat_fast _ _

theorem use_fast (e : G.Symbol ≃ Fin n) (b : (Launch.symbols G x).Symbol → Bits) :
    Fast₂ unary (file (symbol e)) (file b) (useFile G x) :=
  (serial_fast b).comp ((repeat_fast b _).comp Fast.fst)
    (((source G x).fast e b).comp Fast.snd)

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

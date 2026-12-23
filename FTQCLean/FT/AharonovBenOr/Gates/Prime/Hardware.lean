/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Five
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Gates
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.FieldThreshold

/-!
# The elementary hardware of section 4.2

The third controlled operation in the printed list sends the
second coordinate to the first minus the second. Omit the
separate inverse of SUM and keep the one-site storage location.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

open ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open PolynomialMachine (cell twoCells threeCells registers)

local notation "Q" => fieldPorts p
local notation "C₁" => cell p
local notation "C₂" => Layout.pair (cell p) (cell p)
local notation "C₃" => Layout.pair (Layout.pair (cell p) (cell p)) (cell p)

def listed : (polynomialAlphabet p).Symbol → Prop
  | .inl ⟨_, .minus⟩ => False
  | _ => True

def printed (p : ℕ) [Fact p.Prime] : Alphabet (fieldPorts p) where
  Symbol := {g : (polynomialAlphabet p).Symbol // listed g}
  input g := (polynomialAlphabet p).input g.val
  output g := (polynomialAlphabet p).output g.val
  gate g := (polynomialAlphabet p).gate g.val
  complete g := (polynomialAlphabet p).complete g.val

theorem bounded : (printed p).Bounded 3 := fun g => polynomial_bounded p g.val

theorem third : listed (p := p) (.inl ⟨true, .reflect⟩) ∧
    ¬listed (p := p) (.inl ⟨true, .minus⟩) :=
  ⟨trivial, id⟩

def single (g : FieldGate p false) : Program (printed p) C₁ C₁ :=
  Program.vertex (G := printed p) ⟨.inl ⟨_, g⟩, by cases g <;> trivial⟩
    (cell p).unpack (cell p).unpack

def exchangePair (p : ℕ) [Fact p.Prime] :
    Program (printed p) (twoCells p) (twoCells p) :=
  Program.vertex (G := printed p) ⟨.inl ⟨true, .swap⟩, trivial⟩
    (twoCells p).unpack (twoCells p).unpack

def toffoli (p : ℕ) [Fact p.Prime] :
    Program (printed p) (threeCells p) (threeCells p) :=
  Program.vertex (G := printed p) ⟨.inr Extra.toffoli, trivial⟩
    (threeCells p).unpack (threeCells p).unpack

def turn (c : Fˣ) : Program (printed p) C₁ C₁ :=
  Program.vertex (G := printed p) ⟨.inr (Extra.fourier c), trivial⟩
    (cell p).unpack (cell p).unpack

end

end FTQCLean.AharonovBenOr.PrimeGates

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Hardware
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.WriteLane
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Swaps

/-!
# Ideal matrices on the actual elementary ports

Two-site ports use Option Unit. The wiring from a pair of
individual ports preserves the order of the values.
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

theorem single_exact (g : FieldGate p false) :
    (single g).Exact (g.matrix.submatrix (cell p).unpack.symm (cell p).unpack.symm) :=
  Program.vertex_exact (G := printed p) ⟨.inl ⟨_, g⟩, by cases g <;> trivial⟩ _ _ _ rfl

theorem idle_exact : (single (.idle : FieldGate p false)).Exact 1 := by
  intro A ha
  rw [single_exact _ A ha]
  exact Matrix.submatrix_one_equiv (cell p).unpack.symm

theorem shift_exact (a : F) :
    (single (.shift a)).Exact (permutation (Equiv.addRight a)).val :=
  fun _ h => (single_exact _ _ h).trans (Program.exposed_perm (cell p).unpack _)

theorem scale_exact (u : Fˣ) :
    (single (.scale u)).Exact (permutation (dilate u)).val :=
  fun _ h => (single_exact _ _ h).trans (Program.exposed_perm (cell p).unpack _)

theorem exchange_exact : (exchangePair p).Exact (permutation (exchange p)).val := by
  have h := Program.vertex_exact (G := printed p) ⟨.inl ⟨true, .swap⟩, trivial⟩
    (twoCells p).unpack (twoCells p).unpack (FieldGate.matrix (p := p) .swap) rfl
  exact fun _ ht => (h _ ht).trans (Program.exposed_perm (twoCells p).unpack _)

def product (p : ℕ) [Fact p.Prime] : Perm ((ZMod p × ZMod p) × ZMod p) :=
  controlledAdd (fun x : ZMod p × ZMod p => x.1 * x.2)

theorem toffoli_exact : (toffoli p).Exact (permutation (product p)).val := by
  have h := Program.vertex_exact (G := printed p) ⟨.inr Extra.toffoli, trivial⟩
    (threeCells p).unpack (threeCells p).unpack (forwardMatrix (productShift p)) rfl
  exact fun _ ht => (h _ ht).trans (Program.exposed_perm (threeCells p).unpack _)

theorem turn_exact (c : Fˣ) : (turn c).Exact (weightedFourier p c) := by
  have h := Program.vertex_exact (G := printed p) ⟨.inr (Extra.fourier c), trivial⟩
    (cell p).unpack (cell p).unpack (rotation c) rfl
  exact h

end

end FTQCLean.AharonovBenOr.PrimeGates

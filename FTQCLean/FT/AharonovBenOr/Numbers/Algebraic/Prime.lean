/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Target
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Fourier
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Complete

/-!
# Algebraic generation of the prime-field instruction addresses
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

open FinitePrecision FinitePrecision.BitTime

theorem algebraic_primitive (s : Basic p) : Algebraic (primitive s).val := by
  cases s with
  | shift | scale | swapXY | swapXZ | toffoli => exact algebraic_perm _
  | phase c =>
    apply algebraic_placed (Equiv.refl T) (U := phase c)
    exact algebraic_diag (v := fun x : D => QuditPauli.phaseChar p (c * x.2))
      (fun _ => algebraic_character _)
  | fourier c =>
    apply algebraic_placed (Equiv.refl T) (U := fourier c)
    exact algebraic_tensor (Algebraic.one F) (algebraic_weighted c)

theorem algebraic_native : AlgebraicSet (native p) := by
  rintro _ ⟨⟨e, t⟩, rfl⟩
  exact algebraic_placed (active F e) (U := primitive t) (algebraic_primitive t)

theorem algebraic_presentation : AlgebraicSet (presentation p).letters := by
  rintro g (h | ⟨u, hu, rfl⟩)
  · exact algebraic_native g h
  exact (algebraic_native u hu).inv

theorem theorem8_prime (hp : 3 < p) :
    ∃ (m : ℕ) (A : Fin m → U₅) (B f : ℕ), Compiles (symmetric p) A B f :=
  theorem8_algebraic (theorem10 hp).2.2.2.1 algebraic_presentation

end

end FTQCLean.AharonovBenOr.PrimeGates

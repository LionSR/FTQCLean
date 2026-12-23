/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Vertices

/-!
# Wiring the three active qudits

All coordinate changes in this module are port assignments
at both ends of an actual physical location. SWAP is charged
even when only the order of two active sites changes.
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

variable (p)

abbrev Layer := Program (printed p) C₃ C₃

def firstTwo : Wiring C₃ (threeCells p) :=
  (PolynomialMachine.pairPorts p).pair (Wiring.refl _)

def outside : Wiring C₃ C₃ :=
  let e := Wiring.assoc (cell p) (cell p) (cell p)
  e.trans (((Wiring.refl _).pair (Wiring.flip _ _)).trans e.symm)

def cycle : Wiring C₃ (threeCells p) :=
  (Wiring.assoc (cell p) (cell p) (cell p)).trans
    ((Wiring.flip _ _).trans (firstTwo p))

def wait := single (.idle : FieldGate p false)

def left : Layer p :=
  ((exchangePair p).par (wait p) rfl).route (firstTwo p) (firstTwo p)

def ends : Layer p :=
  (left p).route (outside p) (outside p)

def mulAdd : Layer p :=
  (toffoli p).route (cycle p) (cycle p)

variable {p}

theorem left_exact : (left p).Exact (primitive .swapXY).val := by
  have h := (exchange_exact (p := p)).par idle_exact rfl
  rw [← CSSGates.identity_perm (X := F), CSSGates.parallel_perm] at h
  exact h.route (firstTwo p) (firstTwo p)

theorem ends_exact : (ends p).Exact (primitive .swapXZ).val := by
  have h := left_exact.route (outside p) (outside p)
  exact fun _ ht => (h _ ht).trans
    (CSSGates.transport_perm (outside p).basis (extend (exchange p)))

theorem mulAdd_exact : (mulAdd p).Exact (primitive .toffoli).val := by
  have h := toffoli_exact.route (cycle p) (cycle p)
  exact fun _ ht => (h _ ht).trans (CSSGates.transport_perm (cycle p).basis (product p))

end

end FTQCLean.AharonovBenOr.PrimeGates

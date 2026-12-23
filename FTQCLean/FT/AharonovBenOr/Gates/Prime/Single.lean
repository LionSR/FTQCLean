/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Vertices

/-!
# One-site gates with two paid storage locations

The target and both spectators are represented by three
distinct vertices. The diagonal character and Fourier
coefficient use exactly the field normalization of section 4.2.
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

def onFirst (g : FieldGate p false) :=
  ((single g).par (single .idle) rfl).par (single .idle) rfl

def onSecond (g : FieldGate p false) :=
  ((single .idle).par (single g) rfl).par (single .idle) rfl

def wave (c : Fˣ) :=
  ((single .idle).par (turn c) rfl).par (single .idle) rfl

theorem onFirst_exact {g : FieldGate p false} {e : Perm F}
    (h : (single g).Exact (permutation e).val) :
    (onFirst g).Exact (permutation (extend (Equiv.prodCongr e (Equiv.refl _)))).val := by
  have he := (h.par idle_exact rfl).par idle_exact rfl
  rw [← CSSGates.identity_perm (X := F), CSSGates.parallel_perm,
    CSSGates.parallel_perm] at he
  exact he

theorem phase_exact (c : F) :
    ((single .idle).par (single (.phase c)) rfl).Exact (phase c).val := by
  have h := (idle_exact (p := p)).par (single_exact (.phase c)) rfl
  intro A ha
  rw [h _ ha]
  ext ⟨x, y⟩ ⟨u, v⟩
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  change (if x = u then (1 : ℂ) else 0) *
    diagonal (FieldGate.linear c) ((cell p).unpack.symm y) ((cell p).unpack.symm v) =
      diagonal (fun z : D => QuditPauli.phaseChar p (c * z.2)) (x, y) (u, v)
  change (if x = u then (1 : ℂ) else 0) *
    (if (cell p).unpack.symm y = (cell p).unpack.symm v
    then QuditPauli.phaseChar p (c * y) else 0) = _
  have he : (cell p).unpack.symm y = (cell p).unpack.symm v ↔ y = v :=
    (cell p).unpack.symm.injective.eq_iff
  simp only [he, Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem wave_exact (c : Fˣ) : (wave c).Exact (primitive (.fourier c)).val :=
  (idle_exact.par (turn_exact c) rfl).par idle_exact rfl

theorem onSecond_exact (c : F) : (onSecond (.phase c)).Exact (primitive (.phase c)).val :=
  (phase_exact c).par idle_exact rfl

end

end FTQCLean.AharonovBenOr.PrimeGates

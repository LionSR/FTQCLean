/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Growth

/-!
# The two rectangular growth circuits at a factory leaf

The first entry time charges the fresh zero or plus wires and the waits
on inherited data. Each stage keeps the complete tape including both
terminal records. The physical stage represents exactly the existing
normalized growth process, on every draw including failed ones.
-/

open Finset Matrix ManyBody QuantumCircuit
open HGP.OpenPatch (Qubit)
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory
open SurfaceGrowth

abbrev GrowthDraw (k : ℕ) := Layout.Increase k → Beat → Stamp

namespace GrowthDraw

variable {k : ℕ} (f : GrowthDraw k)

noncomputable def plan (k : ℕ) : Plan (Layout.Increase k) :=
  ((rectRound (k + 2) (k + 1)).series (k + 1)).sum
    ((rectRound (k + 2) (k + 2)).series (k + 1))

def a : Ledger (Qubit (k + 2) (k + 1)) (RZ (k + 2) (k + 1)) (RX (k + 2) (k + 1)) (k + 1) :=
  f ∘ Sum.inl

def b : Ledger (Qubit (k + 2) (k + 2)) (RZ (k + 2) (k + 2)) (RX (k + 2) (k + 2)) (k + 1) :=
  f ∘ Sum.inr

noncomputable def lines : Expansion.Lines k where
  x₁ := F2.support ((rectRound _ _).xHistory (a f))
  z₁ := F2.support ((rectRound _ _).zHistory (a f))
  x₂ := F2.support ((rectRound _ _).xHistory (b f))
  z₂ := F2.support ((rectRound _ _).zHistory (b f))

noncomputable def firstCircuit :=
  (rectRound _ _).growth (a f) (G₁ (Nat.le_succ (k + 1)))
    (lines f).model.decX₁ (lines f).model.decZ₁

noncomputable def secondCircuit :=
  (rectRound _ _).growth (b f) (G₂ (Nat.le_succ (k + 1)))
    (lines f).model.decX₂ (lines f).model.decZ₂

set_option maxHeartbeats 800000 in
-- Conversion identifies the dependent rectangular code and decoder types at this stage.
theorem first_eq : Represents (firstCircuit f) (lines f).left := by
  have h := (rectRound _ _).growth_eq (a f) (G₁ (Nat.le_succ (k + 1)))
    (lines f).model.decX₁ (lines f).model.decZ₁ rfl rfl
  have x : F2.indicator (lines f).x₁ = (rectRound _ _).xHistory (a f) :=
    F2.indicator_support _
  have z : F2.indicator (lines f).z₁ = (rectRound _ _).zHistory (a f) :=
    F2.indicator_support _
  unfold Expansion.Lines.left
  rw [x, z]
  exact h

set_option maxHeartbeats 800000 in
-- Conversion identifies the dependent rectangular code and decoder types at this stage.
theorem second_eq : Represents (secondCircuit f) (lines f).right := by
  have h := (rectRound _ _).growth_eq (b f) (G₂ (Nat.le_succ (k + 1)))
    (lines f).model.decX₂ (lines f).model.decZ₂ rfl rfl
  have x : F2.indicator (lines f).x₂ = (rectRound _ _).xHistory (b f) :=
    F2.indicator_support _
  have z : F2.indicator (lines f).z₂ = (rectRound _ _).zHistory (b f) :=
    F2.indicator_support _
  unfold Expansion.Lines.right
  rw [x, z]
  exact h

noncomputable def circuit (r : Expansion.FullTape k) :=
  (secondCircuit f r.2 * Expansion.fresh (Expansion.Lines.addPluses k) true) *
    (firstCircuit f r.1 * Expansion.fresh (Expansion.Lines.addZeros k) false)

theorem represents : Represents (circuit f) (lines f).apply := by
  obtain ⟨p, h⟩ := first_eq f
  obtain ⟨q, g⟩ := second_eq f
  refine ⟨q + p, fun r => ?_⟩
  rw [circuit, Expansion.Lines.apply, h, g, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, sign_add]

theorem complete : Kraus.IsTP (circuit f) := (represents f).tp (lines f).complete

end GrowthDraw

end LatticeSurgery.Seam.Parallel.Memory.Extraction

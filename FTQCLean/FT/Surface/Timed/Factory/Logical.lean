/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Padding

/-!
# Padding commutes with the source language

The extra position remains untouched by gates, destructive
measurements and resets. Every adaptive continuation has exactly
the same ideal output law on the enlarged register.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Pad

variable {n k : ℕ} {Y : Type}

def gate : Logical.Gate n → Logical.Gate (n + 1)
  | .had i => .had i.succ
  | .phase i => .phase i.succ
  | .cnot c t h => .cnot c.succ t.succ (fun e => h (Fin.succ_injective _ e))

theorem action (g : Logical.Gate n) (ψ : Logical.State n) :
    (gate g).apply (add n *ᵥ ψ) = add n *ᵥ g.apply ψ := by
  apply apply_column
  intro x
  cases g <;> simp [gate, Logical.Gate.column, update, Matrix.mulVec_smul,
    Matrix.mulVec_add, basis]
  split <;> simp [basis, Matrix.mulVec_smul]

theorem readout (i : Fin n) (b : F2) (ψ : Logical.State n) :
    Logical.read i.succ b (add n *ᵥ ψ) = add n *ᵥ Logical.read i b ψ := by
  apply apply_column
  intro x
  simp only [readColumn, Logical.extend_succ, update]
  split <;> simp [basis]

def circuit : {k : ℕ} → Logical.Circuit n Y k → Logical.Circuit (n + 1) Y k
  | _, .output y => .output y
  | _, .gate g next => .gate (gate g) (circuit next)
  | _, .measure i next => .measure i.succ (fun b => circuit (next b))

theorem law [DecidableEq Y] (P : Logical.Circuit n Y k) (ψ : Logical.State n) :
    (circuit P).law (add n *ᵥ ψ) = P.law ψ := by
  induction P generalizing ψ with
  | output z => funext y; rw [circuit, Circuit.law, Circuit.law, mass_add]
  | gate g next ih =>
    funext y
    rw [circuit, Circuit.law, Circuit.law, action, ih]
  | measure i next ih =>
    funext y
    rw [circuit, Circuit.law, Circuit.law]
    simp only [readout, ih]

end Pad

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

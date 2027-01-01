/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.BasisInput.Separate

/-!
# The live register for a classical input word

The physical state is the product of the actual work and data
blocks, including their preparation faults. The initial frame is
allowed by the same precomputed family as all later releases.
On every positive tape it accounts for the whole input word
up to one global phase.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (compile steps compile_correct)
open Sweep.Latency.Concurrent (group)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k))
    (L : FaultLabels Ω K r n k) (x : Logical.Bits n)

open Bell (Frame Live)

variable (hk : 0 < k)

def blocks (v : Stock K r n k) : Fin (n + 1) → Square (K + 1) :=
  Fin.cons (v (Route.workJob (.inl (first K r n hk)))) (fun i => v (site (atData K r hk i)))

noncomputable def input (v : Stock K r n k) := Setup.assemble (blocks hk v)

theorem input_mass (v : Stock K r n k) : mass (input hk v) = 1 := Setup.unit _

noncomputable def frame (ω : Ω) : Frame (n + 1) (K + 1) :=
  Fin.cons (Route.residual path L ω (Route.workJob (.inl (first K r n hk))))
    (fun i => Route.residual path L ω (site (atData K r hk i)))

theorem live (ω : Ω) : Live (origins path L ω) (frame path L hk ω) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    erw [frame, Fin.cons_zero]
    exact Route.allowed path L ω (.inl (first K r n hk)) (.inr (.inr false))
  | succ j =>
    erw [frame, Fin.cons_succ]
    exact Route.allowed path L ω (.inl (atData K r hk j)) (.inr (.inr true))

variable {path L x} {ω : Ω} {v : Stock K r n k}

theorem loaded (h : Lands path L x ω v) :
    Scanned.Phase (input hk v)
      ((frame path L hk ω).op *ᵥ encode (K + 1) (Logical.ket x)) := by
  rw [Logical.encode_ket]
  change Scanned.Phase (Setup.product fun i => (blocks hk v i).ket)
    ((frame path L hk ω).op *ᵥ Setup.product fun i =>
      (surfaceLogicalBlock (K + 1)).ket (Logical.extend x i))
  rw [Setup.framed]
  apply Setup.phase
  intro i
  cases i using Fin.cases with
  | zero =>
    erw [blocks, Fin.cons_zero, frame, Fin.cons_zero, Logical.extend_zero]
    exact h (Route.workJob (.inl (first K r n hk)))
  | succ j =>
    erw [blocks, Fin.cons_succ, frame, Fin.cons_succ, Logical.extend_succ, ← value_at
      (K := K) (r := r) hk x j]
    exact h (site (atData K r hk j))

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

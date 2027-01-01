/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Controller

/-!
# Rows reserved before the first measurement

One active line and the complete collection of recovery lines are
reserved in advance at each controller index. Instructions with
fewer live operations may leave some of those lines unused.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (steps selectSite)
open Initialization (Block Square)

variable {K r n k : ℕ}

def Fits (n : ℕ) := n + 1 = (n / 2 + 1) * 2

theorem room (K r n k : ℕ) :
    8 * k * (n / 2 + 2) ≤ steps n (Timing.ticks K r) k := by
  rw [Nat.mul_comm (8 * k), steps, Sweep.Latency.count]
  refine Nat.mul_le_mul_right _ ?_
  unfold Sweep.Latency.pairs Sweep.width
  omega

def reserve (K r n k : ℕ) :
    (Fin (8 * k) × Fin (n / 2 + 2)) ↪ RowIndex K r n k where
  toFun x := Fin.castLE (room K r n k) (finProdFinEquiv x)
  inj' := by
    intro x y e
    apply finProdFinEquiv.injective
    exact Fin.ext (congrArg (fun v : RowIndex K r n k => v.val) e)

theorem reserved (K r n k : ℕ) (i j : Fin (8 * k)) (a b : Fin (n / 2 + 2)) :
    reserve K r n k (i, a) = reserve K r n k (j, b) ↔ i = j ∧ a = b := by
  rw [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

noncomputable def bank (ω : Ω) (v : Stock K r n k) (j : Fin (8 * k)) :
    Bank (K + 1) (n / 2) :=
  fun i => row path L ω v (reserve K r n k (j, i))

noncomputable def program (fit : Fits n) (ω : Ω) (v : Stock K r n k) (R : Roots K k) :
    Implementation (n + 1) (K + 1) (8 * k) 1 :=
  fun i _ a => instrument (layer fit (bank path L ω v i) (R i) a)

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

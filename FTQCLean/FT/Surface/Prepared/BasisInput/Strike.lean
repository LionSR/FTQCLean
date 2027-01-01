/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.BasisInput.Component

/-!
# A positive-mass fault on the chosen input bit

A fixed physical pulse has an X mark at one corner. The private
weights and the logical value can be arbitrary. Each positive tape
places the specified block, and therefore the whole register, outside
the code before the first protected register operation.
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
open Route (marks corner)
open Bell.LastPulse (corner_seen)

namespace Strike

noncomputable def gate (a : RowIndex K r n k) (q : SurfaceQubit (K + 1)) : Location K r n k :=
  Route.strike (j := site a) ((square (K + 1)).last q)

noncomputable def path (K r : ℕ) (hk : 0 < k) (i : Fin n) :=
  Bell.LastPulse.path (gate (atData K r hk i) (corner K))

theorem residual (a : RowIndex K r n k) (q : SurfaceQubit (K + 1)) :
    Route.residual (Bell.LastPulse.path (gate a q)) marks true (site a) =
      (square (K + 1)).residual false ((square (K + 1)).fired q) := by
  let C := square (K + 1)
  let f := Route.fresh (Bell.LastPulse.path (gate a q))
  have h : Lots.sub Job.circuit f (site a) true = {C.last q} :=
    Route.at_source (site a) (C.last q)
  change C.residual false (C.draw (Lots.sub Job.circuit f (site a))
    (fun _ _ => Memory.Extraction.xStamp) true) = C.residual false (C.fired q)
  unfold Initialization.Patch.fired Initialization.Patch.draw Memory.Extraction.Plan.draw
    Memory.Extraction.Reservation.path
  erw [h]
  rfl

theorem fired (m : ℕ) (q : SurfaceQubit m) (b : F2) :
    let a := (square m).residual false ((square m).fired q)
    Scanned.Phase (pa a *ᵥ (surfaceLogicalBlock m).ket b)
      (pa (Pi.single q 1, 0) *ᵥ (surfaceLogicalBlock m).ket b) := by
  intro a
  rw [← kick_zero]
  exact chain (commute ..)
    (chain (displace (kick m b) (last_square m q)) (commute ..))

variable {hk : 0 < k} {i : Fin n} {x : Logical.Bits n} {v : Stock K r n k}

theorem hit (h : Lands (path K r hk i) marks x true v) :
    Scanned.Phase (blocks hk v i.succ).ket
      (pa (Pi.single (corner K) 1, 0) *ᵥ (surfaceLogicalBlock (K + 1)).ket (x i)) := by
  let a := atData K r hk i
  have t := h (site a)
  change Scanned.Phase (v (site a)).ket
    (pa (Route.residual (Bell.LastPulse.path (gate a (corner K))) marks true (site a)) *ᵥ
      (surfaceLogicalBlock (K + 1)).ket (value x a)) at t
  have e : value x a = x i := value_at hk x i
  erw [residual, e] at t
  erw [blocks, Fin.cons_succ]
  exact chain t (fired _ _ _)

theorem outside (h : Lands (path K r hk i) marks x true v) :
    (blocks hk v i.succ).ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace := by
  have hc : (surfaceLogicalBlock (K + 1)).ket (x i) ∈
      (surfaceCode (K + 1)).toStabCode.codeSpace :=
    (surfaceLogicalBlock (K + 1)).ket_mem_codeSpace (x i)
  have bad := Relay.Corner.displaced (Pi.single (corner K) 1, 0) (corner_seen K) hc
  have e := hit h
  have u := e.weight.symm.trans (blocks hk v i.succ).unit
  obtain ⟨c, _, he⟩ := e
  intro enc
  apply bad.outside
  · intro hz
    exact zero_ne_one (((mass_eq_zero_iff _).mpr hz).symm.trans u)
  rw [he]
  exact Submodule.smul_mem _ c enc

theorem every (K r : ℕ) (hk : 0 < k) (i : Fin n) (x : Logical.Bits n) :
    (batch (path K r hk i) marks x true).Ensures (fun t =>
      (blocks hk t.1 i.succ).ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace ∧
      input hk t.1 ∉ surfRegCode (n + 1) (K + 1)) := by
  refine (lands _ _ x _).bind fun v h => ?_
  exact fun _ _ => ⟨outside h, fun e => outside h (component _ e i.succ)⟩

end Strike

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

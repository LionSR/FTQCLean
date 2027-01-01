/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Strike

/-!
# Off-code startup on the full register

The work location belongs to the initial register port, disjoint
from the companion supplies in the factories. The corner X pulse
leaves even the joint input outside the code for arbitrary normalized
entangled data. No preparation record is inspected to enforce this.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (RowIndex PortIndex)
open Bell (Frame)
open Route (workJob marks corner)

namespace Corner

variable {K r n k : ℕ}

def first (K r n : ℕ) (hk : 0 < k) : RowIndex K r n k :=
  ⟨0, by unfold Sweep.Latency.steps Sweep.Latency.count; positivity⟩

def address (K r n : ℕ) (hk : 0 < k) : PortIndex K r n k := .inl (first K r n hk)

noncomputable def site (K r n : ℕ) (hk : 0 < k) : Location K r n k :=
  Route.fault (address K r n hk) (corner K)

noncomputable def path (K r n : ℕ) (hk : 0 < k) := Bell.LastPulse.path (site K r n hk)

variable {hk : 0 < k} {v : Stock K r n k}

theorem on_work (h : Route.Lands (path K r n hk) marks true v) :
    Scanned.Phase (work (row (path K r n hk) marks true v)).ket
      (pa (Pi.single (corner K) 1, 0) *ᵥ Target.ket (K + 1) .zero) := by
  erw [work, dite_eq_left (first K r n hk).isLt]
  exact Route.work_hit (address K r n hk) (corner K) h

theorem outside (h : Route.Lands (path K r n hk) marks true v)
    (ψ : Logical.State n) (unit : mass ψ = 1) :
    input (path K r n hk) marks true v ψ ∉ surfRegCode (n + 1) (K + 1) := by
  let a := (0 : Frame (n + 1) (K + 1)).set 0 (Pi.single (corner K) 1, 0)
  have seen : (readProblem (K + 1)).H *ᵥ (a 0).1 ≠ 0 := by
    simp only [a, Frame.set, Function.update_self]
    exact Bell.LastPulse.corner_seen K
  have bad := Bell.frame_outside a 0 seen (encode_mem (K + 1) ψ)
    (by rw [Frame.mass_op, encode_mass, unit]; exact zero_lt_one)
  obtain ⟨c, _, e⟩ := Initialization.reverse (Setup.carries (on_work h) ψ)
  intro enc
  apply bad
  rw [show a.op *ᵥ encode (K + 1) ψ = c • input (path K r n hk) marks true v ψ from e]
  exact Submodule.smul_mem _ c enc

theorem every (K r n : ℕ) (hk : 0 < k) :
    (batch (path K r n hk) marks true).Ensures (fun x =>
      (work (row (path K r n hk) marks true x.1)).ket ∉
        (surfaceCode (K + 1)).toStabCode.codeSpace ∧
      ∀ ψ, mass ψ = 1 →
        input (path K r n hk) marks true x.1 ψ ∉ surfRegCode (n + 1) (K + 1)) := by
  refine (Route.lands _ _ _).bind fun v h => ?_
  have hw : (work (row (path K r n hk) marks true v)).ket ∉
      (surfaceCode (K + 1)).toStabCode.codeSpace := by
    erw [work, dite_eq_left (first K r n hk).isLt]
    exact Route.off (address K r n hk) h
  exact fun _ _ => ⟨hw, outside h⟩

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

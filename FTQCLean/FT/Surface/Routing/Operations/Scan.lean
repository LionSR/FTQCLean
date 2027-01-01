/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Checks

/-!
# Wires for the entire extraction ledger

Each data path spans every layer including the closing wait.
Every round allocates fresh check qubits, using an uninterrupted
ten-layer path for each check of either family.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace Wiring

namespace Extraction

open Memory.Extraction (Scan Pulse Round Beat Moment first last single zBeat xBeat
  pulses beats beats_perm beat_count clock clock_length clock_perm)

variable {T : ℕ}

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
    [DecidableEq P] [DecidableEq Z] [DecidableEq X] (R : Round P Z X)

abbrev Name (P Z X : Type) (T : ℕ) := P ⊕ Fin (T + 1) × (Z ⊕ X)

noncomputable def pieces (T : ℕ) : Name P Z X T → Part (Pin (R.Events T))
  | .inl q => track (d := (T + 1) * 21) (data R T q)
  | .inr (r, .inl c) =>
    track (d := 9) ⟨zPin R r c, fun _ _ e => (z_unique R e).2.2⟩
  | .inr (r, .inr c) =>
    track (d := 9) ⟨xPin R r c, fun _ _ e => (x_unique R e).2.2⟩

theorem data_apart {q v : P} {i j : Fin (scan T)} (e : data R T q i = data R T v j) :
    q = v := by
  have h := congrArg (time R) e
  rw [data_time, data_time] at h
  obtain rfl := Fin.ext h
  exact dataUnique R ((index T).symm i) e

theorem separate (T : ℕ) : Part.separate (pieces R T) := by
  rintro (q|⟨r, c|c⟩) (v|⟨s, d|d⟩) i j e
  · change data R T q i = data R T v j at e
    exact congrArg Sum.inl (data_apart R e)
  · exact (z_apart R s d j q i e.symm).elim
  · exact (x_apart R s d j q i e.symm).elim
  · exact (z_apart R r c i v j e).elim
  · have h := z_unique R (r := r) (s := s) (a := c) (b := d) (i := i) (j := j) e
    exact congrArg Sum.inr (Prod.ext h.1 (congrArg Sum.inl h.2.1))
  · exact (disjoint R (r := r) (s := s) (a := c) (b := d) (i := i) (j := j) e).elim
  · exact (x_apart R r c i v j e).elim
  · exact (disjoint R (r := s) (s := r) (a := d) (b := c) (i := j) (j := i) e.symm).elim
  have h := x_unique R (r := r) (s := s) (a := c) (b := d) (i := i) (j := j) e
  exact congrArg Sum.inr (Prod.ext h.1 (congrArg Sum.inr h.2.1))

noncomputable def scanEdges (T : ℕ) := Part.parallel (pieces R T) (separate R T)

theorem timed (T : ℕ) : (scanEdges R T).timed (time R) := by
  apply Part.timed
  rintro (q|⟨r, c|c⟩)
  · exact chain.timed ((T + 1) * 21) 0 fun i => (data_time R q i).trans (Nat.zero_add _).symm
  · exact chain.timed 9 (r.val * 21 + 1) (z_time R r c)
  exact chain.timed 9 (r.val * 21 + 11) (x_time R r c)

end Extraction

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

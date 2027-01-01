/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.DataTrack

/-!
# Disjoint X and Z check wires

An ancilla is named by its round, family and check coordinate.
Its ten native operand positions are separated from the data,
including the layer in which they share a two-qubit gate.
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

noncomputable def zPin (r : Fin (T + 1)) (c : Z) (i : Fin 10) : Pin (R.Events T) :=
  socket R r (zBeat (pulse i)) (operand R.sz false (pulse i) (.inl c))

noncomputable def xPin (r : Fin (T + 1)) (c : X) (i : Fin 10) : Pin (R.Events T) :=
  socket R r (xBeat (pulse i)) (operand R.sx true (pulse i) (.inl c))

theorem z_time (r : Fin (T + 1)) (c : Z) (i : Fin 10) :
    time R (zPin R r c i) = r.val * 21 + 1 + i.val := zTime r i

theorem x_time (r : Fin (T + 1)) (c : X) (i : Fin 10) :
    time R (xPin R r c i) = r.val * 21 + 11 + i.val := xTime r i

theorem z_unique {r s : Fin (T + 1)} {a b : Z} {i j : Fin 10}
    (e : zPin R r a i = zPin R s b j) : r = s ∧ a = b ∧ i = j := by
  have h := congrArg (time R) e
  rw [z_time, z_time] at h
  obtain rfl : r = s := Fin.ext (by omega)
  obtain rfl : i = j := Fin.ext (by omega)
  exact ⟨rfl, Sum.inl.inj ((operand R.sz false _).injective
    ((socket R _ _).injective e)), rfl⟩

theorem x_unique {r s : Fin (T + 1)} {a b : X} {i j : Fin 10}
    (e : xPin R r a i = xPin R s b j) : r = s ∧ a = b ∧ i = j := by
  have h := congrArg (time R) e
  rw [x_time, x_time] at h
  obtain rfl : r = s := Fin.ext (by omega)
  obtain rfl : i = j := Fin.ext (by omega)
  exact ⟨rfl, Sum.inl.inj ((operand R.sx true _).injective
    ((socket R _ _).injective e)), rfl⟩

theorem disjoint {r s : Fin (T + 1)} {a : Z} {b : X} {i j : Fin 10} :
    zPin R r a i ≠ xPin R s b j := by
  intro e
  have h := congrArg (time R) e
  rw [z_time, x_time] at h
  omega

theorem z_apart (r : Fin (T + 1)) (a : Z) (i : Fin 10) (q : P) (j : Fin (scan T)) :
    zPin R r a i ≠ data R T q j := by
  intro e
  have m : Sum.inl (r, zBeat (pulse i)) = (index T).symm j :=
    at_injective (Fin.ext ((congrArg (time R) e).trans (dataTime R _ _)))
  change zPin R r a i = dataPin R ((index T).symm j) q at e
  rw [← m, dataPin] at e
  exact Sum.inl_ne_inr ((operand R.sz false _).injective ((socket R _ _).injective e))

theorem x_apart (r : Fin (T + 1)) (a : X) (i : Fin 10) (q : P) (j : Fin (scan T)) :
    xPin R r a i ≠ data R T q j := by
  intro e
  have m : Sum.inl (r, xBeat (pulse i)) = (index T).symm j :=
    at_injective (Fin.ext ((congrArg (time R) e).trans (dataTime R _ _)))
  change xPin R r a i = dataPin R ((index T).symm j) q at e
  rw [← m, dataPin] at e
  exact Sum.inl_ne_inr ((operand R.sx true _).injective ((socket R _ _).injective e))

end Extraction

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

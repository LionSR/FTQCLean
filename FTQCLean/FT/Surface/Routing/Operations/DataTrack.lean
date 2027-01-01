/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Operand

/-!
# The uninterrupted data wire of a repeated scan

At each time the data coordinate is either at its own gate
or on the data side of a coupled check. At the final wait it
occupies its dedicated closing location.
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

noncomputable def time (a : Pin (R.Events T)) := (Offset.atScan R T a.1).val

def socket (r : Fin (T + 1)) (b : Beat) : Pin (R.Live b) ↪ Pin (R.Events T) where
  toFun a := (.inl ⟨(r, b), a.1⟩, a.2)
  inj' := by
    intro a c h
    exact Prod.ext (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Prod.mk.inj h).1)).2)
      (Prod.mk.inj h).2

theorem socket_time (r : Fin (T + 1)) (b : Beat) (a : Pin (R.Live b)) :
    time R (socket R r b a) = (Offset.atMoment (.inl (r, b))).val := rfl

noncomputable def dataPin : Moment T → P → Pin (R.Events T)
  | .inl (r, .inl _), q => socket R r single (q, false)
  | .inl (r, .inr (.inl a)), q => socket R r (zBeat a) (operand R.sz false a (.inr q))
  | .inl (r, .inr (.inr a)), q => socket R r (xBeat a) (operand R.sx true a (.inr q))
  | .inr _, q => (.inr q, false)

theorem dataTime (i : Moment T) (q : P) : time R (dataPin R i q) = (index T i).val := by
  rcases i with ⟨r, ⟨⟩|a|a⟩|⟨⟩ <;> rfl

theorem dataUnique (i : Moment T) : Function.Injective (dataPin R i) := by
  intro q v h
  rcases i with ⟨r, ⟨⟩|a|a⟩|⟨⟩ <;> rw [dataPin, dataPin] at h
  · exact (Prod.mk.inj ((socket R _ _).injective h)).1
  · exact Sum.inr.inj ((operand R.sz false a).injective ((socket R _ _).injective h))
  · exact Sum.inr.inj ((operand R.sx true a).injective ((socket R _ _).injective h))
  exact Sum.inr.inj (Prod.mk.inj h).1

noncomputable def data (T : ℕ) (q : P) : Fin (scan T) ↪ Pin (R.Events T) where
  toFun i := dataPin R ((index T).symm i) q
  inj' := by
    intro i j e
    have h := congrArg (time R) e
    simp only [dataTime, Equiv.apply_symm_apply] at h
    exact Fin.ext h

theorem data_time (q : P) (i : Fin (scan T)) : time R (data R T q i) = i.val :=
  (dataTime R _ _).trans (congrArg Fin.val ((index T).apply_symm_apply i))

end Extraction

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

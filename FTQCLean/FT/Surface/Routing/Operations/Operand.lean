/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Positions

/-!
# Ten successive physical pins per check ancilla

Both scans use the native gate and idle locations of the
circuit ledger. A coupled check and data wire have the same
fault address and distinct operand labels.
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

def pulse (i : Fin 10) : Pulse := Memory.Extraction.pulses[i.val]'i.isLt

def zStep (i : Fin 10) : Fin 21 := ⟨1 + i.val, by omega⟩
def xStep (i : Fin 10) : Fin 21 := ⟨11 + i.val, by omega⟩

theorem zBeat_eq : ∀ i, beats[(zStep i).val]'(zStep i).isLt = zBeat (pulse i) := by decide
theorem xBeat_eq : ∀ i, beats[(xStep i).val]'(xStep i).isLt = xBeat (pulse i) := by decide

theorem zTime (r : Fin (T + 1)) (i : Fin 10) :
    (Offset.atMoment (.inl (r, zBeat (pulse i)))).val = r.val * 21 + 1 + i.val := by
  have h := at_round r (zStep i)
  rw [zBeat_eq] at h
  exact h.trans (Nat.add_assoc ..).symm

theorem xTime (r : Fin (T + 1)) (i : Fin 10) :
    (Offset.atMoment (.inl (r, xBeat (pulse i)))).val = r.val * 21 + 11 + i.val := by
  have h := at_round r (xStep i)
  rw [xBeat_eq] at h
  exact h.trans (Nat.add_assoc ..).symm

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]

noncomputable def operand (S : Scan P C) (x : Bool) (a : Pulse) : C ⊕ P ↪ Pin (S.Occurrence a) where
  toFun w := (S.atGate x a w, (S.slot a w).2)
  inj' := by
    intro u v h
    apply S.slot_injective a
    have e := congrArg (S.locate a) (Prod.mk.inj h).1
    change S.locate a (S.atGate x a u) = S.locate a (S.atGate x a v) at e
    simp only [Scan.atGate, Scan.native_address] at e
    exact Prod.ext e (Prod.mk.inj h).2

end Extraction

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

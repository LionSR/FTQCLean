/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Bounds

/-!
# The last physical pulse of every factory leaf

At the base size there is no growth. Its last operation is one
joint CNOT and three spectator waits. At larger sizes every
coordinate comes from the final strip's Bell feedback layer.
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

namespace PatchWire

open Calendar (Key)

/-- Legs zero and one share the mark of the physical CNOT. -/
def gateAt (j : Fin 5) : Fin 5 → Raw.Idle.Address × Bool :=
  ![(.inl (.inr j), false), (.inl (.inr j), true),
    (.inr (j, 0), false), (.inr (j, 1), false), (.inr (j, 2), false)]

theorem gate_unique : ∀ j a b, gateAt j a = gateAt j b → a = b := by decide

theorem gate_time : ∀ j i, Calendar.rawTime (gateAt j i).1 = j.succ := by decide

noncomputable def raw (j : Fin 5) : Raw.Wire ↪ Raw.Idle.Address × Bool where
  toFun q := gateAt j ((Equiv.ofBijective _ (Raw.Idle.covers j)).symm q)
  inj' _ _ h := (Equiv.ofBijective _ (Raw.Idle.covers j)).symm.injective
    (gate_unique _ _ _ h)

theorem raw_gate (j i : Fin 5) :
    raw j (Raw.Idle.wires j i) = gateAt j i :=
  congrArg (gateAt j) ((Equiv.ofBijective _ (Raw.Idle.covers j)).symm_apply_apply i)

noncomputable def leaf : (K : ℕ) → SurfaceQubit (K + 1) ↪ Seed.Sites K × Bool
  | 0 => {
      toFun := fun q => (.inl (.inl (raw 4 q).1), (raw 4 q).2)
      inj' := by
        intro a b h
        have e := Prod.mk.inj h
        exact (raw 4).injective (Prod.ext (Sum.inl.inj (Sum.inl.inj e.1)) e.2) }
  | K + 1 => {
      toFun := fun q => (.inr (⟨Fin.last K, .inr q⟩, .feedback), false)
      inj' := by
        intro a b h
        have e := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).1)).1
        exact Sum.inr.inj (eq_of_heq (Sigma.mk.inj e).2) }

theorem leaf_time (q : SurfaceQubit (K + 1)) :
    Calendar.seedTime (leaf K q).1 + 1 = 6 + growTime K := by
  cases K with
  | zero =>
    change (Calendar.rawTime (gateAt 4
      ((Equiv.ofBijective _ (Raw.Idle.covers 4)).symm q)).1).val + 1 = _
    rw [gate_time]
    rfl
  | succ k =>
    change Calendar.growStart k true + (Offset.atPulse (k + 1) .feedback).val + 1 = _
    rw [add_assoc, Offset.feedback]
    exact (Calendar.growth_chain k).2

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

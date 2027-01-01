/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Banks

/-!
# Wire birth, handoff and retirement

An elementary location reserves at most two wire ends. The two
ends of a CNOT or CZ share its single fault address. Keeping a
qubit live requires a link to an end at the very next layer, even
for a spectator. A link means that the same physical carrier
continues, independently of what quantum gate acts on it.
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

open Calendar (Key)

abbrev Leg (K r n k : ℕ) := Key K r n k × Bool
abbrev Wire (K r n : ℕ) := Epoch.Slot K r n × Bool

noncomputable def instant (a : Leg K r n k) := Epoch.time a.1
noncomputable def place (a : Leg K r n k) : Wire K r n := (Epoch.slot a.1, a.2)

theorem at_layer {a b : Leg K r n k} (e : instant a = instant b)
    (h : place a = place b) : a = b :=
  Prod.ext (Epoch.simultaneous e (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- A choice of executed operands and connections along a branch.
Adjacency rules out a wire that waits off the occurrence ledger. -/
structure Flow (K r n k : ℕ) where
  used : Leg K r n k → Prop
  link : Leg K r n k → Leg K r n k → Prop
  connected : ∀ {a b}, link a b → used a ∧ used b
  next : ∀ {a b}, link a b → instant b = instant a + 1
  forward : ∀ {a b c}, link a b → link a c → b = c
  backward : ∀ {a b c}, link a c → link b c → a = b

namespace Flow

variable (C : Flow K r n k)

/-- A qubit is first supplied here and takes no earlier input. -/
def born (b : Leg K r n k) := C.used b ∧ ¬ ∃ a, C.link a b

/-- This carrier is measured or discarded after its last operation. -/
def retires (a : Leg K r n k) := C.used a ∧ ¬ ∃ b, C.link a b

theorem birth_or_link {b : Leg K r n k} (h : C.used b) :
    C.born b ∨ ∃! a, C.link a b := by
  by_cases g : ∃ a, C.link a b
  · obtain ⟨a, ha⟩ := g
    exact .inr ⟨a, ha, fun _ hx => C.backward hx ha⟩
  exact .inl ⟨h, g⟩

theorem retire_or_link {a : Leg K r n k} (h : C.used a) :
    C.retires a ∨ ∃! b, C.link a b := by
  by_cases g : ∃ b, C.link a b
  · obtain ⟨b, hb⟩ := g
    exact .inr ⟨b, hb, fun _ hx => C.forward hx hb⟩
  exact .inl ⟨h, g⟩

theorem initial {b : Leg K r n k} (h : C.used b) (e : instant b = 0) : C.born b := by
  refine ⟨h, ?_⟩
  rintro ⟨a, q⟩
  have := C.next q
  omega

theorem final {a : Leg K r n k} (h : C.used a)
    (e : instant a + 1 = depth K r k) : C.retires a := by
  refine ⟨h, ?_⟩
  rintro ⟨b, q⟩
  exact (ne_of_lt (Epoch.before b.1)) ((C.next q).trans e)

end Flow

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

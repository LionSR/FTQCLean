/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Delivery

/-!
# Wiring every reserved preparation to its Bell input

The only jobs used for this step are the Bell supplies.
Register inputs, resets, candidate startup and fallback
preparations remain available to the patch network.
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

namespace Global

open PatchWire (Q Product side emit inlet)
open Calendar (Key)

variable (mode : PatchWire.Port K r n k → Bool)

theorem valid : (base mode).disjoint (delivery K r n k) := by
  apply Matching.disjoint_pair
  · rintro (⟨a, p, b, q⟩|x)
    · exact released mode (Job.ancilla a p b) q
    exact released mode (job n x) (point n x)
  rintro (⟨a, p, b, q⟩|⟨s, p, x⟩)
  · exact ancilla mode a (side b q) p
  exact strip mode s x p

noncomputable def internal := (base mode).add (delivery K r n k) (valid mode)

theorem internal_time : (internal mode).timed instant :=
  (timed mode).add (delivery_time _ _ _ _) (valid mode)

theorem apart_out (d : Feed K r n k) (x : Product K r n k) (q : Q K) :
    give d ≠ emit x q := by
  intro e
  have h := congrArg tag e
  rcases d with ⟨a, p, b, v⟩|z <;> rcases x with ⟨i, y⟩|⟨i, u⟩|s
  · exact Sum.inr_ne_inl h
  · exact Sum.inl_ne_inr (Prod.mk.inj
      (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).2
  · exact Sum.inr_ne_inl (Sum.inr.inj h)
  · exact Sum.inr_ne_inl h
  · exact Sum.inr_ne_inl (Sum.inr.inj (Sum.inr.inj h))
  exact Sum.inr_ne_inl (Sum.inr.inj h)

theorem apart_in (d : Feed K r n k) (a : PatchWire.Port K r n k × Bool) (s : Bool) (q : Q K) :
    take d ≠ inlet a s q := by
  intro e
  rcases d with ⟨b, p, f, v⟩|z
  · have h := (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj e).1)).2
    cases s
    · exact Sum.inr_ne_inl h
    exact Sum.inr_ne_inl (Sum.inr.inj h)
  exact Sum.inr_ne_inl (Prod.mk.inj e).1

theorem sender (x : Product K r n k) (q : Q K) : (internal mode).sink (emit x q) :=
  Matching.sink.add (product mode x q)
    (Matching.pair_out fun d => apart_out d x q) (valid mode)

theorem receiver (a : PatchWire.Port K r n k × Bool) (s : Bool) (q : Q K) :
    (internal mode).source (inlet a s q) :=
  Matching.source.add (input mode a s q)
    (Matching.pair_in fun d => apart_in d a s q) (valid mode)

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

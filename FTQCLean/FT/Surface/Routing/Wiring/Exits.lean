/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Full

/-!
# Birth, retirement and unused products

Only two kinds of edges can continue a wire across local circuits.
They deliver an ancilla or a selected patch. In particular an
unselected product, even if perfectly good, has no consumer.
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

open PatchWire (Network Cable)

variable (G : Network K r n k)

theorem born {a : Leg K r n k} (h : (flow G).used a)
    (e : (base (mode G)).source a) (s : ∀ d, take d ≠ a)
    (u : ∀ x ∈ G.board, ∀ q, inlet x.dst x.surgery q ≠ a) :
    (flow G).born a := by
  refine ⟨h, ?_⟩
  rintro ⟨b, (p|⟨d, _, l⟩)|⟨⟨x, q⟩, _, j⟩⟩
  · exact e b p
  · exact s d l
  exact u x.val x.property (x.val.rename q) j

theorem retired {a : Leg K r n k} (h : (flow G).used a)
    (e : (base (mode G)).sink a) (s : ∀ d, give d ≠ a)
    (u : ∀ x ∈ G.board, ∀ q, emit x.src q ≠ a) :
    (flow G).retires a := by
  refine ⟨h, ?_⟩
  rintro ⟨b, (p|⟨d, l, _⟩)|⟨⟨x, q⟩, j, _⟩⟩
  · exact e b p
  · exact s d l
  exact u x.val x.property q j

theorem discarded (x : Product K r n k) (q : Q K) (h : (flow G).used (emit x q))
    (u : ∀ c ∈ G.board, c.src ≠ x) : (flow G).retires (emit x q) :=
  retired G h (product _ _ _) (fun d => apart_out d x q)
    (fun c hc _ e => u c hc (PatchWire.emit_unique e).1)

theorem complete (x : Product K r n k) (q : Q K) (h : (flow G).used (emit x q)) :
    (flow G).retires (emit x q) ↔ ∀ c ∈ G.board, c.src ≠ x := by
  refine ⟨?_, discarded G x q h⟩
  rintro a c hc rfl
  exact a.2 ⟨_, contact G c hc q⟩

theorem prepared (j : Basis.Slot K r n k) {a : Pin (Job.circuit j).Event}
    (h : (Preparation.edges j).live a) (g : (Preparation.edges j).source a) :
    (flow G).born (jobPin j a) := by
  refine born G (job_live G h)
    (Part.source _ (separate (mode G)) (i := .inr (.inr j)) (a := a) g) ?_ ?_
  · rintro (⟨i, p, b, q⟩|⟨s, p, e⟩) t
    · exact Sum.inl_ne_inr (Prod.mk.inj t).1
    exact Sum.inl_ne_inr (Sum.inr.inj (Prod.mk.inj t).1)
  exact fun _ _ _ t => Sum.inl_ne_inr (Prod.mk.inj t).1

theorem bare (s : Seeds r k) (q : Raw.Wire) :
    (flow G).born (seedPin n s (pins (Growing.initial K) (.inl (.inl q), false))) := by
  refine born G (occupied G _)
    (Part.source _ (separate (mode G)) (i := .inr (.inl s))
      (a := pins (Growing.initial K) (.inl (.inl q), false)) (Growing.born K q)) ?_ ?_
  · rintro (⟨i, p, b, v⟩|⟨u, p, e⟩) t
    · exact Sum.inl_ne_inr (Prod.mk.inj t).1
    exact Sum.inr_ne_inl (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj t).1))).2
  exact fun _ _ _ t => Sum.inl_ne_inr (Prod.mk.inj t).1

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

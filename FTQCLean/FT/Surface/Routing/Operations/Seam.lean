/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Arrival

/-!
# Lifetime of the surgery bridge

The intermediate seam coordinates are born at the opening
layer and retired at the final data pulse of the merged scan.
No patch input or Bell terminal consumes or supplies a bridge.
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

variable (i : PatchWire.Port K r n k) (q : Fin (K + 1))

def bridge (x : Pin ((Merged.checks (K + 1)).Events (K + 1))) : Leg K r n k :=
  rowPin i (right (left x))

def fresh := bridge i (PatchWire.enter (Merged.checks (K + 1)) (K + 1) (.inr q), false)

def endAt := bridge i (.inr (.inr q), false)

theorem fresh_bridge : (flow G).born (fresh i q) := by
  let p := PatchWire.enter (Merged.checks (K + 1)) (K + 1) (.inr q)
  have first : (Row.edges K (mode G i)).source (right (left (p, false))) := by
    refine Matching.source.add (right_in _ (left_in _
      (Extraction.start (Merged.checks (K + 1)) (K + 1) (.inr q))))
      (Matching.pair_in ?_) (Row.available K _)
    intro w h
    exact Sum.inr_ne_inl (Sum.inr.inj (Prod.mk.inj h).1)
  refine born G (occupied G _)
    (Part.source _ (separate (mode G)) (i := .inl i) (a := right (left (p, false))) first) ?_ ?_
  · rintro (⟨a, b, c, t⟩|d) e
    · exact Sum.inr_ne_inl (Sum.inr.inj (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj e).1)).2)
    exact Sum.inr_ne_inl (Prod.mk.inj e).1
  intro x _ v e
  have h := (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj e).1)).2
  change PatchWire.newInput x.surgery (side x.dst.2 v) = Sum.inr (Sum.inl p) at h
  generalize x.surgery = b at h
  cases b
  · exact Sum.inl_ne_inr h
  exact Sum.inl_ne_inr (eq_of_heq (Sigma.mk.inj
    (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h)))).2)

theorem retire_bridge : (flow G).retires (endAt i q) := by
  let p : Pin (Local K) := right (left (.inr (.inr q), false))
  have last : (Row.edges K (mode G i)).sink p := by
    refine Matching.sink.add (right_out _ (left_out _
      (Extraction.finish (Merged.checks (K + 1)) (K + 1) (.inr q))))
      (Matching.pair_out ?_) (Row.available K _)
    intro w h
    change Row.leave K (mode G i) w = p at h
    generalize mode G i = s at h
    cases s
    · exact Sum.inl_ne_inr (Prod.mk.inj h).1
    exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj h).1)))
  refine retired G (occupied G _)
    (Part.sink _ (separate (mode G)) (i := .inl i) (a := p) last) ?_ ?_
  · rintro (⟨a, b, c, t⟩|d) e <;> exact Sum.inr_ne_inl (Prod.mk.inj e).1
  intro x _ v e
  generalize x.src = y at e
  rcases y with ⟨a, b⟩|⟨a, z⟩|s
  · exact Sum.inr_ne_inl (Sum.inr.inj (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj e).1)).2)
  · exact Sum.inr_ne_inl (Prod.mk.inj e).1
  exact Sum.inr_ne_inl (Prod.mk.inj e).1

theorem seam :
    (flow G).born (fresh i q) ∧ (flow G).Chain (fresh i q) (endAt i q) ∧
    (flow G).retires (endAt i q) :=
  ⟨fresh_bridge G i q,
    Extraction.data_path (flow G) (Merged.checks (K + 1)) _ (.inr q)
      (bridge i) (fun _ _ => merge G i), retire_bridge G i q⟩

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

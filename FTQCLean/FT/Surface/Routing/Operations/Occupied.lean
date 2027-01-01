/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Both
import FTQCLean.FT.Surface.Routing.Wiring.Track

/-!
# Witnessing the actual occupancy of an operand

A path with at least one link has a live operand at each of
its positions. Each such witness is preserved when more wiring
is added, or when the path is placed in a larger table.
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

variable {A B I : Type} {F G : Matching A} {x : A}

def Matching.live (F : Matching A) (x : A) := ¬ F.source x ∨ ¬ F.sink x

theorem Matching.arrival {a : A} (h : F.edge a x) : F.live x :=
  Or.inl (fun e => e _ h)

theorem Matching.departure {b : A} (h : F.edge x b) : F.live x :=
  Or.inr (fun e => e _ h)

theorem Matching.live.map {H : Matching B} {f : A → B} (h : F.live x)
    (g : ∀ ⦃a b⦄, F.edge a b → H.edge (f a) (f b)) : H.live (f x) :=
  h.imp (fun e p => e fun _ d => p _ (g d)) (fun e p => e fun _ d => p _ (g d))

theorem Matching.live.add (h : F.live x) (g : F.disjoint G) :
    (F.add G g).live x :=
  h.map (f := id) (fun _ _ e => Or.inl e)

theorem Matching.live.extra (h : G.live x) (g : F.disjoint G) :
    (F.add G g).live x :=
  h.map (f := id) (fun _ _ e => Or.inr e)

theorem Part.live (D : I → Part A) (g : Part.separate D) {i : I} {a : (D i).Port}
    (h : (D i).localEdges.live a) : (Part.parallel D g).live ((D i).atPort a) :=
  h.map (fun _ _ e => Part.link D g e)

theorem left_live {F : Matching (Pin A)} (H : Matching (Pin B)) {a : Pin A}
    (h : F.live a) : (both F H).live (left a) :=
  h.map (fun _ _ e => left_link _ e)

theorem right_live (F : Matching (Pin A)) {H : Matching (Pin B)} {a : Pin B}
    (h : H.live a) : (both F H).live (right a) :=
  h.map (fun _ _ e => right_link _ e)

theorem chain.live {d : ℕ} (h : 0 < d) (i : Fin (d + 1)) : (chain d).live i := by
  by_cases e : i = 0
  · refine Or.inr fun g => ?_
    have eq := congrArg Fin.val (e.symm.trans ((chain.real d i).2.mp g))
    exact h.ne eq
  exact Or.inl fun p => e ((chain.real d i).1.mp p)

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

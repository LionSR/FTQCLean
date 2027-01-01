/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Supply

/-!
# All 1,146 simultaneous steps in one retry

The clock and pair wiring are fixed for each instruction path
through the round. The last retained coordinate is the factory
target. Its wire and the separate fallback both remain free.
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

open Relay.Tree (slot child)

variable {d t : ℕ}

namespace Bench

variable (P : Plant K r n k t (d + 1)) (c : Retry) (F : Stored P c)


variable (a : Fin 1146 → Step 6)

noncomputable def pipeline : Pipeline K r n k 6 2 (t + duration K d) 1146 where
  size := rfl
  input := startup P c
  rack := rack P c F
  step := a

theorem proper : (pipeline P c F a).FitsIn F.all (P.area c none) where
  fresh := partition P c F
  input _ := Or.inl (P.active c (.inr (0, .inr ())) 0)
  wires := zone P c
  supplies j := by
    change Accepts F.all _ (packet P c F j)
    rw [packet]
    split
    · exact Or.inl (zone P c j 0)
    next u _ => exact Or.inr (F.free u)

theorem ends (K d t : ℕ) :
    t + duration K d + 1146 * span (K + 1) = t + duration K (d + 1) := by
  rw [duration_next, Nat.add_assoc]
  rfl

noncomputable def result : Parcel K r n k (t + duration K (d + 1)) where
  net := (Pipeline.fits (proper P c F a)).join
  source := ((pipeline P c F a).final (by decide)).source target
  label := ((pipeline P c F a).final (by decide)).label target
  release := (((pipeline P c F a).final (by decide)).done target).trans (ends _ _ _)
  free := Pipeline.outgoing_free (proper P c F a) (by decide) target

theorem inside : (result P c F a).net.region ⊆ P.attempt c :=
  Set.union_subset (F.bounded (fun u => P.within_area c (some u))) (P.within_area c none)

theorem earlier : F.all.board ⊆ (result P c F a).net.board := fun _ h => Or.inl h

theorem running (j : Fin 1146) (i : Fin 6) :
    (pipeline P c F a).route.contact (j, i) ∈ (result P c F a).net.board :=
  Or.inr ⟨(j, i), rfl⟩

def fallback : Product K r n k :=
  .inr (.inl (P.line 0 Setup.anchor, .inr (.inr true)))

theorem fallback_time : ready (fallback P) = t + duration K (d + 1) :=
  (P.preparation 0 Setup.anchor (.inr (.inr (.inr true)))).trans
    (congrArg (t + ·) (Calendar.fallback K d))

theorem backup (G : Stored P 0) : (result P 0 G a).net.free (fallback P) := by
  refine (Pipeline.fits (proper P 0 G a)).release
    (Or.inl (P.active 0 (.inr (0, .inr ())) 0)) ?_
  rintro ⟨j, u⟩
  rw [fallback_time, ← ends]
  have h : ready ((pipeline P 0 G a).route.fromPatch (j, u)) =
      cut K (t + duration K d) 1146 j := ((pipeline P 0 G a).before j).done u
  rw [h]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right j.isLt (nonempty _)) _

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

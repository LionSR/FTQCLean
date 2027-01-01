/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Leaf

/-!
# Physical exits of zero, plus and Y preparations

The last basis pulse has one output. A folded Y preparation ends
on an S or inverse S at a fixed point, and one shared CZ on each
two-cycle. Both output coordinates stay attached to that gate.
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

variable {m : ℕ}

noncomputable def foldEnd (m : ℕ) : SurfaceQubit m ↪ Fold.Site m × Bool where
  toFun q := (Fold.owner q, decide (¬ Fold.lead q))
  inj' := by
    intro a b e
    obtain ⟨h, p⟩ := Prod.mk.inj e
    by_cases x : Fold.lead a <;> by_cases y : Fold.lead b
    · rw [Fold.owner, Fold.owner, dite_eq_left x, dite_eq_left y] at h
      exact congrArg Subtype.val h
    · simp [x, y] at p
    · simp [x, y] at p
    rw [Fold.owner, Fold.owner, dite_eq_right x, dite_eq_right y] at h
    exact (Fold.tau m).injective (congrArg Subtype.val h)

theorem fold_mark (f : Fold.Site m → Stamp) (q : SurfaceQubit m) :
    Fold.leg f q =
      let e := foldEnd m q
      if e.2 then (f e.1).2 else (f e.1).1 := by
  change Fold.leg f q = if decide (¬ Fold.lead q) then (f (Fold.owner q)).2
    else (f (Fold.owner q)).1
  by_cases h : Fold.lead q <;> simp [Fold.leg, h]

noncomputable def finish (m : ℕ) :
    (b : Kind) → SurfaceQubit m ↪ (b.prepare m).Event × Bool
  | .basis _ => {
      toFun := fun q => ((square m).last q, false)
      inj' := fun _ _ h => Sum.inr.inj (Prod.mk.inj h).1 }
  | .y => {
      toFun := fun q => (.inr (foldEnd m q).1, (foldEnd m q).2)
      inj' := by
        intro a b h
        have e := Prod.mk.inj h
        exact (foldEnd m).injective (Prod.ext (Sum.inr.inj e.1) e.2) }

theorem finish_time (b : Kind) (q : SurfaceQubit m) :
    (Calendar.kindTime m b (finish m b q).1).val + 1 =
      scan (Fintype.card (SurfaceQubit m)) + Calendar.extraBeat b := by
  cases b with
  | basis p =>
    exact Offset.last_scan (T := Fintype.card (SurfaceQubit m)) (square m).R q
  | y => rfl

theorem job_end (a : PortIndex K r n k) (x : Aim) (q : SurfaceQubit (K + 1)) :
    let j : Basis.Slot K r n k := .inl (a, x)
    let e : (Job.circuit j).Event := (finish (K + 1) (purpose x) q).1
    Epoch.time (.inr (.inr ⟨j, e⟩)) + 1 = Epoch.due j := by
  intro j e
  rw [Epoch.job_time, Nat.add_assoc, ← (Epoch.ready j).1]
  exact congrArg (Epoch.beginAt j + ·) (finish_time (purpose x) q)

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

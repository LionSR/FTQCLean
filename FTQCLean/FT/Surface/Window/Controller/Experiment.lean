/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Support
import FTQCLean.FT.Surface.Window.Controller.Witness

/-!
# A marked live input and its adaptive output law

For any live padded input the error is placed at a fixed physical
read location. At that seed the lost-carry test is exercised with
unit mass even in the full draw of layouts and visible results.
For this particular one-fault experiment the output law is exact.
The theorem uses no lower bound on any private measurement weight.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Memory.Extraction (xStamp)
open Initialization.Patch (readAt)
open Initialization.Patch.Spike (fault second Handoff every_tape)
open Route (marks)
open Timed.Calendar (Key idOf)

namespace Boundary

variable {K r n k : ℕ}

open Timed (start)

variable {Y : Type} (hk : 0 < k) (P : Logical.Circuit n Y k) (x : Logical.Bits n)
    (a : Relay.RowIndex K r (Timed.Pad.width n) k)

/-- At the marked draw, the two endpoints and both possible residuals
are witnessed in every positive branch of the actual execution. -/
def Exercised : Prop :=
  ∀ v, 0 < (execute (path a) marks x hk P true).weight v →
    Seen a ((Timed.Pad.choose n).bits x) v.1

theorem visible (hb : 4 ≤ K + 2)
    (v : (execute (path a) marks x hk P true).Tape)
    (pos : 0 < (execute (path a) marks x hk P true).weight v) :
    Seen a ((Timed.Pad.choose n).bits x) v.1 := by
  apply positive a _ hb
  refine lt_of_le_of_ne ((stock a _).nonneg _) ?_
  intro h
  apply pos.ne
  simp only [execute, Timed.SpaceTime.PatchWire.RunLog.branches,
    Timed.SpaceTime.PatchWire.RunLog.sample, Draw.bind]
  change 0 = (stock a ((Timed.Pad.choose n).bits x)).weight v.1 * _
  rw [← h, zero_mul]

theorem experiment (n : ℕ) (hk : 0 < k) :
    ∃ K r, 4 ≤ K + 2 ∧ ∀ (i : Fin (Timed.Pad.width n)) (p : ℝ), 0 < p → p ≤ 1 →
      let a := Basis.atData K r hk i
      let f := path a
      IsLocalStochastic (fiberWeight f (bernoulliWeight p)) (fun _ => p) ∧
      Timed.SpaceTime.Epoch.time (key a) < start K r ∧
      ∀ {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k) (x : Logical.Bits n),
        Exercised hk P x a ∧
        layoutLaw f marks x hk P (bernoulliWeight p) = P.law (Logical.ket x) := by
  obtain ⟨K, r, size, pay⟩ := fit (Timed.Pad.width n) hk 1
  refine ⟨K, r, size, ?_⟩
  intro i p hp h1 a f
  refine ⟨Bell.LastPulse.coin _ hp.le h1, before hk i, ?_⟩
  intro Y _ P x
  refine ⟨visible hk P x a size, ?_⟩
  have ok (ω) := clear hk f (Timed.fuse marks) pay (ω := ω)
    (by cases ω <;> simp [f, path, Bell.LastPulse.path])
  rw [forget]
  funext y
  unfold outputLaw
  rw [Fintype.sum_bool, ideal _ _ x hk P (ok true), ideal _ _ x hk P (ok false), ← add_mul]
  simp [bernoulliWeight]

end Boundary

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

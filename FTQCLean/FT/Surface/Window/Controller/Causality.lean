/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Network

/-!
# Dependence on past physical readouts only

Compare arbitrary seeds and private tapes, including branches of
zero weight. If every earlier reported bit agrees, then every bit
in the bank agrees before this layer. In particular later faults
cannot leak into a controller through the choice of its driver.
No equality of nonmeasurement fault labels is needed.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Timed.SpaceTime Timed.SpaceTime.Epoch
open Timed.Calendar (Wired supply signal)
open Initialization.Patch (Slots Controller)

namespace Feedback

variable {K r n k m : ℕ} {Ω : Type}

variable (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n) (C : Network path L x) (ω ψ : Ω)
    (u : (sample path (Timed.fuse L) x ω).Tape)
    (v : (sample path (Timed.fuse L) x ψ).Tape)

def Past (t : ℕ) : Prop :=
  ∀ (j : Basis.Slot K r n k) (a : (Job.circuit j).Event),
    Epoch.time (.inr (.inr ⟨j, a⟩)) < t → (C j).report ω (u j) a = (C j).report ψ (v j) a

theorem causal (t : ℕ) (h : Past path L x C ω ψ u v t) :
    bank (controls path L x C ω u) t = bank (controls path L x C ψ v) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih fun j a ha => h j a (Nat.lt_succ_of_lt ha)
    have eq : visit (controls path L x C ω u) t = visit (controls path L x C ψ v) t := by
      funext s j
      unfold visit
      split
      · next hj =>
        have same : (controls path L x C ω u j).next (t - beginAt j) =
            (controls path L x C ψ v j).next (t - beginAt j) := by
          apply (C j).port.present
          intro a ha
          apply h
          rw [job_time]
          have := hj.1
          omega
        have first : (controls path L x C ω u j).start = (controls path L x C ψ v j).start :=
          rfl
        simp only [update, same, first]
      rfl
    rw [bank, bank, prev, eq]

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

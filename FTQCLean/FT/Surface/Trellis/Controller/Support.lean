/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Dispatch
import FTQCLean.FT.Surface.Window.Controller.Compiled

/-!
# Support invariance for the installed decoder

Gate labels on the inactive complement never reach a preparation,
a seed, a factory or the register. This includes the last phase
layer and the inputs. No noise-rate hypothesis is needed.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

namespace Compiled

open Relay.Ledger (mem_restrict)
open Buffered.Compiled (pulses stamps_eq)

variable {K r n k : ℕ} {Ω Y : Type} [DecidableEq Y]

private theorem squares (m : ℕ) (u : Kind)
    (q : Ω → Finset (u.prepare m).Event)
    (a b : Ω → (u.prepare m).Event → Stamp)
    (h : ∀ ω i, i ∈ q ω → a ω i = b ω i) (ω : Ω) :
    Job.onlineSquare m u q a ω = Job.onlineSquare m u q b ω := by
  cases u with
  | basis p =>
    rw [Job.onlineSquare, Job.onlineSquare, pulses (square m) q a b h ω]
  | y =>
    have init : Fold.input q a ω = Fold.input q b ω := by
      unfold Fold.input
      apply pulses
      intro ψ i hi
      apply h
      exact (mem_restrict _ _ _ _).mp hi
    have last : Fold.after q a ω = Fold.after q b ω := by
      funext i
      unfold Fold.after
      split
      · exact h _ _ ‹_›
      rfl
    rw [Job.onlineSquare, Job.onlineSquare, init, last]

private theorem jobs (j : Job K (Relay.PortIndex K r n k) (Relay.Seeds r k))
    (q : Ω → Finset (Job.circuit j).Event) (a b : Ω → (Job.circuit j).Event → Stamp)
    (h : ∀ ω i, i ∈ q ω → a ω i = b ω i) (ω : Ω) :
    Job.onlineJob j q a ω = Job.onlineJob j q b ω := by
  rcases j with ⟨z, y⟩|⟨c, i, p, _|_⟩
  · rw [Job.onlineJob]
    exact squares _ _ q a b h ω
  · exact congrArg ((Job.wide i).onlineDraw p) (pulses (Job.wide i) q a b h ω)
  · exact congrArg ((Job.tall i).onlineDraw p) (pulses (Job.tall i) q a b h ω)

section Support

variable (q : Ω → Finset (Location K r n k)) (a b : FaultLabels Ω K r n k)
    (h : ∀ ω i, i ∈ q ω → a ω i = b ω i)

include h

theorem sample_eq (x : Logical.Bits n) (ω : Ω) :
    sample q a x ω = sample q b x ω := by
  have hh (j : Basis.Slot K r n k) (ψ : Ω) (e : (Job.circuit j).Event)
      (he : e ∈ Lots.sub Job.circuit (Route.fresh q) j ψ) :
      Lots.marks Job.circuit (Route.freshMarks a) j ψ e =
      Lots.marks Job.circuit (Route.freshMarks b) j ψ e := by
    simp only [Lots.sub, Route.fresh, mem_restrict] at he
    exact h ψ _ he
  have p : Basis.pulses q a ω = Basis.pulses q b ω := by
    funext j
    exact pulses (square (K + 1)) _ _ _ (hh (Basis.site j)) ω
  have reg : regular q a ω = regular q b ω := by
    funext j
    exact jobs j _ _ _ (hh j) ω
  unfold sample source
  rw [reg, p]

theorem same_physical (x : Logical.Bits n) (fit : Timed.Fits n) (hk : 0 < k)
    (P : Logical.Circuit n Y k) (ω : Ω) :
    physical q a x hk P fit ω = physical q b x hk P fit ω := by
  have marks (ψ i) (hit : i ∈ q ψ) : Timed.fuse a ψ i = Timed.fuse b ψ i := by
    cases i with
    | inl i => simp only [Timed.fuse, h ψ _ hit]
    | inr i => exact h ψ _ hit
  have ports : Route.port q (Timed.fuse a) = Route.port q (Timed.fuse b) := by
    unfold Route.port Route.device
    rw [stamps_eq q _ _ marks]
  have seeds : Route.leaf q (Timed.fuse a) = Route.leaf q (Timed.fuse b) := by
    unfold Route.leaf Route.stage Route.encoder Route.native Route.leafLabels
    rw [stamps_eq q _ _ marks]
  unfold physical Timed.Clock.controllerRun Timed.root panel leaves Timed.bank row
  rw [sample_eq q _ _ marks, ports, seeds]

end Support

end Compiled

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

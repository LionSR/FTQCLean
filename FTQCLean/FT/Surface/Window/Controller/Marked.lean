/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Model

/-!
# Marks outside the physical support

Two label functions that agree on every faulty occurrence give
the same physical output on every seed. This follows the actual
preparation draw through square patches, folded Y supplies and
both kinds of growth strips. The extracted stamps agree on the
other jobs, including the recursive factory and active register.
The result needs no distribution or good-event hypothesis.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

namespace Compiled

variable {K r n k : ℕ} {Ω Y : Type} [DecidableEq Y]

open Memory.Extraction (Plan)
open Relay.Ledger (mem_restrict)

/-- Unused fault labels cannot affect the preparation pulse. This
statement is independent of the classical recovery algorithm. -/
theorem pulses {P X Z : Type} [Fintype P] [DecidableEq P]
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (B : Initialization.Patch P X Z)
    (q : Ω → Finset B.Location) (a b : Ω → B.Location → Stamp)
    (h : ∀ ω i, i ∈ q ω → a ω i = b ω i) (ω : Ω) :
    B.draw q a ω = B.draw q b ω := by
  funext v t
  unfold Initialization.Patch.draw
  rw [Plan.draw, Plan.draw]
  split
  · next hv =>
      obtain ⟨e, he, ht⟩ := mem_map.mp hv
      have at_e (s : B.Location → Stamp) : B.table.expand s v t = s e := by
        have use := B.table.expand_at s e
        rw [ht] at use
        exact use
      exact (at_e _).trans ((h ω e he).trans (at_e _).symm)
  rfl

private theorem squares (m : ℕ) (u : Kind)
    (q : Ω → Finset (u.prepare m).Event)
    (a b : Ω → (u.prepare m).Event → Stamp)
    (h : ∀ ω i, i ∈ q ω → a ω i = b ω i) (ω : Ω) :
    Job.squareDraw m u q a ω = Job.squareDraw m u q b ω := by
  cases u with
  | basis p =>
    rw [Job.squareDraw, Job.squareDraw, pulses (square m) q a b h ω]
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
    rw [Job.squareDraw, Job.squareDraw, init, last]

private theorem jobs (j : Job K (Relay.PortIndex K r n k) (Relay.Seeds r k))
    (q : Ω → Finset (Job.circuit j).Event) (a b : Ω → (Job.circuit j).Event → Stamp)
    (h : ∀ ω i, i ∈ q ω → a ω i = b ω i) (ω : Ω) :
    Job.perform j q a ω = Job.perform j q b ω := by
  rcases j with ⟨z, y⟩|⟨c, i, p, _|_⟩
  · rw [Job.perform]
    exact squares _ _ q a b h ω
  · exact congrArg ((Job.wide i).buffered p (K + 2)) (pulses (Job.wide i) q a b h ω)
  · exact congrArg ((Job.tall i).buffered p (K + 2)) (pulses (Job.tall i) q a b h ω)

section Support

variable (q : Ω → Finset (Location K r n k)) (a b : FaultLabels Ω K r n k)
    (h : ∀ ω i, i ∈ q ω → a ω i = b ω i)

include h

theorem sample_eq (x : Logical.Bits n) (ω : Ω) :
    Buffered.sample q a x ω = Buffered.sample q b x ω := by
  have hh (j : Basis.Slot K r n k) (ψ : Ω) (e : (Job.circuit j).Event)
      (he : e ∈ Lots.sub Job.circuit (Route.fresh q) j ψ) :
      Lots.marks Job.circuit (Route.freshMarks a) j ψ e =
      Lots.marks Job.circuit (Route.freshMarks b) j ψ e := by
    simp only [Lots.sub, Route.fresh, mem_restrict] at he
    exact h ψ _ he
  have p : Basis.pulses q a ω = Basis.pulses q b ω := by
    funext j
    exact pulses (square (K + 1)) _ _ _ (hh (Basis.site j)) ω
  have reg : Buffered.regular q a ω = Buffered.regular q b ω := by
    funext j
    exact jobs j _ _ _ (hh j) ω
  unfold Buffered.sample Buffered.source
  rw [reg, p]

theorem stamps_eq : Route.stamps q a = Route.stamps q b := by
  funext ω z
  unfold Route.stamps
  split
  · next hz =>
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      rw [Route.saved, Route.saved]
      exact h ω _ ((mem_restrict _ _ _ _).mp hi)
  rfl

theorem evaluation (x : Logical.Bits n) (fit : Timed.Fits n) (hk : 0 < k)
    (P : Logical.Circuit n Y k) (ω : Ω) :
    Buffered.evaluate q a x fit hk P ω = Buffered.evaluate q b x fit hk P ω := by
  have ports : Route.port q a = Route.port q b := by
    unfold Route.port Route.device
    rw [stamps_eq q a b h]
  have seeds : Route.leaf q a = Route.leaf q b := by
    unfold Route.leaf Route.stage Route.encoder Route.native Route.leafLabels
    rw [stamps_eq q a b h]
  unfold Buffered.evaluate Buffered.batch Timed.roots Timed.root panel leaves
    Timed.run Timed.program Timed.bank row
  rw [sample_eq q a b h, ports, seeds]

theorem same_physical (x : Logical.Bits n) (fit : Timed.Fits n) (hk : 0 < k)
    (P : Logical.Circuit n Y k) (ω : Ω) :
    Buffered.physical q a x fit hk P ω = Buffered.physical q b x fit hk P ω := by
  rw [Buffered.physical_eq, Buffered.physical_eq]
  refine evaluation _ _ _ ?_ _ _ _ _ _
  intro ψ i hit
  cases i with
  | inl i => simp only [Timed.fuse, h ψ _ hit]
  | inr i => exact h ψ _ hit

end Support

end Compiled

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

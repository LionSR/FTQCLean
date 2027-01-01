/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Cycle
import FTQCLean.FT.Surface.Trellis.Scan.Checks

/-!
# One pair of strobes for both sheets and the seam latch

At a merge the first strobe feeds the old rows to the inherited
port and the full word to the parity port. The second strobe
feeds the outgoing Z port. No strobe observes a Bell outcome.
-/

open Finset Matrix ZFrame SurfaceComputation

namespace LatticeSurgery.Seam.Parallel

open Time Time.Detector
open Bell (Sheet MemTape MergeTape SplitTape sz sx)

namespace DecoderPort

open Frontier (memX memZ inherited Cycle)
open Noise

variable {m T : ℕ}

noncomputable def holdCycle (m T : ℕ) : Cycle (OldZ m) (SurfaceMergeXCheck m) (Hold m T) :=
  Cycle.two (memX m T) (memZ m T) id id

theorem hold_eq (o : Memory.Reports m T) : (holdCycle m T).finish o = memory o :=
  Cycle.outputs _ _ _ _ _

noncomputable def jointCycle (m T : ℕ) :
    Cycle (SurfaceMergeZCheck m) (SurfaceMergeXCheck m) (Joint m T) where
  start := ((0, Frontier.emptyBook _ _ _), (0, Frontier.emptyBook _ _ _),
    0, 0, Frontier.emptyBook _ _ _)
  early i s z :=
    ((inherited m T).push id i s.1 (z ∘ Sum.inl), s.2.1, Frontier.latch i s.2.2 z)
  late i s x := (s.1, (Frontier.split m T).push id i s.2.1 x, s.2.2)

theorem joint_eq (o : Reports m T) : (jointCycle m T).finish o = merge o := by
  suffices h : ∀ i ≤ T + 1, (jointCycle m T).run o i =
      ((inherited m T).prefixState id (fun j => (o j).1 ∘ Sum.inl) i,
        (Frontier.split m T).prefixState id (fun j => (o j).2) i,
        Frontier.collect (T := T) (fun j => (o j).1) i) from h _ le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    change i < T + 1 at hi
    rw [Cycle.run, dite_eq_left hi, ih (by omega), Frontier.Port.prefixState,
      Frontier.Port.prefixState, Frontier.collect]
    simp only [Frontier.sample, hi, ↓reduceDIte]
    rfl

theorem hold_feedback (o : Memory.Reports m T) :
    Bell.memDecode o = applyHold ((holdCycle m T).finish o) := by rw [hold_eq, mem]

theorem joint_feedback (o : SplitTape m T) :
    Bell.mergeDecode o = applyJoint ((jointCycle m T).finish o.1) := by rw [joint_eq, joint]

theorem sign_feedback (r : MergeTape m T) :
    Bell.parity r = Frontier.parity ((jointCycle m T).finish r.1.1).2.2 := by rw [joint_eq, bit]

end DecoderPort

namespace Register.Factory.Relay.Strip

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {T : ℕ} (G : CodeGrowth.Growth P X Z)

noncomputable def cycle (T : ℕ) : Frontier.Cycle Z X (Books G T) :=
  Frontier.Cycle.two (Frontier.growX G T) (Frontier.growZ G T)
    (Frontier.mask G.oldZ) (Frontier.mask G.oldX)

theorem cycle_eq (o : Expansion.Reports X Z T) : (cycle G T).finish o = read G o :=
  Frontier.Cycle.outputs _ _ _ _ _

theorem feedback (o : Expansion.Reports X Z T) :
    decode G (Frontier.growX G T).decoder (Frontier.growZ G T).decoder o =
      gauges G ((cycle G T).finish o) := by rw [cycle_eq, port]

end Register.Factory.Relay.Strip

end LatticeSurgery.Seam.Parallel

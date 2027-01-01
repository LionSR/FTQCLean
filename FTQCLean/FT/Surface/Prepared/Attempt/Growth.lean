/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Strip
import FTQCLean.FT.Surface.Prepared.Packet

/-!
# Chronological growth with two prepared terminals per stage

The comparison acts on arbitrary input vectors. The exponentiated
Pauli phase of a strip cannot affect the probability of any tape.
This permits the existing raw-fault witness to charge the leaf.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open SurfaceGrowth
open CodeGrowth
open Memory.Extraction (Round Ledger GrowthDraw rectRound)
open Expansion.Lines (addZeros addPluses)
open Relay.Ledger.Growth (First Second)
open Relay (Packet)

open Bell (Allowed EndDraw)
open Scanned (SameProcess)
variable {K : ℕ}

namespace Stage

variable {k : ℕ} {s : Stage k} {d : Relay.Stage k}

structure Compatible (s : Stage k) (d : Relay.Stage k) : Prop where
  scans : s.scans = d.scans
  left : s.left.Loaded (Relay.Strip.plus (rect (k + 2) (k + 1)))
    (Relay.Strip.zero (rect (k + 2) (k + 1))) d.left
  right : s.right.Loaded (Relay.Strip.plus (rect (k + 2) (k + 2)))
    (Relay.Strip.zero (rect (k + 2) (k + 2))) d.right

theorem same (h : s.Compatible d) : SameProcess s.process d.process := by
  refine ⟨.refl (Relay.Stage.Tape k), fun r => ⟨rfl, ?_⟩⟩
  change Scanned.Phase (s.op r) (d.op r)
  unfold op Relay.Stage.op first second Relay.Stage.first Relay.Stage.second
  rw [h.scans]
  exact ((Strip.compare (G₂ (Nat.le_succ (k + 1))) _ _ _ _ _ h.right r.2).mul
    (Scanned.Phase.refl _)).mul
      ((Strip.compare (G₁ (Nat.le_succ (k + 1))) _ _ _ _ _ h.left r.1).mul
        (Scanned.Phase.refl _))

end Stage

abbrev Stages (K : ℕ) := (i : Fin K) → Stage i.val

noncomputable def grow : (K : ℕ) → Stages K → Process (PatchWord 1) (PatchWord (K + 1)) Unit
  | 0, _ => Process.ret _ ()
  | k + 1, s => (grow k fun i => s i.castSucc).thenDo (s (Fin.last k)).process

theorem grow_same {s : Stages K} {d : Relay.Stages K} (ok : ∀ i, (s i).Compatible (d i)) :
    SameProcess (grow K s) (Relay.Stages.grow K d) := by
  induction K with
  | zero => rw [grow, Relay.Stages.grow]; exact SameProcess.refl _
  | succ k ih =>
    rw [grow, Relay.Stages.grow]
    exact (ih fun i => ok i.castSucc).seq (Stage.same (ok _))

structure Leaf (K : ℕ) where
  raw : Raw.Idle.Faults
  path : Stages K

namespace Leaf

open SurfaceDelivery

noncomputable def draw (s : Leaf K) : Draw (Packet (K + 1)) :=
  (grow K s.path).draw (Raw.Idle.run s.raw) (Raw.Idle.run_unit _)
    fun r => pack ((grow K s.path).run (Raw.Idle.run s.raw) r)

structure Compatible (s : Leaf K) (d : Relay.Leaf K) : Prop where
  raw : s.raw = d.raw
  path : ∀ i, (s.path i).Compatible (d.path i)

theorem good {s : Leaf K} {d : Relay.Leaf K} (h : s.Compatible d)
    {R : Type} {D : R → EndDraw (K + 1)} (ok : ¬ d.Bad)
    (ha : Allowed D (Relay.Stages.outputFrame d.path)) :
    s.draw.Ensures (Packet.Good D) := by
  refine Process.ensures_draw _ _ _ _ _ fun r live => ?_
  have x : Scanned.Phase (Raw.Idle.run s.raw) (Raw.Idle.run d.raw) := by
    rw [h.raw]
    exact Scanned.Phase.refl _
  obtain ⟨e, he⟩ := (grow_same h.path).records x
  have eq := (he r).2
  refine good_of_phase live eq ?_
  have pos : 0 < (d.draw).weight (e r) := by
    have heq := eq.weight
    change 0 < mass ((Relay.Stages.grow K d.path).run (Raw.Idle.run d.raw) (e r))
    rw [← heq]
    exact lt_of_le_of_ne (mass_nonneg _) fun z => live ((mass_eq_zero_iff _).mp z.symm)
  exact d.good ok ha (e r) pos

end Leaf

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

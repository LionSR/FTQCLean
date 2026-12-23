/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.DualFrame
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeFactory

/-!
# Physical factory wiring for the two-block leading rectangle

There are four separately clocked banks. The cut for a mark is
selected internally by its physical address. Only local Kraus devices
are supplied to the compiler. Every clean and single-mark support
claim is derived for all actual flag and workspace labels.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open PreparedFactory RecoveryFaultSets NativeSource

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

def start : Source I p := fresh () f.points f.inj f.nz (f.seeds b)

theorem started :
    ∀ a, ∃ t : ℂ, (rotate f.weights (f.start b)).ket a =
      t • syndromeTarget (f.targetCode b).toAddSubgroup :=
  f.source_clean b _ (fresh_ideal () f.points f.inj f.nz (f.seeds b) (f.sourceDegree_lt b))

variable (d : Parts I p)

def atPort : Port I p → Source I p
  | .inl l => rotate f.weights
    (birth () f.points f.inj f.nz (f.seeds b) (allocation (f.seeds b) l) (d.init l) (d.init_tp l))
  | .inr (.inl q) => rotate f.weights
    (NativeSource.swap () f.points f.inj f.nz (f.seeds b) q (d.atSwap q) (d.atSwap_tp q))
  | .inr (.inr (.inl q)) => rotate f.weights
    (NativeSource.last () f.points f.inj f.nz (f.seeds b) (terminalTick q)
      (d.detector q) (d.detector_tp q))
  | .inr (.inr (.inr i)) =>
    badRotation f.weights (f.start b) i (d.rotation i) (d.rotation_tp i)

theorem atPort_support (hp : 0 < f.degree) (u : Port I p) :
    ∀ a, SelectedSupport p (syndromeTarget (f.targetCode b).toAddSubgroup)
      ((f.atPort b d u).ket a) := by
  rcases u with l | (q | (q | i))
  · exact f.source_local b _ (birth_support () f.points f.inj f.nz (f.seeds b)
      (f.sourceDegree_pos hp b) (f.sourceDegree_lt b) (allocation (f.seeds b) l)
      (d.init l) (d.init_tp l))
  · exact f.source_local b _ (swap_support () f.points f.inj f.nz (f.seeds b)
      (f.sourceDegree_lt b) q (d.atSwap q) (d.atSwap_tp q) (d.select.supported q))
  · exact f.source_local b _ (last_support () f.points f.inj f.nz (f.seeds b)
      (f.sourceDegree_lt b) (terminalTick q) (d.detector q) (d.detector_tp q))
  · exact rotation_support f.weights (f.start b) i (d.rotation i) (d.rotation_tp i) (f.started b)

def factory (hp : 0 < f.degree) : SourceTable (f.targetCode b) (Port I p) where
  clean := rotate f.weights (f.start b)
  single := f.atPort b d
  multiple := d.damaged
  ideal := f.started b
  support := f.atPort_support b d hp

/-- Raw fault devices for one pair of physical leading corrections
and the following transversal SUM. -/
structure Apparatus (w : Waits I p) where
  parts : Bool → Bool → I → Parts I p
  reserves : Bool → Bool → Source I p
  rest : f.Devices w

def assemble (hp : 0 < f.degree) {w : Waits I p} (a : f.Apparatus w) :
    f.Workshop w (fun _ => Port I p) where
  sources j b i := f.factory b (a.parts j b i) hp
  reserves := a.reserves
  rest := a.rest

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

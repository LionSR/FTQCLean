/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Workshop
import FTQCLean.FT.AharonovBenOr.Gadget.Target.CommonIdle
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryActiveCoverage

/-!
# Every active cut and every live wait in each complementary factory

An active tick carries the local branch type of its own gate. A wait
carries one local dit matrix and must be disjoint from the active gate
on a wire still live at that tick. A single cut is interpreted before
the selected word is extracted. All flag and junk records are retained.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open PreparedFactory RecoveryFaultSets NativeSource FactoryInstrumentBoundary
open RecoveryComplementaryFactory (nativeSegments)
open RecoveryComplementaryActiveCoverage (Cut cut_at)
open FactoryWireClock (Occurrence IsWait)
open FactoryOutputRecovery (branchSlice)
open RecoveryComplementaryWaitCoverage (placement_at Placement)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

abbrev FactorySteps := (nativeSegments p f.points f.inj f.nz (f.seeds b)).steps p
abbrev Active := Occurrence p (f.FactorySteps b)
abbrev Idle := {u : f.Active b × FactoryWireClock.Wire p I // IsWait p u.1 u.2}

/-- Active operations and in-lifetime waits before target rotation. -/
abbrev Internal := f.Active b ⊕ f.Idle b

open scoped Classical in
noncomputable instance idleFinite : Fintype (f.Idle b) := inferInstance

def asCut (i : f.Active b) : Cut p f.points f.inj f.nz (f.seeds b) :=
  (cut_at p f.points f.inj f.nz (f.seeds b) i).choose

theorem asCut_at (i : f.Active b) : (f.asCut b i).occurrence p = i :=
  (cut_at p f.points f.inj f.nz (f.seeds b) i).choose_spec

def Payload : f.Internal b → Type
  | .inl i => (f.asCut b i).Replacement p
  | .inr _ => Matrix (ZMod p) (ZMod p) ℂ

variable [Nonempty I] (hp : 0 < f.degree)

local notation "W" => (I → ZMod p)
local notation "Lab" => TailOutput Unit I p
local notation "Branches" => W → Matrix Lab Unit ℂ

def idleRun (i : f.Idle b) : Matrix (ZMod p) (ZMod p) ℂ → Branches :=
  (placement_at (R := Unit) p f.points f.inj f.nz (f.seeds b)
    (f.sourceDegree_pos hp b) (f.sourceDegree_lt b) i.property).choose

theorem idleRun_placement (i : f.Idle b) :
    Placement p f.points f.inj f.nz (f.seeds b) i.val.1 i.val.2 (f.idleRun b hp i) :=
  (placement_at (R := Unit) p f.points f.inj f.nz (f.seeds b)
    (f.sourceDegree_pos hp b) (f.sourceDegree_lt b) i.property).choose_spec

theorem idleRun_resolves (i : f.Idle b) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    RecoveryComplementaryWaitCoverage.Resolves p f.points f.inj f.nz (f.seeds b) K
      i.val.1 i.val.2 (f.idleRun b hp i K) :=
  (f.idleRun_placement b hp i).resolves p f.points f.inj f.nz (f.seeds b) K

def markedRun : (i : f.Internal b) → f.Payload b i → Branches
  | .inl i, K => Cut.branch p f.points f.inj f.nz (f.seeds b) (f.sourceDegree_pos hp b)
    (f.asCut b i) K
  | .inr i, K => f.idleRun b hp i K

abbrev Records (I : Type) [Fintype I] (p : ℕ) [Fact p.Prime] :=
  (I → ZMod p) × Junk I p

def slice (i : f.Internal b) (K : f.Payload b i) (r : Records I p) : W → ℂ :=
  branchSlice p (f.markedRun b hp i K) (Pi.single () 1) (sliceRecord p r.1 () r.2)

theorem slice_support (i : f.Internal b) (K : f.Payload b i) (r : Records I p) :
    SelectedSupport p (f.precursor b) (f.slice b hp i K r) := by
  cases i with
  | inl i =>
    exact Cut.support p f.points f.inj f.nz (f.seeds b) (f.sourceDegree_pos hp b)
      (f.sourceDegree_lt b) (f.asCut b i) K (Pi.single () 1) (sliceRecord p r.1 () r.2)
  | inr i =>
    exact (f.idleRun_placement b hp i).support p f.points f.inj f.nz (f.seeds b)
      (f.sourceDegree_pos hp b) (f.sourceDegree_lt b) K (Pi.single () 1)
      (sliceRecord p r.1 () r.2)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.EarlyWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.AllocationWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.ProgramWaitMass
import FTQCLean.FT.AharonovBenOr.Gadget.Target.ActiveMass

/-!
# Every live delay is normalized from its own one-dit channel

The source program and all flag and work outcomes are now determined
by local payloads at the active gates and the in-lifetime waits.
There is no separate normalization certificate for the factory.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}
  {J : Type} [Fintype J]

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "DitOp" => Matrix D D ℂ
local notation "TRef" => TailReference Unit I p
local notation "In" => TailInput Unit I p
local notation "Work" => TailOutput Unit I p
local notation "Probe" => PairedReplacement.Probe I p
local notation "Held" => PairedReplacement.Spectator TRef I p
local notation "Bank" => PairedReplacement.Bank I p

local instance idleMassInst1 : Fintype TRef := inferInstance
local instance idleMassInst2 : Fintype In := inferInstance
local instance idleMassInst3 : Fintype Bank := inferInstance
local instance idleMassInst4 : Fintype Held := inferInstance
local instance idleMassInst5 : Fintype Work := inferInstance
local instance idleMassInst6 : DecidableEq TRef := inferInstance
local instance idleMassInst7 : DecidableEq In := inferInstance
local instance idleMassInst8 : DecidableEq Bank := inferInstance
local instance idleMassInst9 : DecidableEq Held := FinalFactoryFault.finalDecEqRest p
local instance idleMassInst10 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)


open FactoryWireClock (Occurrence Wire)
open RecoveryComplementaryFactory (nativeSegments)
open RecoveryComplementaryWaitCoverage (Placement)

theorem placement_normal {t : Occurrence p ((nativeSegments p α ha h₀ e).steps p)}
    {w : Wire p I} {A : DitOp → W → Matrix Work Unit ℂ}
    (z : Placement p α ha h₀ e t w A) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => A (M j)) := by
  cases z with
  | early q s hz => exact early_wait_normal p α ha h₀ e q s hz M h
  | allocation _ s _ => exact allocation_wait_normal p α ha h₀ e s M h
  | program _ s _ => exact program_wait_normal p α ha h₀ e s M h
  | selection s => exact selection_wait_normal p α ha h₀ e s M h
  | terminal s => exact terminal_wait_normal p α ha h₀ e s M h


end

end FTQCLean.AharonovBenOr.FactoryMass

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open FactoryMass

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

abbrev DelayDevice (p : ℕ) [Fact p.Prime] :=
  LocalProgram (Matrix (ZMod p) (ZMod p) ℂ) (fun {_} _ => MatrixTP)

/-- One hardware interface for every active or idle operation.
All input and output types are inferred from the physical address. -/
def LocalDevice : f.Internal b → Type 1
  | .inl i => f.ActiveDevice b i
  | .inr _ => DelayDevice p

open PreparedFactory FactoryInstrumentBoundary
local instance delayRecordPre : Fintype (PreBank I p) := inferInstance
local instance delayRecordProbe : Fintype (PairedReplacement.Probe I p) := inferInstance
local instance delayRecordBank : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance delayRecordJunk : Fintype (Junk I p) := inferInstance
local instance delayRecordFinite : Fintype (Records I p) := inferInstance

variable [Nonempty I] (hp : 0 < f.degree)

def idleChannel (i : f.Idle b) (d : DelayDevice p) : f.CutChannel b hp (.inr i) :=
  f.channelOfNormal b hp (.inr i) (J := d.Label) d.ops
    (placement_normal p f.points f.inj f.nz (f.seeds b) (f.idleRun_placement b hp i)
      d.ops d.complete)

def localChannel : (i : f.Internal b) → f.LocalDevice b i → f.CutChannel b hp i
  | .inl i, d => f.activeChannel b hp i d
  | .inr i, d => f.idleChannel b hp i d

abbrev Hardware := Components (f.LocalDevice b) I p

def hardwarePorts (d : f.Hardware b) : f.EveryPort b hp where
  cuts i := f.localChannel b hp i (d.cuts i)
  rotation := d.rotation
  complete := d.complete
  damaged := d.damaged

def hardwareTable (d : f.Hardware b) : SourceTable (f.targetCode b) (f.FullPort b) :=
  f.table b hp (f.hardwarePorts b hp d)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.EarlyGates
import FTQCLean.FT.AharonovBenOr.Gadget.Target.ProgramMass

/-!
# Every active cut of the physical factory preserves total mass

The admissibility condition at a gate is the Gram identity on its
own ports. At an initializer it is the one-dit preparation norm.
The true flag, retained work and local environment all contribute to
the normalization derived here.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory RecoveryFaultSets FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick gates)
open RecoveryComplementaryActiveCoverage (Cut)
open FactoryOutputRecovery (branchSlice)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "Work" => TailOutput Unit I p
local notation "TRef" => TailReference Unit I p
local notation "JunkI" => Junk I p
local notation "Branches" => W → Matrix Work Unit ℂ

local instance activeMassInst1 : Fintype TRef := inferInstance
local instance activeMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance activeMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance activeMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance activeMassInst5 : Fintype Work := inferInstance
local instance activeMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance activeMassInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open RecoveryComplementaryClock (earlyLabel corrected)
open RecoveryComplementaryEarly (Fault ofOriginal ofOriginal_recompile)
open FactoryWireClock (phase)
open FactoryInitializerInstrument (nativeBranch)

variable [Nonempty I] (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
  (e : Fin k ↪ I)

open FactoryNativeRecovery (ActiveLocation ActiveReplacement)
open RecoveryComplementaryClock (EarlyOccurrence originalSlice early_operation_label)

def ActiveTP (s : ActiveLocation p α ha h₀ e)
    (M : J → ActiveReplacement p s) : Prop :=
  match s, M with
  | .inl g, M => GateTP p α ha h₀ e g M
  | .inr (.inl _), M => KetTP p M
  | .inr (.inr _), M => MatrixTP M

theorem early_normal (hp : 1 ≤ k)
    (q : EarlyOccurrence p α ha h₀ e) (s : ActiveLocation p α ha h₀ e)
    (hs : s.occurrence p = (originalSlice p α ha h₀ e).at p q)
    (M : J → ActiveReplacement p s) (h : ActiveTP p α ha h₀ e s M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (FactoryNativeRecovery.Location.branch p hp (.inl s) (M j))) := by
  have hl := early_operation_label p α ha h₀ e q
  rw [← hs] at hl
  rcases s with g | init | t
  · rw [ActiveLocation.occurrence, g.operation_occurrence] at hl
    exact gate_normal p α ha h₀ e g hl M h
  · rw [ActiveLocation.occurrence, init.property] at hl
    exact early_birth p α ha h₀ e hp init.val.2 hl M h
  · rw [ActiveLocation.occurrence, FactoryWireCoverage.terminalOccurrence_operation] at hl
    cases t <;> simp [earlyLabel, FactoryTerminalClock.Tick.step, phase] at hl

def CutTP (c : Cut p α ha h₀ e) (M : J → c.Replacement p) : Prop :=
  match c, M with
  | .early s, M => ActiveTP p α ha h₀ e s.active M
  | .birth _, M => KetTP p M
  | .program t, M => ProgramTP p α h₀ t M
  | .selection _, M => MatrixTP (fun j => (M j).val)
  | .terminal _, M => MatrixTP M

theorem cut_normal (hp : 1 ≤ k) (c : Cut p α ha h₀ e) (M : J → c.Replacement p)
    (h : CutTP p α ha h₀ e c M) :
    Normal p (fun j => Cut.branch (R := Unit) p α ha h₀ e hp c (M j)) := by
  cases c with
  | early q => exact early_normal p α ha h₀ e hp q.tick q.active q.original M h
  | birth q => exact late_birth p α ha h₀ e q.location M h
  | program t => exact program_normal p α ha h₀ e t M h
  | selection t => exact swap_normal p α ha h₀ e t M h
  | terminal t => exact terminal_normal p α ha h₀ e t M h

end

end FTQCLean.AharonovBenOr.FactoryMass

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open FactoryMass

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

/-- A family whose only obligation is the completeness equation
at the marked local operation, before any work is discarded. -/
structure LocalProgram (L : Type) (condition : ∀ {J : Type} [Fintype J], (J → L) → Prop) where
  Label : Type
  [finite : Fintype Label]
  ops : Label → L
  complete : condition ops

attribute [instance] LocalProgram.finite

abbrev ActiveDevice (i : f.Active b) :=
  LocalProgram ((f.asCut b i).Replacement p)
    (fun {_} _ => CutTP p f.points f.inj f.nz (f.seeds b) (f.asCut b i))

open PreparedFactory FactoryInstrumentBoundary
local instance activeRecordPre : Fintype (PreBank I p) := inferInstance
local instance activeRecordProbe : Fintype (PairedReplacement.Probe I p) := inferInstance
local instance activeRecordBank : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance activeRecordJunk : Fintype (Junk I p) := inferInstance
local instance activeRecordFinite : Fintype (Records I p) := inferInstance

variable [Nonempty I] (hp : 0 < f.degree)

set_option maxHeartbeats 850000 in
-- The recorded work product is written in two equivalent dependent layouts.
def channelOfNormal (i : f.Internal b) {J : Type} [Fintype J] (M : J → f.Payload b i)
    (h : Normal p (fun j => f.markedRun b hp i (M j))) : f.CutChannel b hp i where
  Label := J
  ops := M
  mass := by
    dsimp only [slice]
    exact Normal.mass (J := J) (A := fun j => f.markedRun b hp i (M j)) p h

def activeChannel (i : f.Active b) (d : f.ActiveDevice b i) :
    f.CutChannel b hp (.inl i) :=
  f.channelOfNormal b hp (.inl i) (J := d.Label) d.ops
    (cut_normal p f.points f.inj f.nz (f.seeds b)
      (f.sourceDegree_pos hp b) (f.asCut b i) d.ops d.complete)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

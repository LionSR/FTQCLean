/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.TensorMass

/-!
# Unread flags and retained physical wires

An idle on a hidden output register is still a channel on the live
joint space. Reorder it across the projective report only when the
wire cannot be a measured flag. For an unread flag use the explicit
cut at its future physical read.
-/

open scoped Kronecker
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

local instance terminalWaitMassInst1 : Fintype TRef := inferInstance
local instance terminalWaitMassInst2 : Fintype In := inferInstance
local instance terminalWaitMassInst3 : Fintype Bank := inferInstance
local instance terminalWaitMassInst4 : Fintype (PairedReplacement.LaneSite I p) := inferInstance
local instance terminalWaitMassInst5 : Fintype {s : PairedReplacement.LaneSite I p //
    s ≠ PrivateRejectionFlags.flagSite p} := inferInstance
local instance terminalWaitMassInst6 : Fintype (PairedReplacement.SpareBank I p) := inferInstance
local instance terminalWaitMassInst7 : Fintype Held := inferInstance
local instance terminalWaitMassInst8 : Fintype Work := inferInstance
local instance terminalWaitMassInst9 : DecidableEq TRef := inferInstance
local instance terminalWaitMassInst10 : DecidableEq In := inferInstance
local instance terminalWaitMassInst11 : DecidableEq Bank := inferInstance
local instance terminalWaitMassInst12 : DecidableEq Held := FinalFactoryFault.finalDecEqRest p
local instance terminalWaitMassInst13 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open FactoryTerminalClock (portOp portFamily_isTP readPart_complete)
open RecoveryComplementaryFactory (cleanBeforeReadout terminalWaitBranch)
open FactoryClockedIdle (heldOutputOp)

theorem MatrixTP.untouchedLeft {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (S : Type) [Fintype S] [DecidableEq S] {M : J → Matrix Y X ℂ} (h : MatrixTP M) :
    MatrixTP (fun j => (1 : Matrix S S ℂ) ⊗ₖ M j) :=
  withLeftIdentity_isTP S (K := KrausFamily.mk J M) h

theorem MatrixTP.untouchedRight {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (S : Type) [Fintype S] [DecidableEq S] {M : J → Matrix Y X ℂ} (h : MatrixTP M) :
    MatrixTP (fun j => M j ⊗ₖ (1 : Matrix S S ℂ)) :=
  h.right (by rw [Matrix.conjTranspose_one, Matrix.one_mul])

theorem record_tp (s : FactoryInverseClock.RecordWire p I)
    (M : J → DitOp) (h : MatrixTP M) :
    MatrixTP (fun j => s.op (R := Unit) p (M j)) := by
  cases s with
  | fourth i => exact ((h.put i).untouchedLeft Unit).untouchedRight (PreBank I p)
  | preliminary i z =>
    exact ((h.put z).lane i (fun _ => 1) (fun _ => one_mem _)).untouchedLeft (Unit × W)

theorem held_tp (s : FactorySelectionLifetime.Wire p I)
    (M : J → DitOp) (h : MatrixTP M) :
    MatrixTP (fun j => s.op (R := Unit) p (M j)) := by
  cases s with
  | probe i =>
    exact ((h.put i).untouchedLeft TRef).untouchedRight (PairedReplacement.SpareBank I p)
  | workspace i z =>
    exact ((h.put z).lane i (fun _ => 1) (fun _ => one_mem _)).untouchedLeft (TRef × Probe)
  | earlyRecord z =>
    exact ((record_tp p z M h).untouchedRight Probe).untouchedRight
      (PairedReplacement.SpareBank I p)

theorem held_output_tp (M : J → Matrix Held Held ℂ) (h : MatrixTP M) :
    MatrixTP (fun j => heldOutputOp (R := Unit) p (M j)) :=
  h.lift ((FinalFactoryFault.registers p).trans (Equiv.prodComm _ _))
    ((FinalFactoryFault.registers p).trans (Equiv.prodComm _ _))

theorem terminal_port_tp (s : ElementarySwap.Site I) (M : J → DitOp) (h : MatrixTP M) :
    MatrixTP (fun j => portOp (R := Unit) p s (M j)) :=
  portFamily_isTP (R := Unit) p s (K := KrausFamily.mk J M) h

theorem wire_tp (s : FactoryTerminalClock.Wire p I)
    (M : J → DitOp) (h : MatrixTP M) :
    MatrixTP (fun j => s.op (R := Unit) p (M j)) := by
  cases s with
  | record z => exact held_output_tp p _ (held_tp p z M h)
  | selected i => exact terminal_port_tp p (i, some .data) M h
  | spare i => exact terminal_port_tp p (i, some .target) M h
  | scratch i => exact terminal_port_tp p (i, none) M h

theorem terminal_wait_normal (q : FactoryWireCoverage.TerminalWait p I)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => terminalWaitBranch (R := Unit) p α ha h₀ e q (M j)) := by
  have ha' := cleanBeforeReadout_isometry (R := Unit) p α ha h₀ e
  cases q with
  | spectator z =>
    refine ⟨_, (wire_tp p z.wire M h).start ha', ?_⟩
    intro j f
    have hc := z.wire.commutes_readPart (R := Unit) p (M j)
      (ElementaryReplacement.coordinates I) f
    rw [readPart_complete] at hc
    simp only [terminalWaitBranch, FactoryTerminalClock.Slot.columns_terminal,
      ← Matrix.mul_assoc, hc.eq]
  | unreadFlag z =>
    refine ⟨_, (terminal_port_tp p (z.site, some .reject) M h).start ha', ?_⟩
    intro j f
    simp only [terminalWaitBranch, FactoryTerminalClock.UnreadFlagSlot.columns_terminal,
      Matrix.mul_assoc]

end

end FTQCLean.AharonovBenOr.FactoryMass

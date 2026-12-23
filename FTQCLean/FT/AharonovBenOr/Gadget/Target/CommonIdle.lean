/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryWaitCoverage

/-!
# One physical placement for an entire idle channel

First select a schedule occurrence and a waiting wire. The placement
is fixed before choosing the local Kraus matrix. In particular a sum
over environments keeps one prefix and one suffix.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryWaitCoverage

open PreparedFactory FactoryProbes FactoryOutputRecovery
open FactoryWireClock
open RecoveryComplementaryFactory (nativeSegments terminalPrefix)
open RecoveryComplementaryClock (originalSlice recompiledSlice EarlyOccurrence)

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}
  {R : Type} [Fintype R] [DecidableEq R]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "Out" => TailOutput R I p

inductive Placement (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) :
    Occurrence p ((nativeSegments p α ha h₀ e).steps p) → Wire p I →
      (DitOp → W → Matrix Out R ℂ) → Prop
  | early (q : EarlyOccurrence p α ha h₀ e)
      (z : FactoryWireCoverage.NativeWait p α ha h₀ e)
      (hz : z.occurrence p = (originalSlice p α ha h₀ e).at p q) :
      Placement α ha h₀ e ((recompiledSlice p α ha h₀ e).at p q) (z.wire p)
        (fun K => RecoveryComplementaryClock.corrected (k := k) p α h₀ (z.branch p K))
  | allocation (t : FactoryTailChronology.AllocationTick p I)
      (q : RecoveryComplementaryHeldWait.Allocation I p) (hq : q.tick p = .inr t) :
      Placement α ha h₀ e (RecoveryComplementaryHeldWait.occurrence p α ha h₀ e t)
        (q.wire p) (RecoveryComplementaryHeldWait.factoryBranch p α ha h₀ e q)
  | program (t : RecoveryComplementaryProgramWait.ComplementaryTick p α h₀ k)
      (q : RecoveryComplementaryProgramWait.ProgramWait p
        (zeroLabelCode α h₀ k : Set W) (reedSolomon α (Fintype.card I - k) : Set W))
      (hq : (q.original p).tick p = .inr t) :
      Placement α ha h₀ e (RecoveryComplementaryProgramWait.occurrence p α ha h₀ e t)
        ((q.original p).wire p) (RecoveryComplementaryProgramWait.factoryBranch p α ha h₀ e q)
  | selection (q : RecoveryComplementarySelectionWait.Wait p) :
      Placement α ha h₀ e
        (RecoveryComplementarySelectionWait.occurrence p α ha h₀ e (q.tick p))
        (q.wire p) (RecoveryComplementarySelectionWait.branch p α ha h₀ e q)
  | terminal (q : FactoryWireCoverage.TerminalWait p I) :
      Placement α ha h₀ e ((terminalPrefix p α ha h₀ e).at p (q.tick p))
        (q.wire p) (RecoveryComplementaryFactory.terminalWaitBranch p α ha h₀ e q)

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
  (e : Fin k ↪ I) {t : Occurrence p ((nativeSegments p α ha h₀ e).steps p)}
  {w : Wire p I} {A : Matrix (ZMod p) (ZMod p) ℂ → (I → ZMod p) → Matrix (TailOutput R I p) R ℂ}

theorem Placement.resolves (hz : Placement p α ha h₀ e t w A) (K : DitOp) :
    Resolves p α ha h₀ e K t w (A K) := by
  cases hz with
  | early q s h => exact .early q s h
  | allocation q s h => exact .allocation q s h
  | program q s h => exact .program q s h
  | selection q => exact .selection q
  | terminal q => exact .terminal q

variable [Nonempty I] (hpos : 1 ≤ k) (hk : k < Fintype.card I)

include hpos hk in
theorem placement_at (hw : IsWait p t w) : ∃ B, Placement (R := R) p α ha h₀ e t w B := by
  obtain ⟨_, hz, _⟩ := complete (R := R) p α ha h₀ e hpos hk t w hw 1
  cases hz with
  | early q s h => exact ⟨_, .early q s h⟩
  | allocation q s h => exact ⟨_, .allocation q s h⟩
  | program q s h => exact ⟨_, .program q s h⟩
  | selection q => exact ⟨_, .selection q⟩
  | terminal q => exact ⟨_, .terminal q⟩

include hpos hk in
theorem Placement.support (hz : Placement p α ha h₀ e t w A) (K : DitOp)
    (ψ : R → ℂ) (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (A K) ψ b) := by
  cases hz with
  | early q s h =>
    exact RecoveryComplementaryClock.wait_witness_support p α ha h₀ e hpos hk q s h K ψ b
  | allocation q s h =>
    exact RecoveryComplementaryHeldWait.allocation_support p α ha h₀ e hk s K ψ b
  | program q s h => exact RecoveryComplementaryProgramWait.support p α ha h₀ e hk s K ψ b
  | selection q => exact RecoveryComplementarySelectionWait.support p α ha h₀ e hk q K ψ b
  | terminal q =>
    cases q with
    | spectator s =>
      exact RecoveryComplementaryFactory.retained_wait_support p α ha h₀ e hk s K ψ b
    | unreadFlag s =>
      exact RecoveryComplementaryFactory.unreadFlag_wait_support p α ha h₀ e hk s K ψ b

end FTQCLean.AharonovBenOr.RecoveryComplementaryWaitCoverage

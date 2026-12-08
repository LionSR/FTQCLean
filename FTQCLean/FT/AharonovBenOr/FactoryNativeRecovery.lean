/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryGateIndex
import FTQCLean.FT.AharonovBenOr.FactoryOutputRecovery

/-!
# Logical zero for one fault at any native quantum location

The source index includes the active native operations and all the
disjoint in-lifetime waits. Each payload replaces exactly one operation
at its original occurrence. The ideal polynomial correction and label
decoder act on unnormalized branches with all reports and records live.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryNativeRecovery

open PreparedFactory
open PreparedFactory.Schedule (Step nativeSchedule)
open FactoryWireClock
open FactoryWireCoverage (NativeWait)
open FactoryGateIndex (GateReplacement)
open FactoryOutputRecovery (branchSlice decodedSlice)
open ElementaryReplacement (coordinates)
open FactoryInitialization (Initializer blockResource)
open FactoryTerminalClock (readPart portOp beforeReadout)
open FinalFactoryFault (projectReport)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

/-- An initializer keeps its original position and the matching
allocation label of the initialized wire. -/
abbrev InitializerOccurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :=
  {q : Occurrence p (nativeSchedule p α ha h₀ e) × Initializer p e //
    operation p q.1 = q.2.step p}

/-- Each active operation keeps the original list position. Resource
and private-bank births use the existing physical initializer index. -/
abbrev ActiveLocation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :=
  FactoryGateIndex.Tick p α ha h₀ e ⊕ InitializerOccurrence p α ha h₀ e ⊕
    FactoryTerminalClock.Tick I

/-- A wait keeps its own wire even when it normalizes to the same
replacement gate as another wait. -/
abbrev Location (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) := ActiveLocation p α ha h₀ e ⊕ NativeWait p α ha h₀ e

variable {α : I → ZMod p} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0} {d : ℕ} {e : Fin d ↪ I}

noncomputable def ActiveLocation.occurrence : ActiveLocation p α ha h₀ e →
    Occurrence p (nativeSchedule p α ha h₀ e)
  | .inl t => t.occurrence p
  | .inr (.inl s) => s.val.1
  | .inr (.inr t) => FactoryWireCoverage.terminalOccurrence p α ha h₀ e t

noncomputable def Location.occurrence (l : Location p α ha h₀ e) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  l.elim (ActiveLocation.occurrence p) (NativeWait.occurrence p)

private theorem resource_initializer_at (b : FactoryResourceCoverage.BlockTick)
    (j : Fin (coordinates I).length) :
    ∃ s : Initializer p e,
      operation p (FactoryResourceCoverage.occurrence p α ha h₀ e b (.allocate j)) = s.step p := by
  classical
  let i := (coordinates I)[j.val]
  let k := (coordinates (Fin 5))[b.val]
  have h := FactoryResourceCoverage.allocation_operation p α ha h₀ e b j
  change operation p (FactoryResourceCoverage.occurrence p α ha h₀ e b (.allocate j)) =
    (if i ∈ Set.range e then .initializeSeed k i else .initializeResource k i) at h
  by_cases he : i ∈ Set.range e
  · obtain ⟨j, hj⟩ := he
    refine ⟨.seed (blockResource k) j, ?_⟩
    rw [h, ite_eq_left ⟨j, hj⟩, Initializer.step,
      FactoryInitialization.resourceBlock_blockResource, hj]
  · exact ⟨.nonseed (blockResource k) i he, by
      rw [h, ite_eq_right he, Initializer.step, FactoryInitialization.resourceBlock_blockResource]⟩

/-- Every original active occurrence is accounted for, independently
of the choice of fault matrix or the outcome of recovery. -/
theorem active_at (t : Occurrence p (nativeSchedule p α ha h₀ e)) :
    ∃ l : ActiveLocation p α ha h₀ e, l.occurrence p = t := by
  rcases FactoryWireCoverage.occurrence_partition p α ha h₀ e t with
    hr | hf | hb | hp | hc | hi | hs | hx | ht
  · obtain ⟨b, j, rfl⟩ := FactoryResourceCoverage.occurrence_exists p α ha h₀ e t hr
    cases j with
    | allocate j =>
      obtain ⟨s, h⟩ := resource_initializer_at p (α := α) (ha := ha) (h₀ := h₀) (e := e) b j
      exact ⟨.inr (.inl ⟨(_, s), h⟩), rfl⟩
    | seed j => exact ⟨.inl (.seed b j), rfl⟩
    | fill j => exact ⟨.inl (.fill b j), rfl⟩
  · obtain ⟨j, rfl⟩ := FactoryHeadCouplingCoverage.forward_occurrence_exists p α ha h₀ e t hf
    exact ⟨.inl (.forward j), rfl⟩
  · obtain ⟨j, rfl⟩ := FactoryPrivateWireCoverage.occurrence_exists p α ha h₀ e t hb
    exact ⟨.inr (.inl ⟨(_, FactoryPrivateBankClock.initializer p j),
      FactoryPrivateWireCoverage.operation_occurrence p α ha h₀ e j⟩), rfl⟩
  · obtain ⟨j, rfl⟩ := FactoryPrivateGateCoverage.occurrence_exists p α ha h₀ e t hp
    exact ⟨.inl (.privateProgram j), rfl⟩
  · obtain ⟨j, rfl⟩ := FactoryHeadCouplingCoverage.coupling_occurrence_exists p α ha h₀ e t hc
    exact ⟨.inl (.coupling j), rfl⟩
  · obtain ⟨j, rfl⟩ := FactoryWireCoverage.inverseOccurrence_exists p α ha h₀ e t hi
    exact ⟨.inl (.inverse j), rfl⟩
  · obtain ⟨j, rfl⟩ := FactorySelectionCoverage.scratchOccurrence_exists p α ha h₀ e t hs
    exact ⟨.inr (.inl ⟨(_, .scratch (coordinates I)[j.val]),
      FactorySelectionCoverage.scratch_operation p α ha h₀ e j⟩), rfl⟩
  · obtain ⟨j, rfl⟩ := FactorySelectionCoverage.selectionOccurrence_exists p α ha h₀ e t hx
    exact ⟨.inl (.selection j), rfl⟩
  · obtain ⟨j, rfl⟩ := FactoryWireCoverage.terminalOccurrence_exists p α ha h₀ e t ht
    exact ⟨.inr (.inr j), rfl⟩

/-- Lift a genuine in-lifetime quantum wait with both its position
and its original wire preserved. -/
theorem wait_at (t : Occurrence p (nativeSchedule p α ha h₀ e)) (w : Wire p I)
    (hw : IsWait p t w) : ∃ s : NativeWait p α ha h₀ e,
      (Location.occurrence p (.inr s)) = t ∧ s.wire p = w :=
  FactoryWireCoverage.partition_wait p α ha h₀ e t w ((classify_wait_iff p t w).mpr hw)

/-- Every affected active port has its original local matrix payload.
Fresh allocation has a local ket for each fixed environment output. -/
noncomputable def ActiveReplacement : ActiveLocation p α ha h₀ e → Type
  | .inl t => GateReplacement p t
  | .inr (.inl _) => ZMod p → ℂ
  | .inr (.inr _) => DitOp

noncomputable def Replacement : Location p α ha h₀ e → Type
  | .inl l => ActiveReplacement p l
  | .inr _ => DitOp

variable {R : Type} [Fintype R] [DecidableEq R]

local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output TRef I p) := inferInstance
local instance : DecidableEq Work := inferInstance

/-- The active terminal fault in chronological order. At a flag read
the replacement is immediately before that flag's projector, with
earlier and later projections held fixed at the observed report. -/
noncomputable def terminalColumns (t : FactoryTerminalClock.Tick I) (K : DitOp)
    (f : W) : Matrix Work Work ℂ :=
  let is := coordinates I
  match t with
  | .selectedIdle j =>
    readPart p is f * portOp p (is[j.val], some .data) K
  | .flagReadout j =>
    let i := is[j.val]
    readPart p (is.drop (j.val + 1)) f *
      (readPart p [i] f * portOp p (i, some .reject) K) * readPart p (is.take j.val) f

private theorem readout_columns (j : Fin (coordinates I).length) (K : DitOp) (f : W) :
    terminalColumns (R := R) p (.flagReadout j) K f =
      projectReport p f * portOp p ((coordinates I)[j.val], some .reject) K := by
  let is := coordinates I
  let i := is[j.val]
  let pre := is.take j.val
  let post := is.drop (j.val + 1)
  have hsplit : (pre ++ [i]) ++ post = is := by
    rw [show pre ++ [i] = is.take (j.val + 1) from
      (List.take_succ_eq_append_getElem j.isLt).symm, List.take_append_drop]
  have hnot : i ∉ pre := by
    intro h
    have hnd := (Finset.nodup_toList (Finset.univ : Finset I)).sublist
      (is.take_sublist (j.val + 1))
    rw [List.take_succ_eq_append_getElem j.isLt] at hnd
    exact (List.nodup_append.mp hnd).2.2 i h i (List.mem_singleton.mpr rfl) rfl
  have hc := FactoryTerminalClock.flag_commutes_readPart (R := R) p i K pre f hnot
  change readPart p post f * (readPart p [i] f * portOp p (i, some .reject) K) *
    readPart p pre f = _
  rw [Matrix.mul_assoc (readPart p post f), Matrix.mul_assoc (readPart p [i] f), ← hc.eq,
    ← Matrix.mul_assoc (readPart p [i] f), FactoryTerminalClock.readPart_append,
    ← Matrix.mul_assoc (readPart p post f), FactoryTerminalClock.readPart_append, hsplit,
    FactoryTerminalClock.readPart_complete]

private theorem selected_columns (j : Fin (coordinates I).length) (K : DitOp) (f : W) :
    terminalColumns (R := R) p (.selectedIdle j) K f =
      portOp p ((coordinates I)[j.val], some .data) K * projectReport p f := by
  have h := FactoryTerminalClock.Wire.commutes_readPart (R := R) p
    (.selected (coordinates I)[j.val]) K (coordinates I) f
  change Commute (readPart p (coordinates I) f)
    (portOp p ((coordinates I)[j.val], some .data) K) at h
  rw [terminalColumns, h.eq, FactoryTerminalClock.readPart_complete]

private theorem ideal_branch (f : W) :
    nativeFactoryBranch p R α ha h₀ e 0 f =
      projectReport p f * beforeReadout p α ha h₀ e := by
  simp only [nativeFactoryBranch, afterTail, ElementaryReplacement.publishedBranch,
    ElementaryReplacement.replacementBranch, projectReport, beforeReadout, Matrix.mul_assoc]

/-- Evaluate an original single quantum fault, using the exact native
active cut or the clocked wait at the original occurrence and wire. -/
noncomputable def Location.branch [Nonempty I] (hd : 1 ≤ d) :
    (s : Location p α ha h₀ e) → Replacement p s → W → Matrix Work R ℂ
  | .inl (.inl s), K, f => (s.fault p K).branch p f
  | .inl (.inr (.inl init)), a, f => (init.val.2.location p α ha h₀ e hd a).branch p f
  | .inl (.inr (.inr t)), K, f => terminalColumns p t K f * beforeReadout p α ha h₀ e
  | .inr s, K, f => s.branch p K f

theorem Location.support [Nonempty I] (hd : 1 ≤ d) (hm : Fintype.card I = 3 * d + 1)
    (s : Location p α ha h₀ e) (K : Replacement p s) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (branchSlice p (s.branch p hd K) ψ t) := by
  rcases s with (_ | _ | s) | _
  · exact locatedFault_selectedSupport p α ha h₀ e hm _ ψ t.report
      t.reference t.other t.probes t.bank t.scratch
  · exact locatedFault_selectedSupport p α ha h₀ e hm _ ψ t.report
      t.reference t.other t.probes t.bank t.scratch
  · cases s with
    | selectedIdle j =>
      change DitOp at K
      change SelectedSupport p _ (branchSlice p (fun f =>
        terminalColumns p (.selectedIdle j) K f * beforeReadout p α ha h₀ e) ψ t)
      have he (f : W) : terminalColumns (R := R) p (.selectedIdle j) K f *
          beforeReadout p α ha h₀ e =
          portOp p ((coordinates I)[j.val], some .data) K *
          nativeFactoryBranch p R α ha h₀ e 0 f := by
        rw [selected_columns (R := R) p j K f, Matrix.mul_assoc, ← ideal_branch]
      simp only [he, portOp]
      exact FactoryOutputRecovery.gridOutput_support p α ha h₀ e hm
        ((coordinates I)[j.val], some .data) K ψ t
    | flagReadout j =>
      change DitOp at K
      change SelectedSupport p _ (branchSlice p (fun f =>
        terminalColumns p (.flagReadout j) K f * beforeReadout p α ha h₀ e) ψ t)
      simp only [readout_columns (R := R) p j K, Matrix.mul_assoc, portOp]
      exact FactoryOutputRecovery.readout_support p α ha h₀ e hm
        (coordinates I)[j.val] K ψ t
  · exact FactoryOutputRecovery.nativeWait_support p α ha h₀ e hd hm _ K ψ t

/-- Every original single quantum location in the declared serial clock
decodes to logical zero. The selected error span has radius one, with
`m = 3*d+1` and `d ≥ 2`. The recovery and code-space label adjoint are
ideal. The identity is on fixed unnormalized amplitudes and includes
accepting reports, fallback reports, and zero-weight branches. -/
theorem decoded_logicalZero [Nonempty I] (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (s : Location p α ha h₀ e) (K : Replacement p s) (ψ : R → ℂ) :
    ∃ junk : FactoryOutputRecord R I p → W × W → ℂ, ∀ t z y,
      decodedSlice p α ha h₀ d (branchSlice p (s.branch p (by omega) K) ψ t) z y =
        fun a => if a = 0 then junk t (z, y) else 0 := by
  apply FactoryOutputRecovery.decoded_records p α ha h₀ hm hd
  exact fun t => s.support p (by omega) hm K ψ t

end FTQCLean.AharonovBenOr.FactoryNativeRecovery

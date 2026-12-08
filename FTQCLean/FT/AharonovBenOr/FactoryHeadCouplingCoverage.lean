/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryPrivateGateCoverage

/-!
# Forward head and weighted coupling on the native wire clock
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryHeadCouplingCoverage

open PreparedFactory
open PreparedFactory.Schedule (HeadGate Step NativeSegments nativeSegments nativeSchedule)
open FactoryWireClock
open FactoryPrivateWireCoverage (ProgramStage)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
abbrev ForwardTick (I : Type) [Fintype I] := Fin (FactoryForwardClock.schedule I).length
abbrev CouplingTick := FactoryFrontierClock.CouplingTick (I := I) p

def forwardSlice (s : NativeSegments p I) : Slice p (s.steps p) s.forward :=
  ⟨s.resources,
    s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++ s.preArithmetic ++ s.coupling ++
      s.inverse ++ s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++
      s.scratch ++ s.swap ++ s.delay ++ s.read, by simp [NativeSegments.steps, List.append_assoc]⟩

def couplingSlice (s : NativeSegments p I) : Slice p (s.steps p) s.coupling :=
  ⟨(ProgramStage.prePredicate.slice p s).prior ++ s.preArithmetic,
    s.inverse ++ s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++
      s.scratch ++ s.swap ++ s.delay ++ s.read,
    by simp [ProgramStage.slice, NativeSegments.steps, List.append_assoc]⟩

private theorem forward_labels (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (nativeSegments p α ha h₀ e).forward =
      (FactoryForwardClock.schedule I).map (fun x => Step.head (p := p) x.2 x.1) :=
  (FactoryForwardClock.schedule_labels (I := I) p).symm

private theorem coupling_labels (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (nativeSegments p α ha h₀ e).coupling =
      (AddressedLaneClock.schedule (I := I) (ElementaryCoupling.cellSteps p)).map
        (fun x => Step.coupling x.1 x.2) :=
  (FactoryFrontierClock.coupling_schedule_labels p).symm

noncomputable def forwardOccurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : ForwardTick I) : Occurrence p (nativeSchedule p α ha h₀ e) :=
  (forwardSlice p _).at p ⟨t.val, by simpa only [forward_labels p α ha h₀ e, List.length_map]
    using t.isLt⟩

noncomputable def couplingOccurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : CouplingTick (I := I) p) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  (couplingSlice p _).at p ⟨t.position _, by
    rw [coupling_labels p α ha h₀ e, List.length_map]
    exact t.position_lt _⟩

theorem forward_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : ForwardTick I) :
    let q := (FactoryForwardClock.schedule I)[t.val]
    operation p (forwardOccurrence p α ha h₀ e t) = .head q.2 q.1 := by
  dsimp only
  unfold nativeSchedule
  rw [forwardOccurrence, Slice.operation_at]
  unfold operation
  rw [List.getElem_of_eq (forward_labels p α ha h₀ e), List.getElem_map]

theorem coupling_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : CouplingTick (I := I) p) :
    operation p (couplingOccurrence p α ha h₀ e t) =
      .coupling (t.activeLane _) (t.activeGate _) := by
  unfold nativeSchedule
  rw [couplingOccurrence, Slice.operation_at]
  unfold operation
  rw [List.getElem_of_eq (coupling_labels p α ha h₀ e), List.getElem_map]
  exact congrArg (fun x => Step.coupling x.1 x.2) (t.getElem_position _)

def IsForward (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  (forwardSlice p (nativeSegments p α ha h₀ e)).Contains p t

def IsCoupling (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  (couplingSlice p (nativeSegments p α ha h₀ e)).Contains p t

private theorem forward_occurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Occurrence p (nativeSchedule p α ha h₀ e)) (ht : IsForward p α ha h₀ e t) :
    ∃ j, forwardOccurrence p α ha h₀ e j = t := by
  obtain ⟨j, rfl⟩ := Slice.at_exists p _ t ht
  refine ⟨⟨j.val, ?_⟩, rfl⟩
  have hj := j.isLt
  simpa only [forward_labels p α ha h₀ e, List.length_map] using hj

private theorem coupling_occurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Occurrence p (nativeSchedule p α ha h₀ e)) (ht : IsCoupling p α ha h₀ e t) :
    ∃ j, couplingOccurrence p α ha h₀ e j = t := by
  obtain ⟨j, rfl⟩ := Slice.at_exists p _ t ht
  have hn : j.val < (AddressedLaneClock.schedule (I := I)
      (ElementaryCoupling.cellSteps p)).length := by
    simpa only [coupling_labels p α ha h₀ e, List.length_map] using j.isLt
  obtain ⟨k, hk⟩ := AddressedLaneClock.exists_tick_at _ ⟨j.val, hn⟩
  exact ⟨k, congrArg ((couplingSlice p _).at p) (Fin.ext hk)⟩

private theorem forward_live_prefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p (s.resources ++ s.forward.take n) ↔ ∃ b i, w = Wire.word b i := by
  let s := nativeSegments p α ha h₀ e
  have hm (g : Step I p) (hg : g ∈ s.forward) : ∃ k i, g = Step.head k i := by
    rw [forward_labels p α ha h₀ e] at hg
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨q.2, q.1, rfl⟩
  change w ∈ live p (s.resources ++ s.forward.take n) ↔ _
  rw [live_append_quiet p _ _ _ (fun g hg => by obtain ⟨_, _, rfl⟩ := hm g hg; rfl)
    (fun g hg => by obtain ⟨_, _, rfl⟩ := hm g hg; rfl)]
  exact FactoryPrivateWireCoverage.resources_live_iff p α ha h₀ e w

private theorem coupling_live_prefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p ((couplingSlice p s).prior ++ s.coupling.take n) ↔
      ProgramStage.prePredicate.Ready p w := by
  let s := nativeSegments p α ha h₀ e
  have hm (g : Step I p) (hg : g ∈ s.coupling) : ∃ j k, g = Step.coupling j k := by
    rw [coupling_labels p α ha h₀ e] at hg
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨q.1, q.2, rfl⟩
  change w ∈ live p ((couplingSlice p s).prior ++ s.coupling.take n) ↔ _
  rw [live_append_quiet p _ _ _ (fun g hg => by obtain ⟨_, _, rfl⟩ := hm g hg; rfl)
    (fun g hg => by obtain ⟨_, _, rfl⟩ := hm g hg; rfl)]
  simpa only [s, couplingSlice, ProgramStage.body, List.take_length] using
    ProgramStage.prePredicate.live_prefix_iff p α ha h₀ e
      (nativeSegments p α ha h₀ e).preArithmetic.length w

def forwardWire : FactoryForwardClock.Wire → I → Wire p I
  | .first => .word 0
  | .second => .word 1
  | .third => .word 2
  | .fourth => .word 3

private theorem forward_port_iff (s : FactoryForwardClock.Wire) (i j : I) (g : HeadGate) :
    forwardWire p s i ∈ ports p (Step.head g j) ↔ i = j ∧ s.touches g := by
  cases s <;> cases g <;>
    simp [forwardWire, ports, FactoryForwardClock.Wire.touches]

/-- Forward word waits are on one of four active or held data words,
or on the independent spare. -/
inductive ForwardWait (I : Type) [Fintype I] where
  | addressed (z : FactoryForwardClock.Slot I)
  | spare (t : ForwardTick I) (i : I)

def ForwardWait.tick : ForwardWait I → ForwardTick I
  | .addressed z => z.tick
  | .spare t _ => t

def ForwardWait.wire : ForwardWait I → Wire p I
  | .addressed z => forwardWire p z.wire z.lane
  | .spare _ i => .word 4 i

private theorem forward_addressed (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : ForwardTick I) (s : FactoryForwardClock.Wire) (i : I)
    (h : forwardWire p s i ∉ ports p (operation p (forwardOccurrence p α ha h₀ e t))) :
    ∃ z : ForwardWait I, z.tick = t ∧ z.wire p = forwardWire p s i := by
  rw [forward_operation, forward_port_iff, not_and_or] at h
  exact ⟨.addressed ⟨t, i, s, h⟩, rfl, rfl⟩

theorem forward_wait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (ht : IsForward p α ha h₀ e t) (hw : IsWait p t w) :
    ∃ z : ForwardWait I, forwardOccurrence p α ha h₀ e z.tick = t ∧ z.wire p = w := by
  obtain ⟨j, rfl⟩ := forward_occurrence_exists p α ha h₀ e t ht
  obtain ⟨hl, hd⟩ := hw
  unfold nativeSchedule at hl
  rw [forwardOccurrence, Slice.through_at, through] at hl
  obtain ⟨b, i, rfl⟩ := (forward_live_prefix p α ha h₀ e (j.val + 1) w).mp hl
  have hs : ∃ z : ForwardWait I, z.tick = j ∧ z.wire p = .word b i := by
    fin_cases b
    · exact forward_addressed p α ha h₀ e j .first i hd
    · exact forward_addressed p α ha h₀ e j .second i hd
    · exact forward_addressed p α ha h₀ e j .third i hd
    · exact forward_addressed p α ha h₀ e j .fourth i hd
    · exact ⟨.spare j i, rfl, rfl⟩
  obtain ⟨z, hz, he⟩ := hs
  exact ⟨z, by rw [hz], he⟩

/-- Both ports of a forward SUM, and the port of a Fourier gate, are
present before the operation. -/
theorem forward_ports_live (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : IsForward p α ha h₀ e t) : ports p (operation p t) ⊆ live p (before p t) := by
  obtain ⟨j, rfl⟩ := forward_occurrence_exists p α ha h₀ e t ht
  intro w hw
  rw [forward_operation] at hw
  unfold nativeSchedule
  rw [forwardOccurrence, Slice.before_at, before]
  apply (forward_live_prefix p α ha h₀ e j.val w).mpr
  generalize (FactoryForwardClock.schedule I)[j.val] = q at hw
  rcases q with ⟨i, k⟩
  cases k <;> simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hw
  all_goals first | exact ⟨_, i, hw⟩ | rcases hw with h | h <;> exact ⟨_, i, h⟩

/-- The weighted coupling grid acts on the first and third data words
and on the preliminary flags. Remaining live sites keep their own
word or record addresses. -/
inductive CouplingWait (I : Type) [Fintype I] [DecidableEq I] where
  | addressed (z : FactoryFrontierClock.CouplingSlot (I := I) p)
  | held (t : CouplingTick (I := I) p) (w : FactoryEarlyLifetimes.Word) (i : I)
  | record (t : CouplingTick (I := I) p) (w : FactoryCouplingRecordClock.Wire p I)

def CouplingWait.tick : CouplingWait p I → CouplingTick (I := I) p
  | .addressed z => z.tick
  | .held t .. | .record t _ => t

def CouplingWait.wire : CouplingWait p I → Wire p I
  | .addressed z => couplingPort p z.lane z.wire
  | .held _ .second i => .word 1 i
  | .held _ .spare i => .word 4 i
  | .record _ (.fourth i) => .word 3 i
  | .record _ (.nonflag j s) => .preliminary j s.val

private theorem coupling_addressed (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : CouplingTick (I := I) p) (i : I) (s : FlaggedCoupling.Port)
    (h : couplingPort p i s ∉ ports p (operation p (couplingOccurrence p α ha h₀ e t))) :
    ∃ z : CouplingWait p I, z.tick p = t ∧ z.wire p = couplingPort p i s := by
  rw [coupling_operation] at h
  have hd : i ≠ t.activeLane _ ∨ s ∉ ((t.activeGate _).addressed p).ports := by
    by_cases he : i = t.activeLane _
    · exact Or.inr fun hs => h (Finset.mem_image.mpr ⟨s, hs, by rw [he]⟩)
    · exact Or.inl he
  exact ⟨.addressed ⟨t, i, s, hd⟩, rfl, rfl⟩

theorem coupling_wait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (ht : IsCoupling p α ha h₀ e t) (hw : IsWait p t w) :
    ∃ z : CouplingWait p I, couplingOccurrence p α ha h₀ e (z.tick p) = t ∧ z.wire p = w := by
  obtain ⟨j, rfl⟩ := coupling_occurrence_exists p α ha h₀ e t ht
  obtain ⟨hl, hd⟩ := hw
  unfold nativeSchedule at hl
  rw [couplingOccurrence, Slice.through_at, through] at hl
  have hready := (coupling_live_prefix p α ha h₀ e (j.position _ + 1) w).mp hl
  have hs : ∃ z : CouplingWait p I, z.tick p = j ∧ z.wire p = w := by
    cases w with
    | word b i =>
      fin_cases b
      · exact coupling_addressed p α ha h₀ e j i .data hd
      · exact ⟨.held j .second i, rfl, rfl⟩
      · exact coupling_addressed p α ha h₀ e j i .target hd
      · exact ⟨.record j (.fourth i), rfl, rfl⟩
      · exact ⟨.held j .spare i, rfl, rfl⟩
    | preliminary i s =>
      by_cases hf : s = PrivateRejectionFlags.flagSite p
      · subst s
        exact coupling_addressed p α ha h₀ e j i .reject hd
      · exact ⟨.record j (.nonflag i ⟨s, hf⟩), rfl, rfl⟩
    | paired _ _ => simp [ProgramStage.Ready] at hready
    | scratch _ => exact hready.elim
  obtain ⟨z, hz, he⟩ := hs
  exact ⟨z, by rw [hz], he⟩

theorem coupling_ports_live (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : IsCoupling p α ha h₀ e t) : ports p (operation p t) ⊆ live p (before p t) := by
  obtain ⟨j, rfl⟩ := coupling_occurrence_exists p α ha h₀ e t ht
  intro w hw
  rw [coupling_operation] at hw
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
  unfold nativeSchedule
  rw [couplingOccurrence, Slice.before_at, before]
  apply (coupling_live_prefix p α ha h₀ e (j.position _) _).mpr
  cases a <;> simp [couplingPort, ProgramStage.Ready]

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The physical forward wait, with all later operations and the
complete unnormalized report. -/
noncomputable def ForwardWait.branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : ForwardWait I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .addressed s => s.branch p α ha h₀ e K f
  | .spare j i => (FactoryEarlyLifetimes.Slot.headSpare j).branch p α ha h₀ e i K f

theorem ForwardWait.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : ForwardWait I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = r.branch p f := by
  cases z with
  | addressed s =>
    obtain ⟨g, hg⟩ := s.resolve (R := R) p α ha h₀ e K
    exact ⟨.initialGate s.lane g, hg⟩
  | spare j i =>
    exact (FactoryEarlyLifetimes.Slot.headSpare j).resolve (R := R) p α ha h₀ e i K

/-- Execute the original coupling clock with only the named site's
identity replaced. -/
noncomputable def CouplingWait.branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : CouplingWait p I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .addressed s => (FactoryFrontierClock.CouplingCut.idle s).branch p α ha h₀ e K f
  | .held t s i => (FactoryEarlyLifetimes.Slot.coupling t s).branch p α ha h₀ e i K f
  | .record t s => FactoryCouplingRecordClock.branch p α ha h₀ e t s K f

theorem CouplingWait.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : CouplingWait p I) (K : DitOp) :
    ∃ r : FactoryPrivateBankClock.Witness p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = r.branch p K f := by
  cases z with
  | addressed s =>
    obtain ⟨r, hr⟩ := (FactoryFrontierClock.CouplingCut.idle s).resolve_branch
      (R := R) p α ha h₀ e K
    exact ⟨.gate r, hr⟩
  | held t s i =>
    obtain ⟨r, hr⟩ := (FactoryEarlyLifetimes.Slot.coupling t s).resolve (R := R) p α ha h₀ e i K
    exact ⟨.gate r, hr⟩
  | record t s =>
    exact ⟨.earlyRecord (s.record p), FactoryCouplingRecordClock.branch_terminal p α ha h₀ e t s K⟩

end FTQCLean.AharonovBenOr.FactoryHeadCouplingCoverage

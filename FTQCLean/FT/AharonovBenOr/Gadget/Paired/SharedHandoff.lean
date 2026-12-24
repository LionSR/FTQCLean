/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.Handoff

/-!
# Consecutive gates with a shared recovery

The order in the noise strength of the paired recovery pipeline, and two SUM gates that share one
recovery.
-/

/-!
## Fault order of the native paired recovery pipeline

A microscopic occurrence is owned once. Its addressed ports may hit both
data blocks, but all their coordinates lie in a single column. Bounding
the union on one physical clock avoids summing separate worst-case budgets
for the two recoveries and the transversal gate.
-/

section

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

namespace RecoveryFaultSets.RecoveryMasks

variable {I L : Type} [DecidableEq I]

theorem beforePhaseTail_ofOccurrences (foot : L → RecoveryMasks I) (f : Finset L) :
    (ofOccurrences foot f).beforePhaseTail = f.biUnion fun l => (foot l).beforePhaseTail := by
  ext i
  simp only [beforePhaseTail, ofOccurrences, mem_union, mem_biUnion]
  constructor
  · rintro ((⟨l, hl, hi⟩ | ⟨l, hl, hi⟩) | ⟨l, hl, hi⟩)
    · exact ⟨l, hl, Or.inl (Or.inl hi)⟩
    · exact ⟨l, hl, Or.inl (Or.inr hi)⟩
    · exact ⟨l, hl, Or.inr hi⟩
  · rintro ⟨l, hl, (hi | hi) | hi⟩
    · exact Or.inl (Or.inl ⟨l, hl, hi⟩)
    · exact Or.inl (Or.inr ⟨l, hl, hi⟩)
    · exact Or.inr ⟨l, hl, hi⟩

theorem terminal_ofOccurrences (foot : L → RecoveryMasks I) (f : Finset L) :
    (ofOccurrences foot f).terminal = f.biUnion fun l => (foot l).terminal := by
  ext i
  rw [terminal, beforePhaseTail_ofOccurrences]
  simp only [terminal, ofOccurrences, mem_union, mem_biUnion]
  constructor
  · rintro (⟨l, hl, hi⟩ | ⟨l, hl, hi⟩)
    · exact ⟨l, hl, Or.inl hi⟩
    · exact ⟨l, hl, Or.inr hi⟩
  · rintro ⟨l, hl, hi | hi⟩
    · exact Or.inl ⟨l, hl, hi⟩
    · exact Or.inr ⟨l, hl, hi⟩

theorem ditExtract_subset_beforePhaseTail (m : RecoveryMasks I) :
    m.ditExtract ⊆ m.beforePhaseTail :=
  (subset_union_left : m.ditExtract ⊆ m.ditExtract ∪ m.ditTail).trans subset_union_left

theorem beforePhaseTail_subset_terminal (m : RecoveryMasks I) :
    m.beforePhaseTail ⊆ m.terminal :=
  subset_union_left

theorem ditExtract_subset_terminal (m : RecoveryMasks I) :
    m.ditExtract ⊆ m.terminal :=
  m.ditExtract_subset_beforePhaseTail.trans m.beforePhaseTail_subset_terminal

end RecoveryFaultSets.RecoveryMasks

namespace OccurrenceCover

variable {I L A : Type} [DecidableEq I] [DecidableEq A] [Fintype L]

/-- Pull back a physical fault draw through an injective schedule clock,
then union its geometric footprint. Occurrences not owned by this
clock make no contribution. -/
def columns (clock : L ↪ A) (foot : L → Finset I) (f : Finset A) : Finset I :=
  (univ.filter fun l => clock l ∈ f).biUnion foot

@[simp]
theorem mem_columns (clock : L ↪ A) (foot : L → Finset I) (f : Finset A) (i : I) :
    i ∈ columns clock foot f ↔ ∃ l, clock l ∈ f ∧ i ∈ foot l := by
  simp [columns]

omit [Fintype L] in
private theorem union_card_le_sum (f : Finset L) (foot : L → Finset I) :
    (f.biUnion foot).card ≤ ∑ l ∈ f, (foot l).card := by
  classical
  induction f using Finset.induction_on with
  | empty => simp
  | @insert l f hl ih =>
    rw [biUnion_insert, sum_insert hl]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- A single budget applies even if some columns are shared by all
stages. The multiplicity counted on the right is physical locations. -/
theorem card_columns_le (clock : L ↪ A) (foot : L → Finset I) (f : Finset A)
    (q : ℕ) (h : ∀ l, (foot l).card ≤ q) :
    (columns clock foot f).card ≤ q * f.card := by
  classical
  let s : Finset L := univ.filter fun l => clock l ∈ f
  have hs : s.map clock ⊆ f := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hl
    exact (mem_filter.mp hk).2
  have hc : s.card ≤ f.card := by simpa only [card_map] using card_le_card hs
  calc
    (columns clock foot f).card ≤ ∑ l ∈ s, (foot l).card := union_card_le_sum s foot
    _ ≤ ∑ _l ∈ s, q := sum_le_sum fun l _ => h l
    _ = q * s.card := by simp [Nat.mul_comm]
    _ ≤ q * f.card := Nat.mul_le_mul_left q hc

end OccurrenceCover

namespace RecoveryFaultSets

open AddressedFaultSupport RepeatedExtraction FeedbackGate RecoveryLaneFault

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p : ℕ} [Fact p.Prime]

omit [Fintype I] in
private theorem card_projection_le_one {X : Type} (g : Finset X)
    (π : X → I) (i : I) (h : ∀ x ∈ g, π x = i) : (g.image π).card ≤ 1 := by
  have hsub : g.image π ⊆ {i} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_singleton.mpr (h y hy)
  simpa only [card_singleton] using card_le_card hsub

private theorem extraction_card_le_one (visits : List (J × I))
    (l : Fin (addressedExtraction (p := p) visits).length) :
    ((addressedExtraction (p := p) visits)[l].ports.image Prod.snd).card ≤ 1 := by
  have hm := List.getElem_mem l.isLt
  simp only [addressedExtraction, extractionSchedule, List.mem_map] at hm
  obtain ⟨g, ⟨v, _, rfl⟩, hg⟩ := hm
  have he : FeedbackGate.addressed (extractionGate (p := p) v) =
      (addressedExtraction (p := p) visits)[l] := hg
  rw [← he]
  apply card_projection_le_one _ _ v.2
  intro t ht
  change t ∈ ({(none, v.2), (some v.1, v.2)} : Finset (Option J × I)) at ht
  rcases mem_insert.mp ht with rfl | ht
  · rfl
  · rw [mem_singleton.mp ht]

open RecoveryFaultLocations in
private theorem tail_card_le_one (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (waits : List (PrivateReports.Site I p))
    (l : Fin (tailWithWaits C q order waits).length) :
    ((tailWithWaits C q order waits)[l].ports.image Prod.fst).card ≤ 1 := by
  obtain ⟨i, hi⟩ :=
    tailWithWaits_ports C q order waits _ (List.getElem_mem l.isLt)
  exact card_projection_le_one _ _ i fun t ht => (PrivateReports.mem_laneSites i t).mp (hi ht)

/-- This is a property of the actual native gate lists. Copy SUM,
private additions and the listed waits are all single-column in their
respective wire conventions. No restriction on a Kraus replacement
beyond its existing physical port declaration enters this count. -/
theorem nativeSchedule_terminal_card_le_one (s : OwnedRecovery.NativeSchedule I p)
    (l : s.Clock) :
    ((nativeRecoveryFootprint s.ditCode s.phaseCode s.ditRadius s.phaseRadius
        s.ditSchedule s.phaseSchedule s.ditWaits s.phaseWaits l).terminal).card ≤ 1 := by
  rcases l with l | (l | (l | l))
  · simpa [nativeRecoveryFootprint, RecoveryClock.footprint, RecoveryMasks.terminal,
      RecoveryMasks.beforePhaseTail] using
      extraction_card_le_one (p := p) s.ditSchedule.visits l
  · simpa [nativeRecoveryFootprint, RecoveryClock.footprint, RecoveryMasks.terminal,
      RecoveryMasks.beforePhaseTail] using
      tail_card_le_one s.ditCode s.ditRadius s.ditSchedule.order s.ditWaits l
  · simpa [nativeRecoveryFootprint, RecoveryClock.footprint, RecoveryMasks.terminal,
      RecoveryMasks.beforePhaseTail] using
      extraction_card_le_one (p := p) s.phaseSchedule.visits l
  · simpa [nativeRecoveryFootprint, RecoveryClock.footprint, RecoveryMasks.terminal,
      RecoveryMasks.beforePhaseTail] using
      tail_card_le_one s.phaseCode s.phaseRadius s.phaseSchedule.order s.phaseWaits l

end RecoveryFaultSets

namespace TwoBlockSumBoundary

open RecoveryFaultSets

variable {I A : Type} [Fintype I] [DecidableEq I]
  {p : ℕ} [Fact p.Prime] {b s : Bool → OwnedRecovery.NativeSchedule I p} {pre post : List I}

local notation "Clock" => (PairedClock b pre ⊕ PairedClock s post)

noncomputable section

/-- All terminal columns of the first round and the transversal SUM
feed the successor. Only the chosen block's early columns count in
that successor's selectors. -/
def pipeEarlyFoot (clock : Clock ↪ A) (j : Bool) : Clock → Finset I
  | .inl (.inl k) => ((pairedIncoming (pipePre clock)).footprint k.1 k.2).terminal
  | .inl (.inr k) => (addressedSUM (p := p) pre)[k].ports.image Prod.snd
  | .inr (.inl k) => if k.1 = j then
      ((pairedIncoming (pipePost clock)).footprint k.1 k.2).beforePhaseTail else ∅
  | .inr (.inr _) => ∅

theorem pipeEarlyFoot_card_le_one (clock : Clock ↪ A) (j : Bool) (l : Clock) :
    (pipeEarlyFoot clock j l).card ≤ 1 := by
  rcases l with (⟨k, l⟩ | l) | (⟨k, l⟩ | l)
  · exact nativeSchedule_terminal_card_le_one (b k) l
  · obtain ⟨h, he⟩ := addressedSUM_portColumn (p := p) pre l.val l.isLt
    change ((addressedSUM (p := p) pre)[l.val].ports.image Prod.snd).card ≤ 1
    rw [he, card_singleton]
  · classical
    by_cases h : k = j
    · subst k
      simp only [pipeEarlyFoot]
      exact (card_le_card (RecoveryMasks.beforePhaseTail_subset_terminal _)).trans
        (nativeSchedule_terminal_card_le_one (s j) l)
    · simp [pipeEarlyFoot, h]
  · simp [pipeEarlyFoot]

variable [DecidableEq A]

/-- The conservative union used by the phase selector is exactly the
union of columns on its restricted original clock, not a sum of
terminal-cardinality estimates for different stages. -/
theorem pipe_earlyColumns_eq (clock : Clock ↪ A) (j : Bool) (f : Finset A) :
    pairedResidual (pipePre clock) f ∪ (incomingMasks (pipePost clock) j f).beforePhaseTail =
      OccurrenceCover.columns clock (pipeEarlyFoot clock j) f := by
  simp only [pairedResidual, incomingMasks, RecoveryMasks.terminal_ofOccurrences,
    RecoveryMasks.beforePhaseTail_ofOccurrences]
  ext i
  simp only [sumDrawColumns, mem_union, mem_biUnion, OwnedRecovery.mem_draw, mem_sumDraw,
    OccurrenceCover.mem_columns]
  constructor
  · rintro (((⟨u, hu, hi⟩ | ⟨u, hu, hi⟩) | ⟨u, hu, hi⟩) | ⟨u, hu, hi⟩)
    · exact ⟨.inl (.inl ⟨false, u⟩), hu, hi⟩
    · exact ⟨.inl (.inl ⟨true, u⟩), hu, hi⟩
    · exact ⟨.inl (.inr u), hu, hi⟩
    · exact ⟨.inr (.inl ⟨j, u⟩), hu, by simpa [pipeEarlyFoot] using hi⟩
  · rintro ⟨(⟨k, u⟩ | u) | (⟨k, u⟩ | u), hu, hi⟩
    · cases k
      · exact Or.inl (Or.inl (Or.inl ⟨u, hu, hi⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨u, hu, hi⟩))
    · exact Or.inl (Or.inr ⟨u, hu, hi⟩)
    · by_cases h : k = j
      · subst k
        exact Or.inr ⟨u, hu, by simpa [pipeEarlyFoot] using hi⟩
      · simp [pipeEarlyFoot, h] at hi
    · simp [pipeEarlyFoot] at hi

theorem pipe_earlyColumns_card_le (clock : Clock ↪ A) (j : Bool) (f : Finset A) :
    (pairedResidual (pipePre clock) f ∪
      (incomingMasks (pipePost clock) j f).beforePhaseTail).card ≤ f.card := by
  rw [pipe_earlyColumns_eq]
  simpa only [one_mul] using
    OccurrenceCover.card_columns_le clock (pipeEarlyFoot clock j) f 1
      (pipeEarlyFoot_card_le_one clock j)

/-- Nominal incoming error supports consume only the incoming code's
own headroom. The second round does not need any extra factor for
sharing the original draw with the first round or the transversal gate. -/
structure PipeHeadroom (b s : Bool → OwnedRecovery.NativeSchedule I p) (m : ℕ) : Prop where
  preDit : ∀ j, (b j).ditInput.card + m ≤ (b j).ditRadius
  prePhase : ∀ j, (b j).phaseInput.card + m ≤ (b j).phaseRadius
  postDit : ∀ j, m ≤ (s j).ditRadius
  postPhase : ∀ j, m ≤ (s j).phaseRadius

theorem not_pipeBad_of_card_le (clock : Clock ↪ A) {m : ℕ} (h : PipeHeadroom b s m)
    {f : Finset A} (hf : f.card ≤ m) : ¬ PipeBad clock f := by
  have hbudget (j : Bool) := (pipe_earlyColumns_card_le clock j f).trans hf
  have hp (j : Bool) : (incomingMasks (pipePre clock) j f).terminal.card ≤ m := by
    apply (card_le_card ?_).trans (hbudget false)
    intro i hi
    refine mem_union_left _ (mem_union_left _ ?_)
    cases j
    · exact mem_union_left _ hi
    · exact mem_union_right _ hi
  have hpre (j : Bool) : (incomingMasks (pipePre clock) j f).Fits
      (b j).ditInput (b j).phaseInput (b j).ditRadius (b j).phaseRadius := by
    let x := incomingMasks (pipePre clock) j f
    have hX := (card_le_card x.ditExtract_subset_terminal).trans (hp j)
    have hZ := (card_le_card x.beforePhaseTail_subset_terminal).trans (hp j)
    exact ⟨(card_union_le _ _).trans ((Nat.add_le_add_left hX _).trans (h.preDit j)),
      (card_union_le _ _).trans ((Nat.add_le_add_left hZ _).trans (h.prePhase j)),
      (hp j).trans (le_min ((Nat.le_add_left _ _).trans (h.preDit j))
        ((Nat.le_add_left _ _).trans (h.prePhase j)))⟩
  rintro (hp' | hs')
  · rcases hp' with hfirst | hdim
    · apply hfirst
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact ((pairedIncoming (pipePre clock)).mem_badParents.mp hj) (hpre j)
    · exact (not_lt_of_ge ((pairedResidual (pipePre clock) f).card_le_univ)) hdim
  · apply hs'
    intro j
    have hZ := hbudget j
    have hX := card_le_card (union_subset_union (Subset.refl (pairedResidual (pipePre clock) f))
      (RecoveryMasks.ditExtract_subset_beforePhaseTail (incomingMasks (pipePost clock) j f)))
    exact ⟨hX.trans (hZ.trans (h.postDit j)), hZ.trans (h.postPhase j)⟩

variable [Fintype A]

end

end TwoBlockSumBoundary

end FTQCLean.AharonovBenOr

end

/-!
## Consecutive native SUM handoffs with an actual shared stage

There is one middle recovery, one middle SUM and one original fault draw.
The good branch passes the middle recovery's actual register to the next
SUM. The separate right-first fault accounting charges the shared stage
at most once; it is not a bad-rectangle replacement or a recursion theorem.
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open Finset Matrix JointPhaseExtractionFault RecoveryFaultSets
open scoped BigOperators Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {a b c : Bool → OwnedRecovery.NativeSchedule I p}
  {l m n : List I} {A : Type}

local notation "L" => PairedClock a l
local notation "M" => PairedClock b m
local notation "N" => PairedClock c n
local notation "Time" => L ⊕ (M ⊕ N)

/-- Window covering the first SUM and its outgoing recovery. -/
def firstWindow (clock : Time ↪ A) : (L ⊕ M) ↪ A :=
  ⟨Sum.elim (fun i => clock (.inl i)) (fun j => clock (.inr (.inl j))), by
    intro x y h
    cases x <;> cases y <;> simpa using clock.injective h⟩

/-- Window covering the second SUM and its outgoing recovery. Its first
stage is the actual second stage of the first window. -/
def secondWindow (clock : Time ↪ A) : (M ⊕ N) ↪ A :=
  ⟨fun i => clock (.inr i), fun _ _ h => Sum.inr.inj (clock.injective h)⟩

theorem sharedRecoveryTag_eq (clock : Time ↪ A) (j : Bool) (x : (b j).Clock) :
    (pairedIncoming (pipePost (firstWindow clock))).tag j x =
      (pairedIncoming (pipePre (secondWindow clock))).tag j x := rfl

theorem sharedMasks_eq [DecidableEq A] (clock : Time ↪ A) (j : Bool) (f : Finset A) :
    incomingMasks (pipePost (firstWindow clock)) j f =
      incomingMasks (pipePre (secondWindow clock)) j f := rfl

section Physical

open RepeatedExtraction AddressedFaultSupport QuantumCircuit
open RecoveryLaneFault JointExtractionFault

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Env" => OtherPorts I p

noncomputable local instance sharedEnv : Fintype Env := inferInstance

noncomputable local instance sharedEnvPair : Fintype (Env × Env) := inferInstance

variable {Ω H T J V R F : Type} [Fintype H] [Fintype T] [Fintype J] [Fintype V]

local notation "Label" => (H × T) × (J × V) × (Raw I p × Raw I p)

end Physical

/-- The retained region of the earlier (truncated) window when the
later one is charged with the whole shared stage. -/
noncomputable def firstOnly (clock : Time ↪ A) : Finset A :=
  univ.map ⟨fun i => clock (.inl i), fun _ _ h => Sum.inl.inj (clock.injective h)⟩

/-- The later window owns the shared stage and its new continuation. -/
noncomputable def secondRegion (clock : Time ↪ A) : Finset A :=
  univ.map (secondWindow clock)

theorem mem_firstOnly (clock : Time ↪ A) {x : A} :
    x ∈ firstOnly clock ↔ ∃ i : L, clock (.inl i) = x := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact mem_map.mpr ⟨i, mem_univ _, hi⟩

theorem mem_secondRegion (clock : Time ↪ A) {x : A} :
    x ∈ secondRegion clock ↔ ∃ i : M ⊕ N, clock (.inr i) = x := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact mem_map.mpr ⟨i, mem_univ _, hi⟩

theorem disjoint_firstOnly_secondRegion (clock : Time ↪ A) :
    Disjoint (firstOnly clock) (secondRegion clock) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i, rfl⟩ := (mem_firstOnly clock).mp hx
  obtain ⟨j, hj⟩ := (mem_secondRegion clock).mp hy
  exact Sum.inr_ne_inl (clock.injective hj)

section Charging

variable [DecidableEq A]

/-- Joint failure test on a right-first retained clock. This is a
counting certificate only: truncating the fault search does not
replace the physical middle instrument by a clean one. -/
def TruncatedJointBad (clock : Time ↪ A) (f : Finset A) : Prop :=
  PipeBad (firstWindow clock) (f ∩ firstOnly clock) ∧
    PipeBad (secondWindow clock) (f ∩ secondRegion clock)

theorem truncatedJointBad_counts (clock : Time ↪ A) {r s : ℕ}
    (h₁ : PipeHeadroom a b r) (h₂ : PipeHeadroom b c s) {f : Finset A}
    (h : TruncatedJointBad clock f) :
    r + 1 ≤ (f ∩ firstOnly clock).card ∧ s + 1 ≤ (f ∩ secondRegion clock).card := by
  constructor
  · exact Nat.succ_le_of_lt (Nat.lt_of_not_ge
      (fun hf => not_pipeBad_of_card_le (firstWindow clock) h₁ hf h.1))
  · exact Nat.succ_le_of_lt (Nat.lt_of_not_ge
      (fun hf => not_pipeBad_of_card_le (secondWindow clock) h₂ hf h.2))

end Charging

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

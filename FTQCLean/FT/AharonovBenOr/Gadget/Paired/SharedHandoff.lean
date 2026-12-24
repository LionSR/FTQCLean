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

/-- The conservative failure probability starts at degree m+1 when
both rounds have headroom m. The law is still one joint
local-stochastic law, and no independence of rounds is required. -/
theorem pipeBadMass_le_native_headroom {O : Type} [Fintype O]
    (a : FTQCLean.FaultRecordLaw A O) (clock : Clock ↪ A) {m : ℕ}
    (h : PipeHeadroom b s m) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hr : ∀ l, a.rates l ≤ η) :
    a.jointEventMass (fun f _ => PipeBad clock f) ≤ (pipeWitnesses clock).card * η ^ (m + 1) :=
  pipeBadMass_le_card_mul_pow a clock (m + 1) η hη hη1 hr
    (fun _ hf => not_pipeBad_of_card_le clock h (Nat.le_of_lt_succ hf))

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

theorem sharedStage_eq (clock : Time ↪ A) :
    pipePost (firstWindow clock) = pipePre (secondWindow clock) := by
  ext i
  rfl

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

/-- The instrument itself has exactly the same draw premise on the two
sides of the overlap, not just a compatible bound on its error count. -/
theorem sharedMatchesDraw_iff [DecidableEq A] (clock : Time ↪ A) (j : Bool)
    (B : OwnedRecoveryInstrument (b j) A Ω H T J V) :
    B.MatchesDraw b (incomingEmbedding (pipePost (firstWindow clock))) j ↔
      B.MatchesDraw b (incomingEmbedding (pipePre (secondWindow clock))) j := Iff.rfl

set_option maxHeartbeats 1000000 in
-- Elaborating the dependent record of the two consecutive SUM gates.
/-- Two physical noisy SUMs with their actual output recoveries.
Use a single realization of the middle instrument, conditioned on the
same draw and record. Its output stays live through the second SUM. -/
theorem consecutiveGood_nativeBranch [Finite R] [DecidableEq A] (clock : Time ↪ A)
    (B : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T J V)
    (C : ∀ j, OwnedRecoveryInstrument (c j) A Ω H T J V)
    (hB : ∀ j, (B j).MatchesDraw b (incomingEmbedding (pipePost (firstWindow clock))) j)
    (hC : ∀ j, (C j).MatchesDraw c (incomingEmbedding (pipePost (secondWindow clock))) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ cX cZ : Bool → U)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (hdBX : ∀ j, ((2 * (b j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).ditCode : Set U))
    (hdBZ : ∀ j, ((2 * (b j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).phaseCode : Set U))
    (hdCX : ∀ j, ((2 * (c j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((c j).ditCode : Set U))
    (hdCZ : ∀ j, ((2 * (c j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((c j).phaseCode : Set U))
    (hBC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (b j).ditCode)
    (hBF : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun v => polynomialLabelKet α hα d v.1 v.2) y ≠ 0 → y.2 ∈ (b j).phaseCode)
    (hCC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (c j).ditCode)
    (hCF : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun v => polynomialLabelKet α hα d v.1 v.2) y ≠ 0 → y.2 ∈ (c j).phaseCode)
    (hl : l.Nodup) (hl' : ∀ i, i ∈ l) (hm : m.Nodup) (hm' : ∀ i, i ∈ m)
    (ψ : R × (ZMod p × ZMod p) → ℂ) {u : (R × F) × W → ℂ}
    {x : Finset A × Ω}
    (hleft : ¬ PipeBad (firstWindow clock) x.1) (hright : ¬ PipeBad (secondWindow clock) x.1)
    (hu : RecordedPairSpan ((incomingMasks (pipePre (firstWindow clock)) false x.1).terminal ∪
        (incomingMasks (pipePre (firstWindow clock)) true x.1).terminal)
        (encodedPair α hα d ψ) u)
    {K : SUMClock I p l → Type} [∀ i, Fintype (K i)]
    {K' : SUMClock I p m → Type} [∀ i, Fintype (K' i)]
    (P : NativeKrausPattern (addressedSUM (p := p) l) K)
    (Q : NativeKrausPattern (addressedSUM (p := p) m) K')
    (hP : ∀ i, P.marked i = true ↔ sumEmbedding (pipePre (firstWindow clock)) i ∈ x.1)
    (hQ : ∀ i, Q.marked i = true ↔ sumEmbedding (pipePost (firstWindow clock)) i ∈ x.1)
    (i : P.Outcome) (j : Q.Outcome) (k₀ k₁ k₂ k₃ : Label) :
    let ψ₁ := fun y : R × (ZMod p × ZMod p) => ψ (y.1, (y.2.1, y.2.2 - y.2.1))
    let ψ₂ := fun y : R × (ZMod p × ZMod p) => ψ₁ (y.1, (y.2.1, y.2.2 - y.2.1))
    let mid := appendPairRecovery
      (ownedSelectedFamily (B false) (weights false) 0 0 (bX false) (bZ false) x k₀)
      (ownedSelectedFamily (B true) (weights true) 0 0 (bX true) (bZ true) x k₁)
      (onPair (P.operator i) u)
    RecordedPairSpan ((incomingMasks (pipePost (secondWindow clock)) false x.1).terminal ∪
        (incomingMasks (pipePost (secondWindow clock)) true x.1).terminal)
      (encodedPair α hα d ψ₂)
      (appendPairRecovery
        (ownedSelectedFamily (C false) (weights false) 0 0 (cX false) (cZ false) x k₂)
        (ownedSelectedFamily (C true) (weights true) 0 0 (cX true) (cZ true) x k₃)
        (onPair (Q.operator j) mid)) := by
  dsimp only
  have hmid := pipeGood_encodedHandoff (firstWindow clock) B hB weights bX bZ α hα d
    hdBX hdBZ hBC hBF hl hl' ψ hleft hu P hP i k₀ k₁
  exact pipeGood_encodedHandoff (secondWindow clock) C hC weights cX cZ α hα d
    hdCX hdCZ hCC hCF hm hm' _ hright hmid Q hQ j k₂ k₃

set_option maxHeartbeats 900000 in
-- Dependent second-gate histories retain the first instrument's records.
/-- The actual two-window instrument preserves mixed Gram sums even on
failed draws. The second gate family can depend on the first SUM
outcome and the two middle recovery reports. These reports occur once
in the nested sum; no independent copy of the middle instrument occurs. -/
theorem consecutiveNative_complete [Fintype R] [Fintype F]
    (B : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T J V)
    (C : ∀ j, OwnedRecoveryInstrument (c j) A Ω H T J V)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ cX cZ : Bool → U) (x : Finset A × Ω)
    {K : SUMClock I p l → Type} [∀ i, Fintype (K i)]
    {K' : SUMClock I p m → Type} [∀ i, Fintype (K' i)]
    (P : NativeKrausPattern (addressedSUM (p := p) l) K)
    (Q : P.Outcome → Label → Label → NativeKrausPattern (addressedSUM (p := p) m) K')
    (v w : (R × F) × W → ℂ) :
    let mid i k t (z : (R × F) × W → ℂ) := appendPairRecovery
      (ownedSelectedFamily (B false) (weights false) 0 0 (bX false) (bZ false) x k)
      (ownedSelectedFamily (B true) (weights true) 0 0 (bX true) (bZ true) x t)
      (onPair (P.operator i) z)
    let out i k t j r s (z : (R × F) × W → ℂ) := appendPairRecovery
      (ownedSelectedFamily (C false) (weights false) 0 0 (cX false) (cZ false) x r)
      (ownedSelectedFamily (C true) (weights true) 0 0 (cX true) (cZ true) x s)
      (onPair ((Q i k t).operator j) (mid i k t z))
    (∑ i, ∑ k, ∑ t, ∑ j, ∑ r, ∑ s,
      jointPair (out i k t j r s v) (out i k t j r s w)) = jointPair v w := by
  intro mid out
  have h (i : P.Outcome) (k t : Label) :
      (∑ j, ∑ r, ∑ s, jointPair (out i k t j r s v) (out i k t j r s w)) =
        jointPair (mid i k t v) (mid i k t w) :=
    appendOwnedRecovery_afterSUM_complete (Q i k t) C weights cX cZ x
      (mid i k t v) (mid i k t w)
  simp_rw [h]
  exact appendOwnedRecovery_afterSUM_complete P B weights bX bZ x v w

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

theorem truncatedJointBad_total (clock : Time ↪ A) {r s : ℕ}
    (h₁ : PipeHeadroom a b r) (h₂ : PipeHeadroom b c s) {f : Finset A}
    (h : TruncatedJointBad clock f) : r + s + 2 ≤ f.card := by
  have hc := truncatedJointBad_counts clock h₁ h₂ h
  have hd := (disjoint_firstOnly_secondRegion clock).mono
    (inter_subset_right (s₁ := f)) (inter_subset_right (s₁ := f))
  have hs : (f ∩ firstOnly clock) ∪ (f ∩ secondRegion clock) ⊆ f :=
    union_subset inter_subset_left inter_subset_left
  have hu := card_le_card hs
  rw [card_union_of_disjoint hd] at hu
  omega

/-- Retain all correlations of the original fault law. The witness
regions are disjoint subsets of that same draw, even when the
reported histories decide which marked replacement is applied. -/
theorem truncatedJointBad_mass {O : Type} [Fintype O] [Fintype A]
    (law : FTQCLean.FaultRecordLaw A O) (clock : Time ↪ A) {r s : ℕ}
    (h₁ : PipeHeadroom a b r) (h₂ : PipeHeadroom b c s) (η : ℝ) (hη : 0 ≤ η)
    (hr : ∀ i, law.rates i ≤ η) :
    law.jointEventMass (fun f _ => TruncatedJointBad clock f) ≤
      ((firstOnly clock).card.choose (r + 1) : ℝ) * η ^ (r + 1) *
        (((secondRegion clock).card.choose (s + 1) : ℝ) * η ^ (s + 1)) := by
  classical
  let W : Bool → Finset (Finset A) := fun j =>
    if j then (secondRegion clock).powersetCard (s + 1) else (firstOnly clock).powersetCard (r + 1)
  have hw := law.jointEventMass_le_witness_product (fun f _ => TruncatedJointBad clock f)
    (univ : Finset Bool) W (by
      intro f o _ hf
      obtain ⟨hfl, hfr⟩ := truncatedJointBad_counts clock h₁ h₂ hf
      obtain ⟨u, hu, huc⟩ := exists_subset_card_eq hfl
      obtain ⟨v, hv, hvc⟩ := exists_subset_card_eq hfr
      refine ⟨fun j => if j then v else u, ?_, ?_⟩
      · intro j _
        cases j
        · exact ⟨mem_powersetCard.mpr ⟨hu.trans inter_subset_right, huc⟩,
            hu.trans inter_subset_left⟩
        · exact ⟨mem_powersetCard.mpr ⟨hv.trans inter_subset_right, hvc⟩,
            hv.trans inter_subset_left⟩
      · intro i _ j _ hij
        have hd := (disjoint_firstOnly_secondRegion clock).mono
          (hu.trans inter_subset_right) (hv.trans inter_subset_right)
        cases i <;> cases j
        · exact (hij rfl).elim
        · exact hd
        · exact hd.symm
        · exact (hij rfl).elim)
  refine hw.trans ?_
  rw [Fintype.prod_bool, mul_comm (law.budget (W true))]
  exact mul_le_mul
    (law.budget_powersetCard_le _ _ (fun i _ => hr i))
    (law.budget_powersetCard_le _ _ (fun i _ => hr i))
    (by
      exact Finset.sum_nonneg fun U _ => Finset.prod_nonneg fun i _ =>
        law.stochastic.rate_nonneg i)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hη _))

end Charging

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

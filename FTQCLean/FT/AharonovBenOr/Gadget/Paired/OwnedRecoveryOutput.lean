/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedRecoveryReduction
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.RecoveryOutputError

/-!
# Physical recovery error from an owned fault law

The external fault draw and classical side record index complete
instruments. A native recovery's internal Kraus labels and final
syndrome records are summed inside each instrument, not resampled from
the external record. A single physical fault law determines both the
unconditional quantum output and the coarse bad event.
-/

open Matrix Finset QuantumCircuit
open scoped Matrix BigOperators
namespace FTQCLean.FaultRecordLaw

variable {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]

/-- Index the original joint law by one finite product, without taking
the product of either marginal. -/
def pairWeight (a : FaultRecordLaw Loc Ω) (x : Finset Loc × Ω) : ℝ :=
  a.joint x.1 x.2

theorem pairWeight_nonneg (a : FaultRecordLaw Loc Ω) (x : Finset Loc × Ω) :
    0 ≤ a.pairWeight x := a.joint_nonneg _ _

theorem sum_pairWeight (a : FaultRecordLaw Loc Ω) :
    ∑ x, a.pairWeight x = 1 := by
  rw [Fintype.sum_prod_type]
  exact a.stochastic.sum_eq_one

/-- The probability missing from the successful physical draws is
exactly their complement, including the original record. -/
theorem one_sub_pairWeight (a : FaultRecordLaw Loc Ω) (E : Finset Loc → Ω → Prop)
    [DecidablePred (fun x : Finset Loc × Ω => E x.1 x.2)] :
    1 - (∑ x ∈ Finset.univ.filter (fun x : Finset Loc × Ω => E x.1 x.2), a.pairWeight x) =
      a.jointEventMass (fun F o => ¬ E F o) := by
  classical
  have hc : (∑ x ∈ Finset.univ.filter (fun x : Finset Loc × Ω => E x.1 x.2), a.pairWeight x) +
      (∑ x ∈ Finset.univ.filter (fun x : Finset Loc × Ω => ¬ E x.1 x.2), a.pairWeight x) = 1 := by
    rw [sum_filter_add_sum_filter_not, a.sum_pairWeight]
  rw [← hc, add_sub_cancel_left]
  simp only [jointEventMass, sum_filter]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro F _
  apply sum_congr rfl
  intro o _
  by_cases h : E F o <;> simp [h, pairWeight]

end FTQCLean.FaultRecordLaw

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open FeedbackGate AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault
open OwnedRecovery (NativeSchedule)

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Record" => Raw I p

/-- A complete realized instrument at one native recovery. Phase stages
may depend on earlier Kraus labels, while the declared physical locations
are always taken from the same clock. -/
structure OwnedRecoveryInstrument (s : NativeSchedule I p) (L Ω A T B U : Type)
    [Fintype A] [Fintype T] [Fintype B] [Fintype U] where
  ditExtract : Finset L × Ω → A → ExtractionHistory s.ditSchedule p
  ditTail : Finset L × Ω → T → TailHistory s.ditCode s.ditRadius s.ditSchedule.order s.ditWaits
  phaseExtract : Finset L × Ω → A × T → B → ExtractionHistory s.phaseSchedule p
  phaseTail : Finset L × Ω → A × T → U →
    TailHistory s.phaseCode s.phaseRadius s.phaseSchedule.order s.phaseWaits
  ditExtract_complete : ∀ x, ∑ k, (evalHistory (ditExtract x k).steps)ᴴ *
    evalHistory (ditExtract x k).steps = 1
  ditTail_complete : ∀ x, ∑ k, (evalHistory (ditTail x k).steps)ᴴ *
    evalHistory (ditTail x k).steps = 1
  phaseExtract_complete : ∀ x kl, ∑ k, (evalHistory (phaseExtract x kl k).steps)ᴴ *
    evalHistory (phaseExtract x kl k).steps = 1
  phaseTail_complete : ∀ x kl, ∑ k, (evalHistory (phaseTail x kl k).steps)ᴴ *
    evalHistory (phaseTail x kl k).steps = 1

section NativeBranch

variable {K L : Type} [DecidableEq L]
  (S : K → NativeSchedule I p) (clock : (Σ j, (S j).Clock) ↪ L) (j : K)

local notation "own" => OwnedRecovery.ofNativeEmbedding S clock
private abbrev ditExtractList (v : NativeSchedule I p) :=
  RepeatedExtraction.addressedExtraction (p := p) v.ditSchedule.visits

private noncomputable abbrev ditTailList (v : NativeSchedule I p) :=
  tailWithWaits v.ditCode v.ditRadius v.ditSchedule.order v.ditWaits

private abbrev phaseExtractList (v : NativeSchedule I p) :=
  RepeatedExtraction.addressedExtraction (p := p) v.phaseSchedule.visits

private noncomputable abbrev phaseTailList (v : NativeSchedule I p) :=
  tailWithWaits v.phaseCode v.phaseRadius v.phaseSchedule.order v.phaseWaits

local notation "EX" => ditExtractList (S j)
local notation "TX" => ditTailList (S j)
local notation "EZ" => phaseExtractList (S j)
local notation "TZ" => phaseTailList (S j)

/-- Derive the owned coverage equality for actual complete native
patterns, including any adaptive specialization of the two phase
patterns. Only their clock marks, not the outcome labels, are compared. -/
theorem nativeMasks_of_ownedMarks {KA : Fin (EX).length → Type} {KT : Fin (TX).length → Type}
    {KB : Fin (EZ).length → Type} {KU : Fin (TZ).length → Type}
    [∀ i, Fintype (KA i)] [∀ i, Fintype (KT i)] [∀ i, Fintype (KB i)] [∀ i, Fintype (KU i)]
    (F : Finset L)
    (PX : NativeKrausPattern EX KA) (PT : NativeKrausPattern TX KT)
    (PZ : NativeKrausPattern EZ KB) (PU : NativeKrausPattern TZ KU)
    (hX : ∀ i, PX.marked i = true ↔ (own).tag j (Sum.inl i) ∈ F)
    (hT : ∀ i, PT.marked i = true ↔ (own).tag j (Sum.inr (Sum.inl i)) ∈ F)
    (hZ : ∀ i, PZ.marked i = true ↔ (own).tag j (Sum.inr (Sum.inr (Sum.inl i))) ∈ F)
    (hU : ∀ i, PU.marked i = true ↔ (own).tag j (Sum.inr (Sum.inr (Sum.inr i))) ∈ F)
    (a : PX.Outcome) (t : PT.Outcome) (b : PZ.Outcome) (u : PU.Outcome) :
    historyMasks (NativeKrausPattern.extractionHistory (s := (S j).ditSchedule) PX a)
      (NativeKrausPattern.tailHistory (C := (S j).ditCode) (q := (S j).ditRadius)
        (order := (S j).ditSchedule.order) (waits := (S j).ditWaits) PT t)
      (NativeKrausPattern.extractionHistory (s := (S j).phaseSchedule) PZ b)
      (NativeKrausPattern.tailHistory (C := (S j).phaseCode) (q := (S j).phaseRadius)
        (order := (S j).phaseSchedule.order) (waits := (S j).phaseWaits) PU u) =
      RecoveryMasks.ofOccurrences ((own).footprint j) ((own).draw j F) := by
  rw [nativeHistory_masks_eq PX PT PZ PU a t b u]
  have h := RecoveryClock.selected_eq_of_restrictions ((own).draw j F)
    PX.marked PT.marked PZ.marked PU.marked
    (fun i => (hX i).trans (own).mem_draw.symm)
    (fun i => (hT i).trans (own).mem_draw.symm)
    (fun i => (hZ i).trans (own).mem_draw.symm)
    (fun i => (hU i).trans (own).mem_draw.symm)
  rw [h]
  rfl

end NativeBranch

namespace OwnedRecoveryInstrument

variable {K L Ω A T B U R : Type} [Fintype K] [Fintype L] [DecidableEq L]
  [Fintype Ω] [Fintype A] [Fintype T] [Fintype B] [Fintype U] [Fintype R]
variable (S : K → NativeSchedule I p) (clock : (Σ j, (S j).Clock) ↪ L) (j : K)
variable (M : OwnedRecoveryInstrument (S j) L Ω A T B U)

local notation "own" => OwnedRecovery.ofNativeEmbedding S clock

/-- Exact coverage is stated at the level of occurrences. Even when
two stages address the same coordinate, they use different tags. -/
def MatchesDraw : Prop :=
  ∀ (x : Finset L × Ω) (kl : A × T) (mu : B × U),
    historyMasks (M.ditExtract x kl.1) (M.ditTail x kl.2)
      (M.phaseExtract x kl mu.1) (M.phaseTail x kl mu.2) =
      RecoveryMasks.ofOccurrences ((own).footprint j) ((own).draw j x.1)

omit [Fintype K] [Fintype L] [Fintype Ω] in
/-- The source of the support equality is the four restricted marks;
no condition on the numerical values of the raw reports is involved. -/
theorem matches_of_selected
    (marked : (Finset L × Ω) → A × T → B × U → Finset (S j).Clock)
    (hmark : ∀ x kl mu, marked x kl mu = (own).draw j x.1)
    (hledger : ∀ x kl mu,
      historyMasks (M.ditExtract x kl.1) (M.ditTail x kl.2)
        (M.phaseExtract x kl mu.1) (M.phaseTail x kl mu.2) =
      RecoveryMasks.ofOccurrences ((own).footprint j) (marked x kl mu)) :
    M.MatchesDraw S clock j := by
  intro x kl mu
  rw [hledger, hmark]

omit [Fintype L] [Fintype Ω] in
/-- A successful owned clock suffices for every step label in an
instrument with the exact native coverage. -/
theorem good_history (hM : M.MatchesDraw S clock j) (e z : W)
    (he : wordSupport e ⊆ (S j).ditInput) (hz : wordSupport z ⊆ (S j).phaseInput)
    {x : Finset L × Ω} (hx : j ∉ (own).badParents x.1) (kl : A × T) (mu : B × U) :
    (historyMasks (M.ditExtract x kl.1) (M.ditTail x kl.2)
      (M.phaseExtract x kl mu.1) (M.phaseTail x kl mu.2)).Good e z
        (S j).ditRadius (S j).phaseRadius := by
  rw [hM x kl mu]
  have h := (RecoveryMasks.mem_certifiedPatterns.mp
    ((own).good_of_not_mem_badParents hx)).2
  exact (RecoveryMasks.fits_iff_good _ _ _ _ _).mp
    (show (RecoveryMasks.ofOccurrences ((own).footprint j) ((own).draw j x.1)).Fits
      (wordSupport e) (wordSupport z) (S j).ditRadius (S j).phaseRadius from
      ⟨(card_le_card (union_subset_union he Subset.rfl)).trans h.1,
        (card_le_card (union_subset_union hz Subset.rfl)).trans h.2.1, h.2.2⟩)

/-- The probability of a flagged child is bounded by the witnesses
of that child, on the very same physical draw as the quantum output. -/
theorem badMass_le (a : FTQCLean.FaultRecordLaw L Ω) :
    a.jointEventMass (fun F _ => j ∈ (own).badParents F) ≤ a.budget ((own).witnesses j) := by
  classical
  have h := ((own).localStochastic a).sum_superset_le {j}
  rw [a.sum_superset_pushJoint (fun F _ => (own).badParents F) {j}] at h
  simpa only [singleton_subset_iff, prod_singleton] using h

/-- All four instrument labels and both final records are summed.
The clean terminal recovery remains the one in RecoveryOutputError. -/
noncomputable def recovered {d : ℕ} (a : FTQCLean.FaultRecordLaw L Ω) (i : Fin d ≃ R × W)
    (c : I → (ZMod p)ˣ) (e z bX bZ bTX bTZ : W) (ψ : R × W → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ x : Finset L × Ω, ∑ kl : A × T, ∑ mu : B × U, ∑ rs : Record × Record,
    recoveryOutputMatrix i (S j).ditCode (S j).phaseCode (S j).ditRadius (S j).phaseRadius
      (S j).ditSchedule (S j).phaseSchedule c bTX bTZ
      ((Real.sqrt (a.pairWeight x) : ℂ) • historyOutcome
        (M.ditExtract x kl.1) (M.ditTail x kl.2) (M.phaseExtract x kl mu.1)
        (M.phaseTail x kl mu.2) c bX bZ rs (dataWeyl e z ψ))

/-- The trace norm of the unconditional output error is at most twice
the original joint bad-event probability. No stochastic independence,
postselection or assignment of raw quantum reports to fault sites. -/
theorem recovered_traceNorm_le_event {d : ℕ} (a : FTQCLean.FaultRecordLaw L Ω)
    (i : Fin d ≃ R × W) (c : I → (ZMod p)ˣ) (e z bX bZ bTX bTZ : W)
    (ψ : R × W → ℂ) (hM : M.MatchesDraw S clock j)
    (he : wordSupport e ⊆ (S j).ditInput) (hz : wordSupport z ⊆ (S j).phaseInput)
    (hB : ((2 * (S j).ditRadius + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist ((S j).ditCode : Set W))
    (hC : ((2 * (S j).phaseRadius + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist ((S j).phaseCode : Set W))
    (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ (S j).ditCode)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ (S j).phaseCode)
    (hunit : jointPair ψ ψ = 1) :
    traceNorm (M.recovered S j a i c e z bX bZ bTX bTZ ψ -
      vecMulVec (ψ ∘ i) (fun x => star (ψ (i x)))) ≤
      2 * a.jointEventMass (fun F _ => j ∈ (own).badParents F) := by
  classical
  let good := Finset.univ.filter (fun x : Finset L × Ω => j ∉ (own).badParents x.1)
  have H := stochasticRecovery_traceNorm_le i M.ditExtract M.ditTail M.phaseExtract M.phaseTail
    c e z bX bZ bTX bTZ univ good (subset_univ _) a.pairWeight
    (fun x _ => a.pairWeight_nonneg x) a.sum_pairWeight
    (fun x _ => M.ditExtract_complete x) (fun x _ => M.ditTail_complete x)
    (fun x _ => M.phaseExtract_complete x) (fun x _ => M.phaseTail_complete x)
    (fun x hx kl mu => M.good_history S clock j hM e z he hz (mem_filter.mp hx).2 kl mu)
    hB hC ψ hψ hF hunit
  have hevent := a.one_sub_pairWeight (fun F _ => j ∉ (own).badParents F)
  simp only [not_not] at hevent
  have hh : 1 - ∑ x ∈ good, a.pairWeight x =
      a.jointEventMass (fun F _ => j ∈ (own).badParents F) := hevent
  exact H.trans_eq (congrArg (2 * ·) hh)

omit [Fintype K] in
/-- On the original per-location noise law, the actual unconditional
output meets the witnessed trace-norm bound, with arbitrary side
records and reference. -/
theorem recovered_traceNorm_le_budget [Finite K] {d : ℕ} (a : FTQCLean.FaultRecordLaw L Ω)
    (i : Fin d ≃ R × W) (c : I → (ZMod p)ˣ) (e z bX bZ bTX bTZ : W)
    (ψ : R × W → ℂ) (hM : M.MatchesDraw S clock j)
    (he : wordSupport e ⊆ (S j).ditInput) (hz : wordSupport z ⊆ (S j).phaseInput)
    (hB : ((2 * (S j).ditRadius + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist ((S j).ditCode : Set W))
    (hC : ((2 * (S j).phaseRadius + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist ((S j).phaseCode : Set W))
    (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ (S j).ditCode)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ (S j).phaseCode)
    (hunit : jointPair ψ ψ = 1) :
    traceNorm (M.recovered S j a i c e z bX bZ bTX bTZ ψ -
      vecMulVec (ψ ∘ i) (fun x => star (ψ (i x)))) ≤ 2 * a.budget ((own).witnesses j) := by
  classical
  let _ := Fintype.ofFinite K
  exact (M.recovered_traceNorm_le_event S clock j a i c e z bX bZ bTX bTZ ψ hM he hz
    hB hC hψ hF hunit).trans (mul_le_mul_of_nonneg_left (badMass_le S clock j a) (by norm_num))

end OwnedRecoveryInstrument

end FTQCLean.AharonovBenOr.RecoveryFaultSets

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.NoisySuccessorTerminal

/-!
# Native two-round pipeline with one fault record

Both physical noisy recovery rounds, the addressed SUM and the
terminal decoders run at each draw, including failing draws.
The terminal capacity is a separate test on the outgoing support.
-/

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryLaneFault RecoveryFaultSets
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {A Ω H T J V R X : Type} [DecidableEq A]
  [Fintype H] [Fintype T] [Fintype J] [Fintype V]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {pre post : List I} {K : SUMClock I p pre → Type} [∀ u, Fintype (K u)]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Env" => OtherPorts I p
local notation "Label" => (H × T) × (J × V) × (Raw I p × Raw I p)
local notation "Draw" => Finset A × Ω
local notation "Clock" => (PairedClock b pre ⊕ PairedClock s post)

noncomputable local instance pipelineEnv : Fintype Env := inferInstance
noncomputable local instance pipelineEnvPair : Fintype (Env × Env) := inferInstance

noncomputable section

/-- A terminal failure is not necessarily a failure of the second
recovery's input budget. Include both in the event. -/
def TerminalPipeBad (clock : Clock ↪ A) (c d : TerminalBlock I p) (f : Finset A) : Prop :=
  PipeBad clock f ∨ terminalBudget c d < (successorColumns (pipePost clock) f).card

theorem terminalPipeBad_mono (clock : Clock ↪ A) (c d : TerminalBlock I p)
    {f g : Finset A} (h : f ⊆ g) :
    TerminalPipeBad clock c d f → TerminalPipeBad clock c d g := by
  rintro (hp | ht)
  · exact Or.inl (pipeBad_mono clock h hp)
  · exact Or.inr (ht.trans_le (card_le_card (union_subset_union
      (incomingTerminal_mono (pipePost clock) false h)
      (incomingTerminal_mono (pipePost clock) true h))))

/-- Expose the outgoing columns on the original physical clock. -/
theorem successorColumns_eq_occurrences (clock : PairedClock s post ↪ A) (f : Finset A) :
    successorColumns clock f = OccurrenceCover.columns (incomingEmbedding clock)
      (fun u : IncomingClock s => ((pairedIncoming clock).footprint u.1 u.2).terminal) f := by
  ext i
  simp only [successorColumns, incomingMasks, RecoveryMasks.terminal_ofOccurrences,
    mem_union, mem_biUnion, OwnedRecovery.mem_draw, OccurrenceCover.mem_columns]
  constructor
  · rintro (⟨u, hu, hi⟩ | ⟨u, hu, hi⟩)
    · exact ⟨⟨false, u⟩, hu, hi⟩
    · exact ⟨⟨true, u⟩, hu, hi⟩
  · rintro ⟨⟨j, u⟩, hu, hi⟩
    cases j
    · exact Or.inl ⟨u, hu, hi⟩
    · exact Or.inr ⟨u, hu, hi⟩

/-- Count the two outgoing footprints on their common injective
physical clock, rather than adding two worst-case fault counts. -/
theorem successorColumns_card_le (clock : PairedClock s post ↪ A) (f : Finset A) :
    (successorColumns clock f).card ≤ f.card := by
  let foot (u : IncomingClock s) := ((pairedIncoming clock).footprint u.1 u.2).terminal
  rw [successorColumns_eq_occurrences]
  simpa only [one_mul] using
    OccurrenceCover.card_columns_le (incomingEmbedding clock) foot f 1
      (fun u => nativeSchedule_terminal_card_le_one (s u.1) u.2)

theorem not_terminalPipeBad_of_card_le (clock : Clock ↪ A) (c d : TerminalBlock I p)
    {m : ℕ} (h : PipeHeadroom b s m) (ht : m ≤ terminalBudget c d)
    {f : Finset A} (hf : f.card ≤ m) : ¬ TerminalPipeBad clock c d f := by
  rintro (hp | hbad)
  · exact not_pipeBad_of_card_le clock h hf hp
  · exact (not_lt_of_ge ((successorColumns_card_le (pipePost clock) f).trans (hf.trans ht))) hbad

variable [Fintype A] [Fintype Ω] in
/-- A bad event with no witness of size at most `m` obeys the
uniform size-`m+1` union bound under the original local-stochastic law. -/
theorem occurrenceBadMass_le_of_small_good (law : FTQCLean.FaultRecordLaw A Ω)
    (bad : Finset A → Prop) {m : ℕ} (hbad : ∀ f, f.card ≤ m → ¬ bad f)
    (η : ℝ) (hr : ∀ u, law.rates u ≤ η) :
    law.jointEventMass (fun f _ => bad f) ≤
      (Nat.choose (Fintype.card A) (m + 1) : ℝ) * η ^ (m + 1) := by
  classical
  let w := (univ : Finset A).powersetCard (m + 1)
  apply (law.jointEventMass_le_marginal _ bad
    (fun _ _ _ hh => hh)).trans
  refine (law.stochastic.sum_le_sum_of_exists_subset _ w ?_).trans ?_
  · intro f hf
    have hcard : m + 1 ≤ f.card := by
      by_contra! hh
      exact hbad f (Nat.le_of_lt_succ hh) hf
    obtain ⟨g, hgf, hg⟩ := exists_subset_card_eq hcard
    exact ⟨g, mem_powersetCard.mpr ⟨subset_univ _, hg⟩, hgf⟩
  · calc
      _ ≤ ∑ _g ∈ w, η ^ (m + 1) := by
        apply sum_le_sum
        intro g hg
        rw [← (mem_powersetCard.mp hg).2, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun u _ => law.stochastic.rate_nonneg u) (fun u _ => hr u)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_powersetCard, card_univ]

variable [Fintype A] [Fintype Ω] in
/-- The single combined bad event starts at order m+1 under native
headroom, including the new endpoint constraint. This conservative
bound counts size-m+1 subsets of the original physical alphabet. -/
theorem terminalPipeBadMass_le (law : FTQCLean.FaultRecordLaw A Ω)
    (clock : Clock ↪ A) (c d : TerminalBlock I p)
    {m : ℕ} (h : PipeHeadroom b s m) (ht : m ≤ terminalBudget c d)
    (η : ℝ) (hr : ∀ u, law.rates u ≤ η) :
    law.jointEventMass (fun f _ => TerminalPipeBad clock c d f) ≤
      (Nat.choose (Fintype.card A) (m + 1) : ℝ) * η ^ (m + 1) :=
  occurrenceBadMass_le_of_small_good law _ (fun _ hf => not_terminalPipeBad_of_card_le
    clock c d h ht hf) η hr

/-- Input and output native histories share one realized draw.
Neither pair of recovery labels is selected by a success filter. -/
def ownedPipelineDraw (i : X ≃ R × W) (c d : TerminalBlock I p)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (w₀ w₁ : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (x : Draw) (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (v : R × W → ℂ) : Matrix X X ℂ :=
  let m j := ownedSelectedFamily (M j) (w₀ j) (e j) (z j) (bX j) (bZ j) x
  let n j := ownedSelectedFamily (N j) (w₁ j) 0 0 (uX j) (uZ j) x
  ∑ j : Label, ∑ l : Label, successorDrawOutput i c d (P j l) (fun _ => n false) (fun _ => n true)
    (applyLocalPair (m false j) (m true l) v)

omit [DecidableEq A] in
theorem ownedPipelineDraw_posSemidef (i : X ≃ R × W) (c d : TerminalBlock I p)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (w₀ w₁ : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (x : Draw) (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (v : R × W → ℂ) :
    (ownedPipelineDraw i c d M N w₀ w₁ e z bX bZ uX uZ x P v).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ =>
    posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ =>
      successorTerminalBranch_posSemidef _ _ _ _ _ _

omit [DecidableEq A] in
theorem ownedPipelineDraw_trace [Fintype R] [Fintype X] (i : X ≃ R × W)
    (c d : TerminalBlock I p)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (w₀ w₁ : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (x : Draw) (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (v : R × W → ℂ) :
    (ownedPipelineDraw i c d M N w₀ w₁ e z bX bZ uX uZ x P v).trace = jointPair v v := by
  simp only [ownedPipelineDraw, successorDrawOutput, successorTerminalBranch, trace_sum,
    terminalReduced_trace]
  exact pipeOwned_complete M N w₀ w₁ e z bX bZ uX uZ x P v v

section Correctness

variable [Fintype R]

set_option maxHeartbeats 1600000 in
-- The five nested native outcome indices carry both physical recovery rounds.
/-- On a passing draw the complete physical pipeline implements ideal
SUM, starting directly on the encoded input. -/
theorem ownedPipelineDraw_eq_ideal [Finite X] (i : X ≃ R × W) (c d : TerminalBlock I p)
    (clock : Clock ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : ∀ j, (M j).MatchesDraw b (incomingEmbedding (pipePre clock)) j)
    (hN : ∀ j, (N j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (w₀ w₁ : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (he : ∀ j, wordSupport (e j) ⊆ (b j).ditInput)
    (hz : ∀ j, wordSupport (z j) ⊆ (b j).phaseInput)
    (α : U) (hα : ∀ j, α j ≠ 0) (deg : ℕ)
    (h₀X : ∀ j, ((2 * (b j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).ditCode : Set U))
    (h₀Z : ∀ j, ((2 * (b j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).phaseCode : Set U))
    (h₁X : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (h₁Z : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (h₀C : ∀ j (y : ZMod p × U), polynomialLabelKet α hα deg y.1 y.2 ≠ 0 →
      y.2 ∈ (b j).ditCode)
    (h₀F : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (w₀ j)).op
        (fun a => polynomialLabelKet α hα deg a.1 a.2) y ≠ 0 → y.2 ∈ (b j).phaseCode)
    (h₁C : ∀ j (y : ZMod p × U), polynomialLabelKet α hα deg y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (h₁F : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (w₁ j)).op
        (fun a => polynomialLabelKet α hα deg a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : pre.Nodup) (hall : ∀ u, u ∈ pre)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hψ : jointPair (encodedPair α hα deg ψ) (encodedPair α hα deg ψ) = 1)
    (hc : c.Nominal (polynomialLabelKet α hα deg))
    (hd : d.Nominal (polynomialLabelKet α hα deg))
    (x : Draw) (hx : ¬ TerminalPipeBad clock c d x.1)
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (hP : ∀ j l k, (P j l).marked k = true ↔ sumEmbedding (pipePre clock) k ∈ x.1) :
    ownedPipelineDraw i c d M N w₀ w₁ e z bX bZ uX uZ x P (encodedPair α hα deg ψ) =
      idealOutput (onPair (eval (addressedSUM pre)) (encodedPair α hα deg ψ) ∘ i) := by
  let v := encodedPair α hα deg ψ
  let ρ := idealOutput (onPair (eval (addressedSUM pre)) v ∘ i)
  let m j := ownedSelectedFamily (M j) (w₀ j) (e j) (z j) (bX j) (bZ j) x
  let n j := ownedSelectedFamily (N j) (w₁ j) 0 0 (uX j) (uZ j) x
  have hp : ¬ PipeBad clock x.1 := fun h => hx (Or.inl h)
  have hpre : ¬ PairedBad (pipePre clock) (Fintype.card I) x.1 :=
    fun h => hp (Or.inl h)
  have ht : (successorColumns (pipePost clock) x.1).card ≤ terminalBudget c d :=
    Nat.le_of_not_gt fun h => hx (Or.inr h)
  have hg (j : Bool) (l : Label) :=
    ownedSelectedFamily_response (pipePre clock) j (M j) (hM j) (w₀ j) (e j) (z j)
      (bX j) (bZ j) (he j) (hz j) (h₀X j) (h₀Z j) (polynomialLabelKet α hα deg)
      (h₀C j) (h₀F j) hpre l
  have heq (j l : Label) :
      successorDrawOutput i c d (P j l) (fun _ => n false) (fun _ => n true)
        (applyLocalPair (m false j) (m true l) v) =
      jointPair (applyLocalPair (m false j) (m true l) v)
        (applyLocalPair (m false j) (m true l) v) • ρ := by
    exact ownedSuccessorTerminal_sum_eq i c d (P j l) clock N hN w₁ uX uZ α hα deg
      h₁X h₁Z h₁C h₁F hn hall ψ hψ
      (pairedSpan_of_ownedResponses α hα deg (hg false j) (hg true l) ψ)
      (hP j l) hp hc hd ht
  change (∑ j, ∑ l, successorDrawOutput i c d (P j l) (fun _ => n false) (fun _ => n true)
    (applyLocalPair (m false j) (m true l) v)) = ρ
  simp only [heq, ← sum_smul]
  rw [sum_localPair_jointPair (m false) (m true)
    (ownedSelectedFamily_complete (M false) (w₀ false) (e false) (z false) (bX false) (bZ false) x)
    (ownedSelectedFamily_complete (M true) (w₀ true) (e true) (z true) (bX true) (bZ true) x),
    hψ, one_smul]

variable [Fintype A] [Fintype Ω]

/-- Retain every original draw, even those failing the endpoint
test. A per-good-draw certificate can be discharged by
`ownedPipelineDraw_eq_ideal` with the actual code and report maps. -/
theorem ownedPipeline_traceNorm_le_native_headroom {n : ℕ}
    (law : FTQCLean.FaultRecordLaw A Ω) (i : Fin n ≃ R × W) (c d : TerminalBlock I p)
    (clock : Clock ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (w₀ w₁ : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (P : Draw → Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (v ψ : R × W → ℂ) (hv : jointPair v v = 1) (hψ : jointPair ψ ψ = 1)
    (hgood : ∀ x : Draw, ¬ TerminalPipeBad clock c d x.1 →
      ownedPipelineDraw i c d M N w₀ w₁ e z bX bZ uX uZ x (P x) v = idealOutput (ψ ∘ i))
    {m : ℕ} (hm : PipeHeadroom b s m) (ht : m ≤ terminalBudget c d)
    (η : ℝ) (hr : ∀ u, law.rates u ≤ η) :
    traceNorm ((∑ x : Draw, (law.pairWeight x : ℂ) •
        ownedPipelineDraw i c d M N w₀ w₁ e z bX bZ uX uZ x (P x) v) -
      idealOutput (ψ ∘ i)) ≤ 2 * ((Nat.choose (Fintype.card A) (m + 1) : ℝ) * η ^ (m + 1)) := by
  classical
  let ok (f : Finset A) (_ : Ω) := ¬ TerminalPipeBad clock c d f
  let pass := (univ : Finset Draw).filter fun x => ok x.1 x.2
  let G (x : Draw) := (law.pairWeight x : ℂ) •
    ownedPipelineDraw i c d M N w₀ w₁ e z bX bZ uX uZ x (P x) v
  have hbound : traceNorm ((∑ x, G x) - idealOutput (ψ ∘ i)) ≤
      2 * law.jointEventMass (fun f _ => ¬ ¬ TerminalPipeBad clock c d f) := by
    rw [← law.one_sub_pairWeight ok]
    refine recoveryTraceNorm_of_goodEvent univ pass (filter_subset _ _) G ?_
      (idealOutput (ψ ∘ i)) (posSemidef_vecMulVec_self_star (ψ ∘ i))
      ((idealOutput_trace i ψ).trans hψ) ?_ _ ?_
    · intro x _
      exact (ownedPipelineDraw_posSemidef i c d M N w₀ w₁ e z bX bZ uX uZ x (P x) v).smul
        (α := ℝ) (law.pairWeight_nonneg x)
    · simp only [G, trace_sum, trace_smul, ownedPipelineDraw_trace, hv, smul_eq_mul, mul_one]
      rw [← Complex.ofReal_sum, law.sum_pairWeight, Complex.ofReal_one]
    · rw [Complex.ofReal_sum, sum_smul]
      apply sum_congr rfl
      intro x hx
      exact congrArg ((law.pairWeight x : ℂ) • ·) (hgood x (mem_filter.mp hx).2)
  simp only [not_not] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (terminalPipeBadMass_le law clock c d hm ht η hr) (by norm_num))

set_option maxHeartbeats 1800000 in
-- Both realized recovery rounds and all the native labels elaborate together.
/-- The end-to-end physical bound, with the clean terminal operation,
has no abstract good-draw premise. The code-distance, Fourier-frame
and schedule tests below supply that certificate. -/
theorem ownedPipeline_physical_traceNorm_le {n : ℕ}
    (law : FTQCLean.FaultRecordLaw A Ω) (i : Fin n ≃ R × W) (c d : TerminalBlock I p)
    (clock : Clock ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : ∀ j, (M j).MatchesDraw b (incomingEmbedding (pipePre clock)) j)
    (hN : ∀ j, (N j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (w₀ w₁ : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (he : ∀ j, wordSupport (e j) ⊆ (b j).ditInput)
    (hz : ∀ j, wordSupport (z j) ⊆ (b j).phaseInput)
    (α : U) (hα : ∀ j, α j ≠ 0) (deg : ℕ)
    (h₀X : ∀ j, ((2 * (b j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).ditCode : Set U))
    (h₀Z : ∀ j, ((2 * (b j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).phaseCode : Set U))
    (h₁X : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (h₁Z : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (h₀C : ∀ j (y : ZMod p × U), polynomialLabelKet α hα deg y.1 y.2 ≠ 0 →
      y.2 ∈ (b j).ditCode)
    (h₀F : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (w₀ j)).op
        (fun a => polynomialLabelKet α hα deg a.1 a.2) y ≠ 0 → y.2 ∈ (b j).phaseCode)
    (h₁C : ∀ j (y : ZMod p × U), polynomialLabelKet α hα deg y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (h₁F : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (w₁ j)).op
        (fun a => polynomialLabelKet α hα deg a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : pre.Nodup) (hall : ∀ u, u ∈ pre)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hψ : jointPair (encodedPair α hα deg ψ) (encodedPair α hα deg ψ) = 1)
    (hc : c.Nominal (polynomialLabelKet α hα deg))
    (hd : d.Nominal (polynomialLabelKet α hα deg))
    (P : Draw → Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (hP : ∀ x j l k, (P x j l).marked k = true ↔ sumEmbedding (pipePre clock) k ∈ x.1)
    {m : ℕ} (hm : PipeHeadroom b s m) (ht : m ≤ terminalBudget c d)
    (η : ℝ) (hr : ∀ u, law.rates u ≤ η) :
    let v := encodedPair α hα deg ψ
    let target := onPair (eval (addressedSUM pre)) v
    traceNorm ((∑ x : Draw, (law.pairWeight x : ℂ) •
        ownedPipelineDraw i c d M N w₀ w₁ e z bX bZ uX uZ x (P x) v) -
      idealOutput (target ∘ i)) ≤
      2 * ((Nat.choose (Fintype.card A) (m + 1) : ℝ) * η ^ (m + 1)) := by
  intro v target
  have htgt : jointPair target target = 1 := by
    dsimp only [target]
    rw [idealSUM_jointPair, hψ]
  apply ownedPipeline_traceNorm_le_native_headroom law i c d clock M N w₀ w₁ e z bX bZ uX uZ P
    v target hψ htgt _ hm ht η hr
  intro x hx
  exact ownedPipelineDraw_eq_ideal i c d clock M N hM hN w₀ w₁ e z bX bZ uX uZ
    he hz α hα deg h₀X h₀Z h₁X h₁Z h₀C h₀F h₁C h₁F hn hall ψ hψ hc hd x hx (P x) (hP x)

end Correctness

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

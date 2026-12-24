/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.LiveRecovery
import FTQCLean.FT.AharonovBenOr.Gadget.Native.CleanDecoder

/-!
# Witnesses for a live recovery observed by the decoder

Physical witnesses for a noisy SUM and for the recovery that follows it, seen through the clean
decoder.
-/

open Matrix Finset
open scoped Matrix BigOperators

/-!
## Observe the live recovery continuation through one fixed native decoder

Complete histories reproduce their input weight. A selected subset is
subnormalized; no outcome is resampled or individually normalized.
-/

namespace FTQCLean.AharonovBenOr.NativeCleanStack

open TwoBlockSumBoundary NativeEncodedCut
open FTQCLean.Location.DecodedCutSpan
open CleanPhaseRange CleanRawSyndromeInstrument CleanReserveOutput
open RepeatedExtraction AddressedFaultSupport QuantumCircuit
open RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations

noncomputable section

section Observation

variable {X E H J : Type} [Fintype X] [Fintype E]

/-- Every retained branch on a common normalized ray contributes its
actual predecoder trace coefficient, even if some histories have zero weight. -/
theorem sum_observed_eq_trace_smul {Y : Type} [Fintype Y]
    (M : (Y → ℂ) →ₗ[ℂ] (X × E → ℂ))
    (hM : ∀ a b, (crossGram (M a) (M b)).trace = (dyad a b).trace)
    (ψ : X → ℂ) (hψ : (dyad ψ ψ).trace = 1)
    (s : Finset H) (u v : H → Y → ℂ)
    (hu : ∀ h ∈ s, M (u h) ∈ ray ψ) (hv : ∀ h ∈ s, M (v h) ∈ ray ψ) :
    (∑ h ∈ s, crossGram (M (u h)) (M (v h))) =
      (∑ h ∈ s, (dyad (u h) (v h)).trace) • dyad ψ ψ := by
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro h hh
  rw [crossGram_of_common_ray ψ hψ _ _ (hu h hh) (hv h hh), hM]

/-- Two complete families can retain different records. They give the
same observed output when their amplitudes lie on the same ray and
their total weight agrees, without matching the individual histories. -/
theorem sum_observed_eq_of_same_weight {Y : Type} [Fintype Y]
    (M : (Y → ℂ) →ₗ[ℂ] (X × E → ℂ))
    (hM : ∀ a b, (crossGram (M a) (M b)).trace = (dyad a b).trace)
    (ψ : X → ℂ) (hψ : (dyad ψ ψ).trace = 1)
    (s : Finset H) (t : Finset J) (u v : H → Y → ℂ) (a b : J → Y → ℂ)
    (hu : ∀ h ∈ s, M (u h) ∈ ray ψ) (hv : ∀ h ∈ s, M (v h) ∈ ray ψ)
    (ha : ∀ j ∈ t, M (a j) ∈ ray ψ) (hb : ∀ j ∈ t, M (b j) ∈ ray ψ)
    (hw : (∑ h ∈ s, (dyad (u h) (v h)).trace) =
      ∑ j ∈ t, (dyad (a j) (b j)).trace) :
    (∑ h ∈ s, crossGram (M (u h)) (M (v h))) =
      ∑ j ∈ t, crossGram (M (a j)) (M (b j)) := by
  rw [sum_observed_eq_trace_smul M hM ψ hψ s u v hu hv,
    sum_observed_eq_trace_smul M hM ψ hψ t a b ha hb, hw]

end Observation

section Continued

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] [Fintype R]

variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "V" => U × (R × U)
local notation "Q" => ZMod p × ZMod p

/-- The order of the two arguments reverses because the matrix dyad is
conjugate-linear in its second argument. -/
theorem trace_dyad_jointPair {Y : Type} [Fintype Y] (u v : R × Y → ℂ) :
    (dyad u v).trace = jointPair v u := by
  simp only [Matrix.trace, Matrix.diag, dyad, Fintype.sum_prod_type, jointPair, slicePair,
    mul_comm]

/-- The physical Gram identity preserves all reference coherences. -/
theorem sum_onPair_trace_dyad {H : Type} [Fintype H]
    (K : H → Matrix W W ℂ) (hK : ∑ h, (K h)ᴴ * K h = 1) (u v : R × W → ℂ) :
    (∑ h, (dyad (onPair (K h) u) (onPair (K h) v)).trace) = (dyad u v).trace := by
  simp only [trace_dyad_jointPair]
  exact sum_onPair_jointPair K hK v u

/-- The native decoder uses the second active cut at output. This
permutation preserves the normalization of the addressed codeword. -/
theorem pairCutKet_true_trace (α : U) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × Q → ℂ) :
    (dyad (pairCutKet true α hα₀ d ψ) (pairCutKet true α hα₀ d ψ)).trace =
      (dyad (encodedPair α hα₀ d ψ) (encodedPair α hα₀ d ψ)).trace := by
  let e : V ≃ R × W := (activeSwap (I := I) (R := R) (p := p)).trans firstCutEquiv
  have he : pairCutKet true α hα₀ d ψ = pullKet e (encodedPair α hα₀ d ψ) := by
    funext x
    exact pairCutKet_eq_addressed true α hα₀ d ψ x
  rw [he, ← pullOperator_dyad, pullOperator_trace]

/-- A unit-trace codeword has a pivot; there is no need to choose one
using a particular logical basis or a nonzero reference component. -/
theorem exists_nonzero_of_trace_dyad {X : Type} [Fintype X] (v : X → ℂ)
    (hv : (dyad v v).trace = 1) : ∃ k, v k ≠ 0 := by
  classical
  by_contra! h
  simp [dyad, Matrix.trace, Matrix.diag, h] at hv

variable {A Ω H T₀ J B F : Type} [DecidableEq A]
  [Fintype H] [Fintype T₀] [Fintype J] [Fintype B] [Fintype F]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {order post : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × B) × (Raw I p × Raw I p)

noncomputable local instance decodedEnv : Fintype Env := inferInstance

noncomputable local instance decodedEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance decodedLabel : Fintype Label := inferInstance

local instance decodedWordHist : Fintype (WordHist I p) :=
  instFintypeProd (α := ((HalfHist I p × Unit) × HalfHist I p)) (β := Unit)

set_option maxHeartbeats 550000 in
-- The dependent native histories and two-block clean cut are elaborated together.
/-- Decode one actual continued SUM and its two owned noisy recoveries.
The marked physical columns and recovery histories come from the same
draw. The output is the ideal encoded SUM dyad with coefficient equal
to the incoming ket's squared mass, not to the mass of one branch. -/
theorem continuedLiveOperator_decoded
    (clock : (PairedClock b order ⊕ PairedClock s post) ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J B)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (hm : Fintype.card I = 3 * d + 1)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα₀ d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα₀ d a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (C : F → Matrix W W ℂ) (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (hpre : ∑ a, (C a)ᴴ * C a = 1)
    (x : Finset A × Ω)
    (hP : ∀ a i, (P a).marked i = true ↔ sumEmbedding (pipePre clock) i ∈ x.1)
    {D : Finset I}
    (hx : ∀ j, (incomingMasks (pipePost clock) j x.1).InputFits
      (D ∪ sumDrawColumns (pipePre clock) x.1) (s j).ditRadius (s j).phaseRadius)
    (v : R × W → ℂ) (ψ : R × Q → ℂ)
    (hψ : (dyad (encodedPair α hα₀ d ψ) (encodedPair α hα₀ d ψ)).trace = 1)
    (hprior : ∀ a, onPair (C a) v ∈ pairSpan D (encodedPair α hα₀ d ψ))
    (checkDit : U →+ S) (checkPhase : U →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (cx cz : ℂ) (j : I) (reserveDit reservePhase : U → ℂ)
    (hvD : ∑ w : U, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : U, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : U, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : U, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set U))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set U))
    (hbudget : let E := successorColumns (pipePost clock) x.1
      E.card ≤ qx ∧ E.card ≤ qz ∧ E.card + qx < DX ∧ E.card + qz < DZ) :
    let N j := ownedSelectedFamily (M j) (weights j) 0 0 (bX j) (bZ j) x
    let ψ' := fun y : R × Q => ψ (y.1, (y.2.1, y.2.2 - y.2.1))
    let out := pairCutKet true α hα₀ d ψ'
    let decode := (pairStack (R := R) α hα hα₀ d checkDit checkPhase
      qx qz cx cz j reserveDit reservePhase).comp firstCut
    (∑ e : Σ a, (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      crossGram (decode (onPair (continuedLiveOperator C P N e.1 e.2) v))
        (decode (onPair (continuedLiveOperator C P N e.1 e.2) v))) =
      (dyad v v).trace • dyad out out := by
  intro N ψ' out decode
  have hout : (dyad out out).trace = 1 := by
    change (dyad (pairCutKet true α hα₀ d ψ') (pairCutKet true α hα₀ d ψ')).trace = 1
    rw [pairCutKet_true_trace, trace_dyad_jointPair,
      ← sum_encodedPair order hn hall α hα₀ d ψ, idealSUM_jointPair,
      ← trace_dyad_jointPair, hψ]
  obtain ⟨k, hk⟩ := exists_nonzero_of_trace_dyad out hout
  let Hist := Σ a, (P a).Outcome × Label × Label × (Env × Env) × (Env × Env)
  let Aop (e : Hist) := continuedLiveOperator C P N e.1 e.2
  have hOp : ∑ e, (Aop e)ᴴ * Aop e = 1 :=
    continuedLiveOperator_complete C P N hpre
      (fun z => ownedSelectedFamily_complete (M z) (weights z) 0 0 (bX z) (bZ z) x)
  obtain ⟨bx, bz, bxx, bzz⟩ := hbudget
  have hRay (e : Hist) (_he : e ∈ (Finset.univ : Finset Hist)) :
      decode (onPair (Aop e) v) ∈ ray out := by
    have hspan : onPair (Aop e) v ∈
        pairSpan (successorColumns (pipePost clock) x.1) (encodedPair α hα₀ d ψ') :=
      continuedLiveOperator_span clock M hM weights bX bZ α hα₀ d hdX hdZ hC hFourier
        hn hall C P x hP hx v ψ hprior e.1 e.2
    dsimp only [decode, out, LinearMap.comp_apply]
    exact pairStack_coherent_ray α hα hα₀ hm checkDit checkPhase hd hz qx qz
      order hn hall cx cz j reserveDit reservePhase hvD hvZ hcD hcZ hDX hDZ
      (successorColumns (pipePost clock) x.1) bx bz bxx bzz ψ' k hk (onPair (Aop e) v) hspan
  have hTrace (u w : R × W → ℂ) :
      (crossGram (decode u) (decode w)).trace = (dyad u w).trace := by
    dsimp only [decode, LinearMap.comp_apply]
    rw [pairStack_trace α hα hα₀ d checkDit checkPhase hd hz qx qz order hn hall
      cx cz j reserveDit reservePhase hvD hvZ hcD hcZ, firstCut_trace]
  change (∑ e : Hist, crossGram (decode (onPair (Aop e) v))
    (decode (onPair (Aop e) v))) = _
  rw [sum_observed_eq_trace_smul decode hTrace out hout Finset.univ
    (fun e => onPair (Aop e) v) (fun e => onPair (Aop e) v) hRay hRay,
    sum_onPair_trace_dyad Aop hOp v v]

end Continued

end

end FTQCLean.AharonovBenOr.NativeCleanStack

/-!
## Physical witnesses for a live SUM observed by the fixed clean decoder

The two successor recoveries use the same physical set of marks.
Their outgoing column union determines one finite correction budget.
-/

namespace FTQCLean.AharonovBenOr

namespace OccurrenceCover

variable {I L A : Type} [DecidableEq I] [DecidableEq A] [Fintype L]

theorem columns_mono_draw (clock : L ↪ A) (foot : L → Finset I)
    {f g : Finset A} (h : f ⊆ g) :
    columns clock foot f ⊆ columns clock foot g := by
  intro i hi
  obtain ⟨l, hl, hf⟩ := (mem_columns clock foot f i).mp hi
  exact (mem_columns clock foot g i).mpr ⟨l, h hl, hf⟩

/-- At singleton spread, every excessive column cover contains a
witness using exactly one original physical location per required
column. No stage or record is counted as a separate sample. -/
theorem exists_column_witness (clock : L ↪ A) (foot : L → Finset I)
    (hfoot : ∀ l, (foot l).card ≤ 1) (f : Finset A) (k : ℕ)
    (hk : k ≤ (columns clock foot f).card) :
    ∃ g ⊆ f, g.card = k ∧ k ≤ (columns clock foot g).card := by
  classical
  obtain ⟨sites, hsites, hcard⟩ := Finset.exists_subset_card_eq hk
  have hw (i : sites) : ∃ l, clock l ∈ f ∧ i.val ∈ foot l :=
    (mem_columns clock foot f i.val).mp (hsites i.property)
  let pick (i : sites) := (hw i).choose
  let g := sites.attach.image (fun i => clock (pick i))
  have hg : g ⊆ f := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact (hw i).choose_spec.1
  have hin : sites ⊆ columns clock foot g := by
    intro i hi
    let j : sites := ⟨i, hi⟩
    exact (mem_columns clock foot g i).mpr ⟨pick j,
      mem_image.mpr ⟨j, mem_attach _ _, rfl⟩, (hw j).choose_spec.2⟩
  have hlo : k ≤ (columns clock foot g).card := hcard ▸ card_le_card hin
  have hhi : g.card ≤ k := by
    calc
      g.card ≤ sites.attach.card := card_image_le
      _ = k := by rw [card_attach, hcard]
  have hc : (columns clock foot g).card ≤ g.card := by
    simpa only [one_mul] using card_columns_le clock foot g 1 hfoot
  exact ⟨g, hg, le_antisymm hhi (hlo.trans hc), hlo⟩

end OccurrenceCover

namespace TwoBlockSumBoundary

open RepeatedExtraction RecoveryFaultSets

noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I]
  {p : ℕ} [Fact p.Prime] {s b : Bool → OwnedRecovery.NativeSchedule I p}
  {pre post : List I}

local notation "Clock" => (PairedClock b pre ⊕ PairedClock s post)

/-- Only output recovery occurrences can leave errors at the live
cut. The later SUM of this clock has not yet been applied. -/
def successorFoot (clock : PairedClock s post ↪ A) : PairedClock s post → Finset I
  | .inl k => ((pairedIncoming clock).footprint k.1 k.2).terminal
  | .inr _ => ∅

theorem successorFoot_card_le_one (clock : PairedClock s post ↪ A)
    (l : PairedClock s post) : (successorFoot clock l).card ≤ 1 := by
  rcases l with ⟨j, l⟩ | l
  · exact nativeSchedule_terminal_card_le_one (s j) l
  · simp [successorFoot]

variable [DecidableEq A]

/-- Every residual column is charged against the original clock once,
even if both noisy recoveries leave a Pauli on that column. -/
theorem successorColumns_eq_cover (clock : PairedClock s post ↪ A) (f : Finset A) :
    successorColumns clock f = OccurrenceCover.columns clock (successorFoot clock) f := by
  simp only [successorColumns, incomingMasks, RecoveryMasks.terminal_ofOccurrences]
  ext i
  simp only [mem_union, mem_biUnion, OwnedRecovery.mem_draw, OccurrenceCover.mem_columns]
  constructor
  · rintro (⟨u, h, hi⟩ | ⟨u, h, hi⟩)
    · exact ⟨.inl ⟨false, u⟩, h, hi⟩
    · exact ⟨.inl ⟨true, u⟩, h, hi⟩
  · rintro ⟨(⟨j, u⟩ | u), h, hi⟩
    · cases j
      · exact Or.inl ⟨u, h, hi⟩
      · exact Or.inr ⟨u, h, hi⟩
    · simp [successorFoot] at hi

theorem successorColumns_card_le_draw (clock : PairedClock s post ↪ A) (f : Finset A) :
    (successorColumns clock f).card ≤ f.card := by
  rw [successorColumns_eq_cover]
  simpa only [one_mul] using OccurrenceCover.card_columns_le clock (successorFoot clock) f 1
    (successorFoot_card_le_one clock)

theorem successorColumns_mono_draw (clock : PairedClock s post ↪ A)
    {f g : Finset A} (h : f ⊆ g) : successorColumns clock f ⊆ successorColumns clock g := by
  rw [successorColumns_eq_cover, successorColumns_eq_cover]
  exact OccurrenceCover.columns_mono_draw clock (successorFoot clock) h

/-- No padded witness is required for a late-column failure: extract
an exact subset of the shared physical draw. -/
theorem successorColumns_overflow_iff (clock : PairedClock s post ↪ A)
    (f : Finset A) (m : ℕ) :
    m < (successorColumns clock f).card ↔
      ∃ g ⊆ f, g.card = m + 1 ∧ m < (successorColumns clock g).card := by
  constructor
  · intro hm
    rw [successorColumns_eq_cover] at hm
    obtain ⟨g, hgf, hg, hl⟩ := OccurrenceCover.exists_column_witness clock
      (successorFoot clock) (successorFoot_card_le_one clock) f (m + 1) hm
    rw [← successorColumns_eq_cover] at hl
    exact ⟨g, hgf, hg, hl⟩
  · rintro ⟨g, hgf, _, hg⟩
    exact hg.trans_le (card_le_card (successorColumns_mono_draw clock hgf))

/-- The late-cut witness family requires checking only sets of one
fixed size; records, earlier clocks and repeated columns add no
multiplicity to this family. -/
noncomputable def successorWitnesses [Fintype A] (clock : PairedClock s post ↪ A) (m : ℕ) :
    Finset (Finset A) :=
  Finset.univ.powersetCard (m + 1) |>.filter fun f => m < (successorColumns clock f).card

theorem mem_successorWitnesses [Fintype A] (clock : PairedClock s post ↪ A)
    (m : ℕ) (g : Finset A) :
    g ∈ successorWitnesses clock m ↔
      g.card = m + 1 ∧ m < (successorColumns clock g).card := by
  simp [successorWitnesses]

theorem successorColumns_overflow_iff_mem_witness [Fintype A]
    (clock : PairedClock s post ↪ A) (f : Finset A) (m : ℕ) :
    m < (successorColumns clock f).card ↔
      ∃ g ∈ successorWitnesses clock m, g ⊆ f := by
  rw [successorColumns_overflow_iff]
  constructor
  · rintro ⟨g, hg, hc⟩
    exact ⟨g, (mem_successorWitnesses clock m g).mpr hc, hg⟩
  · rintro ⟨g, hc, hg⟩
    exact ⟨g, hg, (mem_successorWitnesses clock m g).mp hc⟩

/-- Absence of witnesses is stable under dropping physical marks. -/
theorem successor_safe_of_no_witness [Fintype A] (clock : PairedClock s post ↪ A)
    {f g : Finset A} {m : ℕ} (hgf : g ⊆ f)
    (h : ∀ w ∈ successorWitnesses clock m, ¬ w ⊆ f) :
    (successorColumns clock g).card ≤ m := by
  apply le_of_not_gt
  intro hg
  obtain ⟨w, hw, hwg⟩ := (successorColumns_overflow_iff_mem_witness clock g m).mp hg
  exact h w hw (hwg.trans hgf)

/-- The selected native block's input radius applies to any tighter
incoming residual subset, while still charging the actual SUM columns. -/
theorem pipeGood_inputFits_of_subset (clock : Clock ↪ A) {f : Finset A} {D : Finset I}
    (hD : D ⊆ (incomingMasks (pipePre clock) false f).terminal ∪
      (incomingMasks (pipePre clock) true f).terminal)
    (hg : ¬ PipeBad clock f) (j : Bool) :
    (incomingMasks (pipePost clock) j f).InputFits (D ∪ sumDrawColumns (pipePre clock) f)
      (s j).ditRadius (s j).phaseRadius :=
  (pipeGood_inputFits clock hg j).of_subset
    (union_subset_union hD Subset.rfl) Subset.rfl Subset.rfl

/-- Join the early physical pipe witnesses with the late-column
witnesses. The union is of location sets, not record-indexed events. -/
noncomputable def liveCutWitnesses [Fintype A] (clock : Clock ↪ A) (m : ℕ) :
    Finset (Finset A) :=
  pipeWitnesses clock ∪ successorWitnesses (pipePost clock) m

/-- The witness-free condition is precisely the conjunction of passing
the pipe and staying within the outgoing column count. -/
theorem liveCutGood_iff [Fintype A] (clock : Clock ↪ A) (f : Finset A) (m : ℕ) :
    (¬ PipeBad clock f ∧ (successorColumns (pipePost clock) f).card ≤ m) ↔
      ∀ w ∈ liveCutWitnesses clock m, ¬ w ⊆ f := by
  constructor
  · rintro ⟨hp, hl⟩ w hw hsub
    rcases mem_union.mp hw with hw | hw
    · exact hp ((pipeBad_iff_witness clock f).mpr ⟨w, hw, hsub⟩)
    · exact (not_lt_of_ge hl)
        ((successorColumns_overflow_iff_mem_witness (pipePost clock) f m).mpr ⟨w, hw, hsub⟩)
  · intro hn
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨w, hw, hsub⟩ := (pipeBad_iff_witness clock f).mp hp
      exact hn w (mem_union_left _ hw) hsub
    · exact successor_safe_of_no_witness (pipePost clock) Subset.rfl
        (fun w hw => hn w (mem_union_right _ hw))

/-- The same outer draw certifies all native hybrids whose retained
marks are a subset, without any independence of stages. -/
theorem liveCutGood_of_subdraw [Fintype A] (clock : Clock ↪ A) {m : ℕ}
    {f g : Finset A} (hgf : g ⊆ f)
    (hn : ∀ w ∈ liveCutWitnesses clock m, ¬ w ⊆ f) :
    ¬ PipeBad clock g ∧ (successorColumns (pipePost clock) g).card ≤ m :=
  (liveCutGood_iff clock g m).mpr (fun w hw hwg => hn w hw (hwg.trans hgf))

/-- A cardinal cutoff is a sufficient certificate, not the definition
of goodness. A larger draw may still avoid every physical witness. -/
theorem liveCut_witnessFree_of_card_le [Fintype A] (clock : Clock ↪ A) {m : ℕ}
    (hhead : PipeHeadroom b s m) {f : Finset A} (hf : f.card ≤ m) :
    ∀ w ∈ liveCutWitnesses clock m, ¬ w ⊆ f :=
  (liveCutGood_iff clock f m).mp ⟨not_pipeBad_of_card_le clock hhead hf,
    (successorColumns_card_le_draw (pipePost clock) f).trans hf⟩

/-- For positive stochastic records, the joint early-or-late failure
event is bounded by the budget of this one physical witness family.
This is not a bound for signed Kraus differences. -/
theorem liveCutBadMass_le [Fintype A] {O : Type} [Fintype O]
    (a : FTQCLean.FaultRecordLaw A O) (clock : Clock ↪ A) (m : ℕ) :
    a.jointEventMass (fun f _ => PipeBad clock f ∨
      m < (successorColumns (pipePost clock) f).card) ≤ a.budget (liveCutWitnesses clock m) := by
  classical
  refine (a.jointEventMass_le_marginal _
    (fun f => PipeBad clock f ∨ m < (successorColumns (pipePost clock) f).card)
    (fun _ _ _ h => h)).trans ?_
  apply a.stochastic.sum_le_sum_of_exists_subset
  intro f h
  rcases h with hp | hl
  · obtain ⟨w, hw, hsub⟩ := (pipeBad_iff_witness clock f).mp hp
    exact ⟨w, mem_union_left _ hw, hsub⟩
  · obtain ⟨w, hw, hsub⟩ :=
      (successorColumns_overflow_iff_mem_witness (pipePost clock) f m).mp hl
    exact ⟨w, mem_union_right _ hw, hsub⟩

end

end TwoBlockSumBoundary

namespace NativeCleanStack

/-- Strict distance headroom for the same fixed decoder on all
chronological hybrids below the physical occurrence cutoff. -/
structure CutHeadroom (m qx qz DX DZ : ℕ) : Prop where
  dit : m ≤ qx
  phase : m ≤ qz
  ditStrict : m + qx < DX
  phaseStrict : m + qz < DZ

theorem CutHeadroom.of_le {n m qx qz DX DZ : ℕ}
    (h : CutHeadroom m qx qz DX DZ) (hn : n ≤ m) : CutHeadroom n qx qz DX DZ :=
  ⟨hn.trans h.dit, hn.trans h.phase,
    (Nat.add_le_add_right hn _).trans_lt h.ditStrict,
    (Nat.add_le_add_right hn _).trans_lt h.phaseStrict⟩

/-- For numerical Reed--Solomon distance bounds $2d+1,d+1$,
the phase radius limits this sufficient joint-column certificate.
This does not assert that a particular error above it fails. -/
theorem CutHeadroom.polynomial (d : ℕ) :
    CutHeadroom (d / 2) d (d / 2) (2 * d + 1) (d + 1) := by
  constructor <;> omega

theorem exists_polynomial_cutHeadroom_iff (d m : ℕ) :
    (∃ qx qz, CutHeadroom m qx qz (2 * d + 1) (d + 1)) ↔ m ≤ d / 2 := by
  constructor
  · rintro ⟨qx, qz, h⟩
    have := h.phase
    have := h.phaseStrict
    omega
  · intro hm
    exact ⟨d, d / 2, (CutHeadroom.polynomial d).of_le hm⟩

open TwoBlockSumBoundary NativeEncodedCut
open CleanPhaseRange CleanRawSyndromeInstrument CleanReserveOutput
open RepeatedExtraction AddressedFaultSupport QuantumCircuit
open RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations

noncomputable section

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] [Fintype R]

variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => ZMod p × ZMod p

variable {A Ω H T₀ J B F : Type} [DecidableEq A] [Fintype A]
  [Fintype H] [Fintype T₀] [Fintype J] [Fintype B] [Fintype F]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {order post : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × B) × (Raw I p × Raw I p)

noncomputable local instance liveWitnessEnv : Fintype Env := inferInstance

noncomputable local instance liveWitnessEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance liveWitnessLabel : Fintype Label := inferInstance

local instance liveWitnessWordHist : Fintype (WordHist I p) :=
  instFintypeProd (α := ((HalfHist I p × Unit) × HalfHist I p)) (β := Unit)

set_option maxHeartbeats 700000 in
-- The dependent physical histories must align with the fixed two-block observation.
/-- A hybrid whose matched native marks are a subdraw of one
witness-free set has the same ideal encoded SUM observation. Neither the
input-fits condition nor the output correction radius is assumed for
the subdraw. The incoming physical span and actual matching premises
are still required. -/
theorem continuedLiveOperator_decoded_of_subdraw
    (clock : (PairedClock b order ⊕ PairedClock s post) ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J B)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (hm : Fintype.card I = 3 * d + 1)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα₀ d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα₀ d a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (C : F → Matrix W W ℂ) (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (hpre : ∑ a, (C a)ᴴ * C a = 1)
    (x : Finset A × Ω)
    (hP : ∀ a i, (P a).marked i = true ↔ sumEmbedding (pipePre clock) i ∈ x.1)
    {D : Finset I}
    (hD : D ⊆ (incomingMasks (pipePre clock) false x.1).terminal ∪
      (incomingMasks (pipePre clock) true x.1).terminal)
    {f : Finset A} {m : ℕ} (hsub : x.1 ⊆ f)
    (hfree : ∀ w ∈ liveCutWitnesses clock m, ¬ w ⊆ f)
    (v : R × W → ℂ) (ψ : R × Q → ℂ)
    (hψ : (dyad (encodedPair α hα₀ d ψ) (encodedPair α hα₀ d ψ)).trace = 1)
    (hprior : ∀ a, onPair (C a) v ∈ pairSpan D (encodedPair α hα₀ d ψ))
    (checkDit : U →+ S) (checkPhase : U →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (cx cz : ℂ) (j : I) (reserveDit reservePhase : U → ℂ)
    (hvD : ∑ w : U, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : U, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : U, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : U, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set U))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set U))
    (hcut : CutHeadroom m qx qz DX DZ) :
    let N j := ownedSelectedFamily (M j) (weights j) 0 0 (bX j) (bZ j) x
    let ψ' := fun y : R × Q => ψ (y.1, (y.2.1, y.2.2 - y.2.1))
    let out := pairCutKet true α hα₀ d ψ'
    let decode := (pairStack (R := R) α hα hα₀ d checkDit checkPhase
      qx qz cx cz j reserveDit reservePhase).comp firstCut
    (∑ e : Σ a, (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      crossGram (decode (onPair (continuedLiveOperator C P N e.1 e.2) v))
        (decode (onPair (continuedLiveOperator C P N e.1 e.2) v))) =
      (dyad v v).trace • dyad out out := by
  obtain ⟨hgood, hl⟩ := liveCutGood_of_subdraw clock hsub hfree
  have hfit := pipeGood_inputFits_of_subset clock hD hgood
  have hb := hcut.of_le hl
  exact continuedLiveOperator_decoded clock M hM weights bX bZ α hα hα₀ d hm hdX hdZ hC
    hFourier hn hall C P hpre x hP hfit v ψ hψ hprior checkDit checkPhase hd hz qx qz
    cx cz j reserveDit reservePhase hvD hvZ hcD hcZ hDX hDZ
    ⟨hb.dit, hb.phase, hb.ditStrict, hb.phaseStrict⟩

end

end NativeCleanStack

end FTQCLean.AharonovBenOr

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMAddressEval

/-!
# Physical column witnesses for two recorded SUMs

A witness charges only columns outside the admitted incoming support.
Two marked occurrences in the same column give one new column, even
if the occurrences belong to different stages of the feedback plan.
-/

open Matrix Finset
open scoped Matrix BigOperators
namespace FTQCLean.SignedExpansion

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The compiler does not introduce terms below the smallest witness
order, even when different witness unions coalesce. -/
theorem witnessCoefficients_eq_zero_of_card_lt (ws : List (Finset X)) (k : ℕ)
    (hw : ∀ w ∈ ws, k ≤ w.card) (A : Finset X) (hA : A.card < k) :
    witnessCoefficients ws A = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hcard := hw w (by simp)
    have hne : A ≠ w := by
      intro h
      subst w
      exact (not_le_of_gt hA) hcard
    have hnone (B : Finset X) : B ∪ w ≠ A := by
      intro h
      have hs : w ⊆ A := h ▸ subset_union_right
      exact (not_le_of_gt hA) (hcard.trans (card_le_card hs))
    rw [witnessCoefficients, addWitness, ih (fun B hB => hw B (List.mem_cons_of_mem _ hB))]
    simp [hne, hnone]

end FTQCLean.SignedExpansion

namespace FTQCLean.AharonovBenOr

open SignedExpansion

namespace OccurrenceCover

variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

/-- Every witness has the exact overflow cardinality. Footprints may
be empty, for example when a slot is unmarked or already covered. -/
noncomputable def slotWitnesses (foot : X → Finset I) (k : ℕ) : List (Finset X) :=
  (((univ : Finset X).powersetCard k).filter fun w =>
    k ≤ (columns (Function.Embedding.refl X) foot w).card).toList

@[simp] theorem mem_slotWitnesses (foot : X → Finset I) (k : ℕ) (w : Finset X) :
    w ∈ slotWitnesses foot k ↔
      w.card = k ∧ k ≤ (columns (Function.Embedding.refl X) foot w).card := by
  simp [slotWitnesses]

theorem empty_not_mem_slotWitnesses (foot : X → Finset I) {k : ℕ} (hk : 0 < k) :
    ∅ ∉ slotWitnesses foot k := by
  intro he
  exact hk.ne' (mem_slotWitnesses _ _ _ |>.mp he).1.symm

/-- For at-most-singleton footprints the witness family is exact,
not just a sufficient condition for staying within budget. -/
theorem witnessFree_slotWitnesses_iff (foot : X → Finset I)
    (hfoot : ∀ i, (foot i).card ≤ 1) (k : ℕ) (G : Finset X) :
    G ∈ witnessFree (slotWitnesses foot k) ↔
      (columns (Function.Embedding.refl X) foot G).card < k := by
  rw [mem_witnessFree]
  constructor
  · intro hn
    by_contra! h
    obtain ⟨w, hw, hc, hcov⟩ :=
      exists_column_witness (Function.Embedding.refl X) foot hfoot G k h
    exact hn ⟨w, (mem_slotWitnesses _ _ _).mpr ⟨hc, hcov⟩, hw⟩
  · rintro h ⟨w, hw, hs⟩
    exact (not_le_of_gt h) (((mem_slotWitnesses _ _ _).mp hw).2.trans
      (card_le_card (columns_mono_draw (Function.Embedding.refl X) foot hs)))

end OccurrenceCover
end FTQCLean.AharonovBenOr

namespace FTQCLean.AharonovBenOr.NativeFlaggedSUM.FeedbackPlan

open TwoBlockSumBoundary AddressedFaultSupport
open RecoveryFaultSets SignedExpansion

noncomputable section

variable {I P : Type} [Fintype I] [DecidableEq I] [DecidableEq P]
  {p : ℕ} [Fact p.Prime] {order₀ order₁ : List I}
  {s₀ s₁ : Bool → OwnedRecovery.NativeSchedule I p}

local notation "Clock" => (SUMClock I p order₀ ⊕ SUMClock I p order₁)
local notation "ord" => (twoListOrder (p := p) (order₀ := order₀) (order₁ := order₁))
local notation "Slot" => (Fin (List.length (addressedSUM (p := p) order₀) +
  List.length (addressedSUM (p := p) order₁)))

variable (c₀ : PairedClock s₀ order₀ ↪ P) (c₁ : PairedClock s₁ order₁ ↪ P)
  (hd : Disjoint (univ.map (sumEmbedding c₀)) (univ.map (sumEmbedding c₁)))

/-- The conservative footprints come from the actual addressed ports
of the native gates. No measured outcome or Kraus label defines them. -/
def twoSUMFoot : Clock → Finset I
  | .inl i => (addressedSUM (p := p) order₀)[i].ports.image Prod.snd
  | .inr i => (addressedSUM (p := p) order₁)[i].ports.image Prod.snd

theorem twoSUMFoot_card (i : Clock) :
    (twoSUMFoot i).card = 1 := by
  rcases i with i | i
  · obtain ⟨h, hp⟩ := addressedSUM_portColumn (p := p) order₀ i.val i.isLt
    change ((addressedSUM (p := p) order₀)[i.val].ports.image Prod.snd).card = 1
    rw [hp, card_singleton]
  · obtain ⟨h, hp⟩ := addressedSUM_portColumn (p := p) order₁ i.val i.isLt
    change ((addressedSUM (p := p) order₁)[i.val].ports.image Prod.snd).card = 1
    rw [hp, card_singleton]

/-- A scheduled slot contributes strictly new columns only when its
original physical ID is marked. -/
def twoSUMFreshFoot (f : Finset P) (D : Finset I) (i : Slot) : Finset I :=
  if twoListLedger c₀ c₁ hd (ord i) ∈ f then twoSUMFoot (ord i) \ D else ∅

theorem twoSUMFreshFoot_card_le (f : Finset P) (D : Finset I) (i : Slot) :
    (twoSUMFreshFoot c₀ c₁ hd f D i).card ≤ 1 := by
  by_cases h : twoListLedger c₀ c₁ hd (ord i) ∈ f
  · rw [twoSUMFreshFoot, ite_eq_left h, ← twoSUMFoot_card (ord i)]
    exact card_le_card sdiff_subset
  · simp [twoSUMFreshFoot, h]

theorem selectedPhysical_iff (f : Finset P) (G : Finset Slot) (j : Clock) :
    twoListLedger c₀ c₁ hd j ∈ physicalSubdraw c₀ c₁ hd ord f G ↔
      ∃ i ∈ G, twoListLedger c₀ c₁ hd (ord i) ∈ f ∧ ord i = j := by
  simp only [physicalSubdraw, mem_inter, mem_map, Function.Embedding.trans_apply,
    (twoListLedger c₀ c₁ hd).injective.eq_iff]
  constructor
  · rintro ⟨hf, i, hi, rfl⟩
    exact ⟨i, hi, hf, rfl⟩
  · rintro ⟨i, hi, hf, rfl⟩
    exact ⟨hf, i, hi, rfl⟩

theorem mem_twoSUM_cover (sub : Finset P) (x : I) :
    x ∈ sumDrawColumns c₀ sub ∪ sumDrawColumns c₁ sub ↔
      ∃ j : Clock, twoListLedger c₀ c₁ hd j ∈ sub ∧ x ∈ twoSUMFoot j := by
  simp only [sumDrawColumns, mem_union, mem_biUnion, mem_sumDraw]
  constructor
  · rintro (⟨j, hj, hx⟩ | ⟨j, hj, hx⟩)
    · exact ⟨.inl j, hj, hx⟩
    · exact ⟨.inr j, hj, hx⟩
  · rintro ⟨(j | j), hj, hx⟩
    · exact Or.inl ⟨j, hj, hx⟩
    · exact Or.inr ⟨j, hj, hx⟩

theorem twoSUM_freshColumns (f : Finset P) (D : Finset I) (G : Finset Slot) :
    OccurrenceCover.columns (Function.Embedding.refl Slot) (twoSUMFreshFoot c₀ c₁ hd f D) G =
      (sumDrawColumns c₀ (physicalSubdraw c₀ c₁ hd ord f G) ∪
        sumDrawColumns c₁ (physicalSubdraw c₀ c₁ hd ord f G)) \ D := by
  ext x
  simp only [OccurrenceCover.mem_columns, mem_sdiff,
    mem_twoSUM_cover c₀ c₁ hd]
  constructor
  · rintro ⟨i, hi, hx⟩
    by_cases h : twoListLedger c₀ c₁ hd (ord i) ∈ f
    · have hcol : x ∈ twoSUMFoot (ord i) ∧ x ∉ D := by
        simpa [twoSUMFreshFoot, h] using hx
      exact ⟨⟨ord i, (selectedPhysical_iff c₀ c₁ hd f G _).mpr ⟨i, hi, h, rfl⟩,
        hcol.1⟩, hcol.2⟩
    · simp [twoSUMFreshFoot, h] at hx
  · rintro ⟨⟨j, hj, hx⟩, hD⟩
    obtain ⟨i, hi, hm, rfl⟩ := (selectedPhysical_iff c₀ c₁ hd f G _).mp hj
    exact ⟨i, hi, by simp [twoSUMFreshFoot, hm, hx, hD]⟩

/-- This witness list charges the exact remaining capacity, including
the possibility that the incoming support already fills it. -/
def twoSUMWitnesses (f : Finset P) (D : Finset I) (m : ℕ) : List (Finset Slot) :=
  OccurrenceCover.slotWitnesses (twoSUMFreshFoot c₀ c₁ hd f D) (m - D.card + 1)

theorem twoSUMWitnesses_nonempty (f : Finset P) (D : Finset I) (m : ℕ) :
    ∅ ∉ twoSUMWitnesses c₀ c₁ hd f D m :=
  OccurrenceCover.empty_not_mem_slotWitnesses _ (Nat.zero_lt_succ _)

/-- The native bound has no coefficient below the available headroom
plus one, including when a column appears in both SUMs. -/
theorem twoSUM_coefficients_low_order (f : Finset P) (D : Finset I) (m : ℕ)
    (A : Finset Slot) (hA : A.card ≤ m - D.card) :
    witnessCoefficients (twoSUMWitnesses c₀ c₁ hd f D m) A = 0 := by
  apply witnessCoefficients_eq_zero_of_card_lt _ (m - D.card + 1) _ A (Nat.lt_succ_of_le hA)
  intro w hw
  change w ∈ OccurrenceCover.slotWitnesses (twoSUMFreshFoot c₀ c₁ hd f D)
    (m - D.card + 1) at hw
  exact ((OccurrenceCover.mem_slotWitnesses _ _ _).mp hw).1.ge

theorem twoSUM_witnessFree_iff (f : Finset P) (D : Finset I) (m : ℕ)
    (hD : D.card ≤ m) (G : Finset Slot) :
    let sub := physicalSubdraw c₀ c₁ hd ord f G
    G ∈ witnessFree (twoSUMWitnesses c₀ c₁ hd f D m) ↔
      ((D ∪ sumDrawColumns c₀ sub) ∪ sumDrawColumns c₁ sub).card ≤ m := by
  dsimp only
  rw [twoSUMWitnesses,
    OccurrenceCover.witnessFree_slotWitnesses_iff _ (twoSUMFreshFoot_card_le c₀ c₁ hd f D),
    twoSUM_freshColumns]
  let A := sumDrawColumns c₀ (physicalSubdraw c₀ c₁ hd ord f G)
  let B := sumDrawColumns c₁ (physicalSubdraw c₀ c₁ hd ord f G)
  change ((A ∪ B) \ D).card < m - D.card + 1 ↔ ((D ∪ A) ∪ B).card ≤ m
  have hc : ((A ∪ B) \ D).card + D.card = ((D ∪ A) ∪ B).card := by
    rw [card_sdiff_add_card]
    ac_rfl
  omega

open NativeCleanStack NativeEncodedCut CleanPhaseRange CleanRawSyndromeInstrument
open HermitianRecordChronology RecordChronology KrausRecordTraceNorm
open NativeSUMRawAlphabet NativeSUMSignedCut FTQCLean.Location.DecodedCutSpan QuantumCircuit

local notation "U" => RepeatedExtraction.Word I p

omit [DecidableEq I] in
/-- The two numerical distances come from the actual Reed--Solomon
codes used by the fixed decoder. -/
theorem polynomial_twoSUM_distances (α : U) (hα : Function.Injective α)
    (d : ℕ) (hnI : Fintype.card I = 3 * d + 1) :
    ClassicalCode.minDist (reedSolomon α (d + 1) : Set U) = ((2 * d + 1 : ℕ) : ℕ∞) ∧
    ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set U) = ((d + 1 : ℕ) : ℕ∞) := by
  have distance (k x : ℕ) (hk₁ : 1 ≤ k) (hk : k ≤ Fintype.card I)
      (hx : x + k = Fintype.card I + 1) :
      ClassicalCode.minDist (reedSolomon α k : Set U) = (x : ℕ∞) := by
    apply ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top k)
    change ClassicalCode.minDist (reedSolomon α k : Set U) + (k : ℕ∞) = (x : ℕ∞) + k
    rw [minDist_reedSolomon hα hk₁ hk]
    exact_mod_cast hx.symm
  exact ⟨distance (d + 1) (2 * d + 1) (by omega) (by omega) (by omega),
    distance (2 * d + 1) (d + 1) (by omega) (by omega) (by omega)⟩

variable {R : Type} [Fintype R]
local notation "Out" => U × (R × U)
local notation "Q" => ZMod p × ZMod p

/-- An ideal SUM preserves the incoming norm, including the reference.
The proof uses the real addressed circuit, not an assumption about the
normalization of each logical branch. -/
theorem sumLabels_trace (order : List I) (hn : order.Nodup) (ha : ∀ i, i ∈ order)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × Q → ℂ) :
    (dyad (encodedPair α hα d (sumLabels ψ)) (encodedPair α hα d (sumLabels ψ))).trace =
      (dyad (encodedPair α hα d ψ) (encodedPair α hα d ψ)).trace := by
  change (dyad (encodedPair α hα d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1))))
    (encodedPair α hα d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1))))).trace = _
  rw [trace_dyad_jointPair, ← sum_encodedPair order hn ha α hα d ψ,
    idealSUM_jointPair, ← trace_dyad_jointPair]

variable [DecidableEq R]
  {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
  {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]
  [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)]
  {n q : ℕ}

local notation "Tape" => RawHistory K₀ × RawHistory K₁
local instance twoSUMWordHist : Fintype (WordHist I p) :=
  instFintypeProd (α := ((HalfHist I p × Unit) × HalfHist I p)) (β := Unit)

set_option maxHeartbeats 850000 in
-- Dependent raw tapes, both syndrome stages, and the witness ledger elaborate together.
/-- A signed fault bound for the actual recorded two-SUM prefix read by
the native two-block decoder. The good-hybrid condition is a conclusion
of the port witness and strict radius bounds, not an input. -/
theorem signed_decode_twoSUM_native_le {S T : Type} [AddCommGroup S] [AddCommGroup T]
    (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁)) (e : Fin n ≃ R × WordPair I p)
    (ι : Fin q ≃ Out)
    (f : Finset P) (c : Clock → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hc₀ : ∀ i, (if markOf c₀ f i then 2 * (F.first i).mass else 0) ≤ c (.inl i))
    (hc₁ : ∀ v i, (if markOf c₁ f i then 2 * (F.next v i).mass else 0) ≤ c (.inr i))
    (hn₀ : order₀.Nodup) (ha₀ : ∀ i, i ∈ order₀)
    (hn₁ : order₁.Nodup) (ha₁ : ∀ i, i ∈ order₁)
    (α : U) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (hnI : Fintype.card I = 3 * d + 1)
    (checkDit : U →+ S) (checkPhase : U →+ T)
    (hdit : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hphase : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (cx cz : ℂ) (j : I) (reserveDit reservePhase : U → ℂ)
    (hvD : ∑ w : U, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : U, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : U, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : U, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {m : ℕ} (hcut : CutHeadroom m qx qz (2 * d + 1) (d + 1))
    (D : Finset I) (hD : D.card ≤ m)
    (ψ : R × Q → ℂ)
    (hψ : (dyad (encodedPair α hα₀ d ψ) (encodedPair α hα₀ d ψ)).trace = 1)
    (u : R × WordPair I p → ℂ) (hu : u ∈ pairSpan D (encodedPair α hα₀ d ψ)) :
    let M := (pairStack (R := R) α hα hα₀ d checkDit checkPhase qx qz
      cx cz j reserveDit reservePhase).comp firstCut
    let obs := decodeRecord (H := Tape) (reindexDecoder e ι M)
    let X := pureBlock (u ∘ e)
    let ws := twoSUMWitnesses c₀ c₁ hd f D m
    (traceGauge q).size
        (obs (F.runRecord (markOf c₀ f) (markOf c₁ f) e X) -
          obs (F.runRecord (fun _ => false) (fun _ => false) e X)) ≤
      (∑ A : Finset Slot, (witnessCoefficients ws A).natAbs * ∏ i ∈ A, c (ord i)) *
        (Gauge.record fun _ : Tape => traceGauge n).size (blankRecord X) := by
  intro M obs X ws
  let ψ' := sumLabels (sumLabels ψ)
  have hψ' : (dyad (encodedPair α hα₀ d ψ') (encodedPair α hα₀ d ψ')).trace = 1 := by
    exact (sumLabels_trace order₁ hn₁ ha₁ α hα₀ d (sumLabels ψ)).trans
      ((sumLabels_trace order₀ hn₀ ha₀ α hα₀ d ψ).trans hψ)
  let out := pairCutKet true α hα₀ d ψ'
  obtain ⟨hDX, hDZ⟩ := polynomial_twoSUM_distances α hα d hnI
  have native (G : Finset I) (hG : G.card ≤ m) :=
    nativePairStack_on_common_span α hα hα₀ d hnI checkDit checkPhase hdit hphase
      qx qz order₀ hn₀ ha₀ cx cz j reserveDit reservePhase hvD hvZ hcD hcZ
      hDX.ge hDZ.ge G (hcut.of_le hG) ψ' hψ'
  obtain ⟨hout, hM, _⟩ := native D hD
  apply F.signed_decode_twoSUM_le e c₀ c₁ hd ι M hM out hout f c hc hc₀ hc₁ ws
    (twoSUMWitnesses_nonempty c₀ c₁ hd f D m) (physicalSubdraw c₀ c₁ hd ord f)
    (fun _ _ _ hi => hi) hn₀ ha₀ hn₁ ha₁ α hα₀ d D ψ _ u hu
  intro G hG
  exact (native _ ((twoSUM_witnessFree_iff c₀ c₁ hd f D m hD G).mp hG)).2.2

end
end FTQCLean.AharonovBenOr.NativeFlaggedSUM.FeedbackPlan

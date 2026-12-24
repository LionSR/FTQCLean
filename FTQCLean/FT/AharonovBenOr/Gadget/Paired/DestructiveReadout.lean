/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.DecoderMovement

/-!
# Destructive readout of a polynomial block

The exact logical instrument of destructive paired readout, and the readout with faults.
-/

/-!
## Faulty destructive polynomial-code readout

Read both physical words and decode their reported values using the
ordinary bounded-distance decoder. Data faults and readout shifts may
hit overlapping locations; only their union enters the budget.
-/

section

open Matrix Finset Polynomial
open scoped Matrix BigOperators Polynomial

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

noncomputable section

/-- Decode the reported word, not the unknown marked positions.
The same total decoder is used also on reports outside the radius. -/
def polynomialReadLabel (α : U) (d : ℕ) (r : U) : ZMod p :=
  ∑ i, zeroWeight α i * (r - correctionLeader (reedSolomon α (d + 1)) r) i

theorem polynomialReadLabel_of_error (α : U) (hi : Function.Injective α)
    (hα : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I)
    {a : ZMod p} {x e : U} (hx : polynomialLabelKet α hα d a x ≠ 0)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (d + 1) : Set U)) :
    polynomialReadLabel α d (x + e) = a := by
  have hfib : x - (fun _ => a) ∈ zeroLabelCode α hα d := by
    by_contra hn
    apply hx
    rw [polynomialLabelKet, syndromeTarget, ite_eq_right
      (show x - (fun _ => a) ∉ (zeroLabelCode α hα d).toAddSubgroup from hn)]
  obtain ⟨f, hf⟩ := (mem_polynomialLabelFiber_iff α hα d a x).mp hfib
  have hdeg := Polynomial.degree_le_of_natDegree_le f.natDegree_le
  have hcode : x ∈ reedSolomon α (d + 1) :=
    mem_reedSolomon.mpr ⟨f.poly, hdeg.trans_lt (by exact_mod_cast Nat.lt_succ_self d), hf⟩
  have hlead : correctionLeader (reedSolomon α (d + 1)) (x + e) = e :=
    correctionLeader_eq_error _ _ _ (by simpa only [add_sub_cancel_right] using hcode) he
  rw [polynomialReadLabel, hlead, add_sub_cancel_right]
  simp_rw [← hf]
  simpa using sum_zeroWeight_eval α hi f.poly (hdeg.trans_lt (by exact_mod_cast hd))

omit [DecidableEq I] in
theorem readoutDistance_of_support (α : U) (hi : Function.Injective α)
    {d : ℕ} (hd : d < Fintype.card I) {D : Finset I} {e : U} (he : wordSupport e ⊆ D)
    (hD : 2 * D.card ≤ Fintype.card I - (d + 1)) :
    ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (d + 1) : Set U) :=
  reedSolomon_correctable_radius α hi (by omega) (by omega)
    ((Nat.mul_le_mul_left _
      ((hammingNorm_eq_support_card e).trans_le (card_le_card he))).trans hD)

/-- On a supported Weyl generator, each reported word selects one
logical reference slice. The complex phase is not thrown away. -/
theorem pairWeyl_readout_reference {R : Type}
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I)
    (ψ : R × Q → ℂ) {D E : Finset I} (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (P : QuditPauli p (Wire I)) (hP : P.support ⊆ region D)
    {u v e f : U} (he : wordSupport e ⊆ E) (hf : wordSupport f ⊆ E) :
    ∃ c : ℂ, ∀ r,
      onPair (QuditPauli.toMatrix P) (encodedPair α hα d ψ) (r, wireWords u v) =
        ψ (r, (polynomialReadLabel α d (u + e), polynomialReadLabel α d (v + f))) * c := by
  classical
  let a : U := fun i => P.x (none, i)
  let b : U := fun i => P.x (some (), i)
  let z : U := fun i => P.z (none, i)
  let t : U := fun i => P.z (some (), i)
  let q := (polynomialReadLabel α d (u + e), polynomialReadLabel α d (v + f))
  let C := polynomialLabelKet α hα d
  let γ := QuditPauli.phaseChar p P.phase *
    (QuditPauli.phaseChar p (z ⬝ᵥ (u - a)) * QuditPauli.phaseChar p (t ⬝ᵥ (v - b)))
  have ha := (splitPauli_support hP none).1
  have hb := (splitPauli_support hP (some ())).1
  have hleft (j : ZMod p) (hj : C j (u - a) ≠ 0) : q.1 = j := by
    change polynomialReadLabel α d (u + e) = j
    rw [show u + e = (u - a) + (a + e) by abel]
    exact polynomialReadLabel_of_error α hi hα hd hj (readoutDistance_of_support α hi hd
      ((wordSupport_add a e).trans (union_subset_union ha he)) hcard)
  have hright (j : ZMod p) (hj : C j (v - b) ≠ 0) : q.2 = j := by
    change polynomialReadLabel α d (v + f) = j
    rw [show v + f = (v - b) + (b + f) by abel]
    exact polynomialReadLabel_of_error α hi hα hd hj (readoutDistance_of_support α hi hd
      ((wordSupport_add b f).trans (union_subset_union hb hf)) hcard)
  refine ⟨γ * (C q.1 (u - a) * C q.2 (v - b)), fun r => ?_⟩
  rw [splitPauli, Pi.smul_apply, smul_eq_mul, onPair_pairWeyl]
  change QuditPauli.phaseChar p P.phase *
    ((QuditPauli.phaseChar p (z ⬝ᵥ (u - a)) * QuditPauli.phaseChar p (t ⬝ᵥ (v - b))) *
      joinKets C C ψ (r, wireWords (u - a) (v - b))) = _
  rw [joinKets_apply, sum_eq_single q]
  · dsimp only [γ]
    ring
  · intro j _ hj
    by_cases hc : C j.1 (u - a) = 0
    · simp [hc]
    by_cases hcz : C j.2 (v - b) = 0
    · simp [hcz]
    exact (hj (Prod.ext (hleft j.1 hc).symm (hright j.2 hcz).symm)).elim
  · simp

/-- Coherent superpositions of supported Weyl errors with the same
retained record obey the same readout rule. The scalar is complex,
so interfering paths are combined before computing probabilities. -/
theorem recorded_readout_reference {R S : Type}
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I)
    (ψ : R × Q → ℂ) {D E : Finset I} (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    {w : (R × S) × W → ℂ} (hw : RecordedPairSpan D (encodedPair α hα d ψ) w)
    (s : S) {u v e f : U} (he : wordSupport e ⊆ E) (hf : wordSupport f ⊆ E) :
    ∃ c : ℂ, ∀ r, w ((r, s), wireWords u v) =
      ψ (r, (polynomialReadLabel α d (u + e), polynomialReadLabel α d (v + f))) * c := by
  let q := (polynomialReadLabel α d (u + e), polynomialReadLabel α d (v + f))
  let L : Submodule ℂ (R × W → ℂ) := {
    carrier := {g | ∃ c : ℂ, ∀ r, g (r, wireWords u v) = ψ (r, q) * c}
    zero_mem' := ⟨0, fun _ => by simp⟩
    add_mem' := by
      rintro g h ⟨c, hc⟩ ⟨k, hk⟩
      exact ⟨c + k, fun r => by simp only [Pi.add_apply, hc, hk, mul_add]⟩
    smul_mem' := by
      rintro k g ⟨c, hc⟩
      exact ⟨k * c, fun r => by simp only [Pi.smul_apply, smul_eq_mul, hc, mul_left_comm]⟩
  }
  have hL : pairSpan D (encodedPair α hα d ψ) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P, hP, rfl⟩
    exact pairWeyl_readout_reference α hi hα hd ψ hcard P hP he hf
  exact hL (hw s)

section Instrument

variable {R S : Type} [Fintype S]

/-- Transfer errors in destructively reported words may be jointly
distributed across the two blocks. This model does not replace a
quantum fault before measurement by a classical fault. -/
structure PairReportKernel (E : Finset I) where
  weight : W → W → ℝ
  nonneg : ∀ raw report, 0 ≤ weight raw report
  complete : ∀ raw, (∑ report, weight raw report) = 1
  support : ∀ raw report, weight raw report ≠ 0 →
    ∀ j, wordSupport (fun i => report (j, i) - raw (j, i)) ⊆ E

def reportedPairLabel (α : U) (d : ℕ) (w : W) : Q :=
  (polynomialReadLabel α d (fun i => w (none, i)),
    polynomialReadLabel α d (fun i => w (some (), i)))

/-- Sum the actual classical reports, and trace the measured word and
the retained recovery register. The reference is not measured. -/
def decodedReferenceBlock (α : U) (d : ℕ) {E : Finset I} (k : PairReportKernel (p := p) E)
    (w : (R × S) × W → ℂ) (q : Q) : Matrix R R ℂ :=
  fun r r' => ∑ raw : W, ∑ report with reportedPairLabel α d report = q,
    (k.weight raw report : ℂ) *
      ∑ s : S, w ((r, s), raw) * star (w ((r', s), raw))

omit [Fintype S] in
theorem reported_readout_reference
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I)
    (ψ : R × Q → ℂ) {D E : Finset I} (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) {w : (R × S) × W → ℂ}
    (hw : RecordedPairSpan D (encodedPair α hα d ψ) w)
    (s : S) {raw report : W} (hk : k.weight raw report ≠ 0) :
    ∃ c : ℂ, ∀ r, w ((r, s), raw) = ψ (r, reportedPairLabel α d report) * c := by
  obtain ⟨u, v, rfl⟩ := wireWords_surjective raw
  obtain ⟨a, b, rfl⟩ := wireWords_surjective report
  have ha : wordSupport (a - u) ⊆ E := k.support _ _ hk none
  have hb : wordSupport (b - v) ⊆ E := k.support _ _ hk (some ())
  have h₁ : u + (a - u) = a := by abel
  have h₂ : v + (b - v) = b := by abel
  simpa only [h₁, h₂, reportedPairLabel, wireWords_none, wireWords_some] using
    recorded_readout_reference α hi hα hd ψ hcard hw s (u := u) (v := v) ha hb

/-- No false decoded label can acquire a reference component from a
different logical label. This result is on the unnormalized branch,
including when the chosen decoded label has zero mass. -/
theorem decodedReferenceBlock_factor
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I)
    (ψ : R × Q → ℂ) {D E : Finset I} (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) {w : (R × S) × W → ℂ}
    (hw : RecordedPairSpan D (encodedPair α hα d ψ) w) (q : Q) :
    ∃ c : ℂ, decodedReferenceBlock α d k w q = c • idealOutput (fun r => ψ (r, q)) := by
  classical
  have hv (raw report : W) (s : S) : ∃ c : ℂ, k.weight raw report ≠ 0 →
      ∀ r, w ((r, s), raw) = ψ (r, reportedPairLabel α d report) * c := by
    by_cases h : k.weight raw report = 0
    · exact ⟨0, fun hn => (hn h).elim⟩
    · obtain ⟨c, hc⟩ := reported_readout_reference α hi hα hd ψ hcard k hw s h
      exact ⟨c, fun _ => hc⟩
  choose c hc using hv
  refine ⟨∑ raw, ∑ report with reportedPairLabel α d report = q,
    (k.weight raw report : ℂ) * ∑ s, c raw report s * star (c raw report s), ?_⟩
  ext r r'
  simp only [decodedReferenceBlock, Matrix.smul_apply, smul_eq_mul, idealOutput, vecMulVec, sum_mul]
  apply sum_congr rfl
  intro raw _
  apply sum_congr rfl
  intro report hq
  by_cases h : k.weight raw report = 0
  · simp [h]
  have hh := (mem_filter.mp hq).2
  rw [mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [hc raw report s h r, hc raw report s h r', hh, star_mul]
  change _ = c raw report s * star (c raw report s) * (ψ (r, q) * star (ψ (r', q)))
  ring

/-- Summing the decoded blocks is trace-preserving even for inputs
outside the radius. This is the reference marginal, not a selected
or renormalized successful output. -/
theorem sum_decodedReferenceBlock (α : U) (d : ℕ) {E : Finset I}
    (k : PairReportKernel (p := p) E) (w : (R × S) × W → ℂ) (r r' : R) :
    (∑ q : Q, decodedReferenceBlock α d k w q r r') =
      ∑ raw : W, ∑ s : S, w ((r, s), raw) * star (w ((r', s), raw)) := by
  classical
  simp only [decodedReferenceBlock]
  rw [sum_comm]
  apply sum_congr rfl
  intro raw _
  simp only [sum_filter]
  rw [sum_comm]
  simp [← sum_mul, ← Complex.ofReal_sum, k.complete]

/-- A definite logical input label is recovered with certainty,
including for coherent supported data faults. The correct reference
branch equals the complete input reference marginal. -/
theorem decodedReferenceBlock_definite
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I)
    (ξ : R → ℂ) (q₀ : Q) {D E : Finset I}
    (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) {w : (R × S) × W → ℂ}
    (hw : RecordedPairSpan D
      (encodedPair α hα d (fun y => if y.2 = q₀ then ξ y.1 else 0)) w)
    (q : Q) (r r' : R) :
    decodedReferenceBlock α d k w q r r' = if q = q₀ then
      ∑ raw : W, ∑ s : S, w ((r, s), raw) * star (w ((r', s), raw)) else 0 := by
  have hz (a : Q) (ha : a ≠ q₀) : decodedReferenceBlock α d k w a r r' = 0 := by
    obtain ⟨c, hc⟩ := decodedReferenceBlock_factor α hi hα hd _ hcard k hw a
    rw [hc]
    simp [ha, idealOutput, vecMulVec]
  by_cases h : q = q₀
  · subst q
    simp only [eq_self, ite_true]
    rw [← sum_decodedReferenceBlock α d k w r r', sum_eq_single q₀]
    · intro a _ ha
      exact hz a ha
    · simp
  · simpa [h] using hz q h

variable {A Ω H T J V F : Type} [DecidableEq A] [Finite R] [Fintype F]
  [Fintype H] [Fintype T] [Fintype J] [Fintype V]
  {b s : Bool → OwnedRecovery.NativeSchedule I p} {pre post : List I}
  {K : SUMClock I p pre → Type} [∀ u, Fintype (K u)]

local notation "Label" => (H × T) × (J × V) × (Raw I p × Raw I p)
local notation "Env" => OtherPorts I p

noncomputable local instance readoutEnv : Fintype Env := inferInstance

noncomputable local instance readoutEnvPair : Fintype (Env × Env) := inferInstance

set_option maxHeartbeats 1600000 in
-- The physical handoff retains dependent clock and report indices.
/-- A destructive noisy readout can replace the clean quantum
terminal correction when only the measured logical label is needed.
This is a conditional branch statement, not an equality of output
quantum states or a claim that the classical report is fault-free. -/
theorem ownedSuccessor_readout_reference
    (clock : (PairedClock b pre ⊕ PairedClock s post) ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I)
    (hX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 →
      y.2 ∈ (s j).phaseCode)
    (hn : pre.Nodup) (hall : ∀ i, i ∈ pre)
    (ψ : R × Q → ℂ) {u : (R × F) × W → ℂ} {x : Finset A × Ω}
    (hx : ¬ PipeBad clock x.1)
    (hu : RecordedPairSpan ((incomingMasks (pipePre clock) false x.1).terminal ∪
        (incomingMasks (pipePre clock) true x.1).terminal) (encodedPair α hα d ψ) u)
    (P : NativeKrausPattern (addressedSUM (p := p) pre) K)
    (hP : ∀ j, P.marked j = true ↔ sumEmbedding (pipePre clock) j ∈ x.1)
    (a : P.Outcome) (j l : Label)
    {E : Finset I} (k : PairReportKernel (p := p) E)
    (hread : 2 * (((incomingMasks (pipePost clock) false x.1).terminal ∪
        (incomingMasks (pipePost clock) true x.1).terminal) ∪ E).card ≤
      Fintype.card I - (d + 1)) (q : Q) :
    ∃ c : ℂ, decodedReferenceBlock α d k
      (appendPairRecovery
        (ownedSelectedFamily (M false) (weights false) 0 0 (bX false) (bZ false) x j)
        (ownedSelectedFamily (M true) (weights true) 0 0 (bX true) (bZ true) x l)
        (onPair (P.operator a) u)) q =
      c • idealOutput (fun r => ψ (r, (q.1, q.2 - q.1))) := by
  have hspan := pipeGood_encodedHandoff clock M hM weights bX bZ α hα d
    hX hZ hC hFourier hn hall ψ hx hu P hP a j l
  exact decodedReferenceBlock_factor α hi hα hd _ hread k hspan q

end Instrument

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## Exact logical instrument for destructive paired readout
-/

section

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

noncomputable section

/-- A common physical response, evaluated on every logical basis ket.
Its record includes all retained recovery outcomes. The reference
index is not a control for the physical circuit. -/
def applyReadoutResponse {R S : Type}
    (a : S → W → Q → ℂ) (ψ : R × Q → ℂ) (y : (R × S) × W) : ℂ :=
  ∑ q, ψ (y.1.1, q) * a y.1.2 y.2 q

omit [Fintype I] [DecidableEq I] in
@[simp] theorem applyReadoutResponse_probe {S : Type} (a : S → W → Q → ℂ)
    (q : Q) (s : S) (raw : W) :
    applyReadoutResponse a (identityProbe p) ((q, s), raw) = a s raw q := by
  simp [applyReadoutResponse, identityProbe]

/-- Every nonzero report path selects one column of the *same*
physical response. Probing all columns at once avoids a different
choice of branch scalar for every logical input. -/
theorem readoutResponse_support {S : Type}
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D E : Finset I}
    (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) (a : S → W → Q → ℂ)
    (ha : RecordedPairSpan D (encodedPair α hα d (identityProbe p))
      (applyReadoutResponse a (identityProbe p)))
    (s : S) {raw report : W} (hk : k.weight raw report ≠ 0)
    (q : Q) (hq : q ≠ reportedPairLabel α d report) :
    a s raw q = 0 := by
  obtain ⟨c, hc⟩ := reported_readout_reference α hi hα hd (identityProbe p) hcard k ha s hk
  simpa [identityProbe, hq] using hc q

omit [Fintype I] [DecidableEq I] in
/-- A supported report evaluates the linear response by a single
logical coefficient, preserving the reference and the complex phase. -/
theorem applyReadoutResponse_of_support {R S : Type}
    (a : S → W → Q → ℂ) (ψ : R × Q → ℂ) (r : R) (s : S)
    (raw : W) (q : Q) (h : ∀ v, v ≠ q → a s raw v = 0) :
    applyReadoutResponse a ψ ((r, s), raw) = ψ (r, q) * a s raw q := by
  rw [applyReadoutResponse, sum_eq_single q]
  · intro v _ hv
    simp [h v hv]
  · simp

/-- Each basis input has total mass one before reporting. This is the
diagonal consequence of completeness of the physical response and
does not impose a probability law on superpositions. -/
def ReadoutBasisComplete {S : Type} [Fintype S] (a : S → W → Q → ℂ) : Prop :=
  ∀ q, (∑ raw, ∑ s, a s raw q * star (a s raw q)) = 1

/-- Physical Kraus completeness on the encoded inputs supplies the
basis masses of the response, even if the record alphabet is a
dependent sum of the native circuit outcomes. -/
theorem readoutBasisComplete_of_kraus {S : Type} [Fintype S]
    (M : S → Matrix W Q ℂ) (hM : ∑ s, (M s)ᴴ * M s = 1) :
    ReadoutBasisComplete (fun s raw q => M s raw q) := by
  intro q
  have h := congrArg (fun m : Matrix Q Q ℂ => m q q) hM
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at h
  rw [sum_comm]
  simpa only [mul_comm] using h

/-- Restrict a complete physical instrument along an isometric code
embedding. All physical outcomes are retained, so no additional
normalization is needed after restriction. -/
theorem readoutBasisComplete_of_encoded_kraus {A S : Type} [Fintype A]
    [DecidableEq A] [Fintype S] (C : Matrix A Q ℂ) (hC : Cᴴ * C = 1)
    (M : S → Matrix W A ℂ) (hM : ∑ s, (M s)ᴴ * M s = 1) :
    ReadoutBasisComplete (fun s raw q => (M s * C) raw q) := by
  apply readoutBasisComplete_of_kraus (fun s => M s * C)
  calc
    _ = ∑ s, (Cᴴ * ((M s)ᴴ * M s)) * C := by
      apply sum_congr rfl
      intro s _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, hM, Matrix.mul_one, hC]

omit [Fintype I] [DecidableEq I] in
/-- A physical Kraus operator restricted to encoded inputs commutes
with adjoining an arbitrary, potentially entangled reference. -/
theorem applyReadoutResponse_eq_mulVec {R S : Type}
    (M : S → Matrix W Q ℂ) (ψ : R × Q → ℂ) (r : R) (s : S) (raw : W) :
    applyReadoutResponse (fun j => M j) ψ ((r, s), raw) =
      (M s *ᵥ fun q => ψ (r, q)) raw := by
  simp only [applyReadoutResponse, Matrix.mulVec, dotProduct, mul_comm]

/-- Exact decoded classical/quantum instrument. Individual raw
reports and recovery histories are not declared independent. The
absolute coefficients follow from completeness, not postselection. -/
theorem decodedReferenceBlock_eq_ideal_of_support {R S : Type} [Fintype S]
    (α : U) (d : ℕ) {E : Finset I}
    (k : PairReportKernel (p := p) E) (a : S → W → Q → ℂ)
    (ha : ∀ s raw report, k.weight raw report ≠ 0 →
      ∀ v, v ≠ reportedPairLabel α d report → a s raw v = 0)
    (hn : ReadoutBasisComplete a) (ψ : R × Q → ℂ) (q : Q) :
    decodedReferenceBlock α d k (applyReadoutResponse a ψ) q =
      idealOutput (fun r => ψ (r, q)) := by
  classical
  have hm : decodedReferenceBlock α d k (applyReadoutResponse a (identityProbe p)) q q q = 1 := by
    have hj (v : Q) (hv : v ≠ q) :
        decodedReferenceBlock α d k (applyReadoutResponse a (identityProbe p)) v q q = 0 := by
      unfold decodedReferenceBlock
      apply sum_eq_zero
      intro raw _
      apply sum_eq_zero
      intro report hr
      by_cases hk : k.weight raw report = 0
      · simp [hk]
      have hv' : q ≠ reportedPairLabel α d report := by
        rwa [(mem_filter.mp hr).2, ne_comm]
      simp only [applyReadoutResponse_probe, ha _ _ _ hk _ hv', zero_mul, sum_const_zero,
        mul_zero]
    have hs := sum_decodedReferenceBlock α d k (applyReadoutResponse a (identityProbe p)) q q
    rw [sum_eq_single q] at hs
    · simpa only [applyReadoutResponse_probe, hn q] using hs
    · exact fun v _ hv => hj v hv
    · simp
  ext r r'
  change _ = ψ (r, q) * star (ψ (r', q))
  rw [← one_mul (ψ (r, q) * star (ψ (r', q))), ← hm]
  simp only [decodedReferenceBlock, sum_mul]
  apply sum_congr rfl
  intro raw _
  apply sum_congr rfl
  intro report hr
  by_cases hk : k.weight raw report = 0
  · simp [hk]
  have hq := (mem_filter.mp hr).2
  have hc (s : S) (v : Q) (hv : v ≠ q) : a s raw v = 0 :=
    ha s raw report hk v (by rwa [hq])
  rw [mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [applyReadoutResponse_of_support a ψ r s raw q (hc s),
    applyReadoutResponse_of_support a ψ r' s raw q (hc s), applyReadoutResponse_probe,
    star_mul]
  ring

/-- Exact decoded classical/quantum instrument. Individual raw
reports and recovery histories are not declared independent. The
absolute coefficients follow from completeness, not postselection. -/
theorem decodedReferenceBlock_eq_ideal {R S : Type} [Fintype S]
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D E : Finset I}
    (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) (a : S → W → Q → ℂ)
    (ha : RecordedPairSpan D (encodedPair α hα d (identityProbe p))
      (applyReadoutResponse a (identityProbe p)))
    (hn : ReadoutBasisComplete a) (ψ : R × Q → ℂ) (q : Q) :
    decodedReferenceBlock α d k (applyReadoutResponse a ψ) q =
      idealOutput (fun r => ψ (r, q)) :=
  decodedReferenceBlock_eq_ideal_of_support α d k a
    (fun s _ _ hk v hv => readoutResponse_support α hi hα hd hcard k a ha s hk v hv)
    hn ψ q

/-- The probability of a reported logical label is the ordinary
Born probability on the input logical/reference ket. -/
theorem decodedReferenceBlock_trace {R S : Type} [Fintype R] [Fintype S]
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D E : Finset I}
    (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) (M : S → Matrix W Q ℂ)
    (ha : RecordedPairSpan D (encodedPair α hα d (identityProbe p))
      (applyReadoutResponse (fun s => M s) (identityProbe p)))
    (hn : ∑ s, (M s)ᴴ * M s = 1) (ψ : R × Q → ℂ) (q : Q) :
    (decodedReferenceBlock α d k (applyReadoutResponse (fun s => M s) ψ) q).trace =
      ∑ r, ψ (r, q) * star (ψ (r, q)) := by
  rw [decodedReferenceBlock_eq_ideal α hi hα hd hcard k _ ha
    (readoutBasisComplete_of_kraus M hn)]
  rfl

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

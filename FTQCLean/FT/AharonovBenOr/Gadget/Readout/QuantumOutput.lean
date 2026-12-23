/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.PolynomialReadout
import FTQCLean.FT.AharonovBenOr.Foundation.RecursionDepth

/-!
# Classical and quantum outputs after noisy readout

The joint classical and quantum output of the noisy readout, its quantum marginal, and the accuracy
conditional on the clock.
-/

section

open Matrix Finset

/-!
## Unconditional classical and quantum output after noisy readout

Each realized draw runs the full instrument. The classical decoded
label is carried as a block index, and the quantum reference inside
each block is unnormalized.
-/

section

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations

noncomputable section

section Blocks

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] {n : ℕ}

/-- The output stores labeled blocks, not a sum that erases the
classical register. The equivalence only enumerates matrix indices. -/
def readoutCQ (i : Fin n ≃ R × C) (A : C → Matrix R R ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (blockDiagonal A).submatrix i i

theorem readoutCQ_trace (i : Fin n ≃ R × C) (A : C → Matrix R R ℂ) :
    (readoutCQ i A).trace = ∑ q, (A q).trace := by
  calc
    _ = (blockDiagonal A).trace := by
      exact Equiv.sum_comp i (fun x => blockDiagonal A x x)
    _ = _ := trace_blockDiagonal A

omit [Fintype R] [Fintype C] in
theorem readoutCQ_posSemidef [Finite R] [Finite C] (i : Fin n ≃ R × C) (A : C → Matrix R R ℂ)
    (hA : ∀ q, (A q).PosSemidef) : (readoutCQ i A).PosSemidef := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let : Fintype C := Fintype.ofFinite C
  let B (q : C) := CFC.sqrt (A q)
  have he (q : C) : (B q)ᴴ * B q = A q := by
    have hh : (B q)ᴴ = B q :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A q))).isHermitian
    rw [hh]
    exact CFC.sqrt_mul_sqrt_self _ (hA q).nonneg
  have hd : (blockDiagonal B)ᴴ * blockDiagonal B = blockDiagonal A := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext he)
  rw [readoutCQ, ← hd]
  exact (posSemidef_conjTranspose_mul_self _).submatrix i

end Blocks

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)
local notation "X" => (fun _ : Wire I => ZMod p)

section AllDraws

variable {R S : Type} [Fintype S] [Fintype R] {n : ℕ}

omit [Fintype R] in
/-- Every reported block, including one decoded incorrectly, is a
positive sum of reference outer products. -/
theorem decodedReferenceBlock_posSemidef (α : U) (d : ℕ) {E : Finset I}
    (k : PairReportKernel (p := p) E) (w : (R × S) × W → ℂ) (q : Q) :
    (decodedReferenceBlock α d k w q).PosSemidef := by
  classical
  let A (raw : W) (s : S) := idealOutput (fun r : R => w ((r, s), raw))
  have he : decodedReferenceBlock α d k w q =
      ∑ raw : W, ∑ report with reportedPairLabel α d report = q,
        k.weight raw report • ∑ s, A raw s := by
    ext r r'
    simp [decodedReferenceBlock, A, idealOutput, vecMulVec, Complex.real_smul]
  rw [he]
  refine posSemidef_sum _ fun raw _ => posSemidef_sum _ fun report _ => ?_
  exact (posSemidef_sum _ fun s _ => posSemidef_vecMulVec_self_star _).smul (k.nonneg raw report)

omit [Fintype R] in
/-- If the decoded label is erased, the reference marginal equals
the input marginal, even on a draw that fails the decoding budget. -/
theorem decodedReferenceBlock_sum_eq_inputMarginal (α : U) (d : ℕ) {E : Finset I}
    (k : PairReportKernel (p := p) E) (M : S → Matrix W Q ℂ)
    (hM : ∑ s, (M s)ᴴ * M s = 1) (ψ : R × Q → ℂ) :
    (∑ q : Q, decodedReferenceBlock α d k (applyReadoutResponse (fun s => M s) ψ) q) =
      ∑ q : Q, idealOutput (fun r => ψ (r, q)) := by
  ext r r'
  simp only [Matrix.sum_apply]
  rw [sum_decodedReferenceBlock]
  simp only [applyReadoutResponse_eq_mulVec]
  rw [sum_comm]
  simpa only [dotProduct, Pi.star_apply, idealOutput, vecMulVec, of_apply, mul_comm] using
    sum_mulVec_cross M hM (fun q => ψ (r', q)) (fun q => ψ (r, q))

theorem decodedReferenceBlock_totalTrace (α : U) (d : ℕ) {E : Finset I}
    (k : PairReportKernel (p := p) E) (M : S → Matrix W Q ℂ)
    (hM : ∑ s, (M s)ᴴ * M s = 1) (ψ : R × Q → ℂ) :
    (∑ q : Q, (decodedReferenceBlock α d k
      (applyReadoutResponse (fun s => M s) ψ) q).trace) =
      ∑ r : R, ∑ q : Q, ψ (r, q) * star (ψ (r, q)) := by
  rw [← trace_sum, decodedReferenceBlock_sum_eq_inputMarginal α d k M hM ψ, trace_sum, sum_comm]
  rfl

theorem idealReadoutCQ_trace (i : Fin n ≃ R × Q) (ψ : R × Q → ℂ) :
    (readoutCQ i (fun q => idealOutput (fun r => ψ (r, q)))).trace =
      ∑ r : R, ∑ q : Q, ψ (r, q) * star (ψ (r, q)) := by
  rw [readoutCQ_trace, sum_comm]
  rfl

end AllDraws

section Physical

variable {A Ω H T₀ J V R : Type} [DecidableEq A]
  [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {pre post : List I} {K : SUMClock I p pre → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)
local notation "Rec" => (Label × Label × (Env × Env) × (Env × Env))
local notation "Clock" => (PairedClock b pre ⊕ PairedClock s post)

noncomputable local instance cqEnv : Fintype Env := inferInstance

noncomputable local instance cqEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance cqLabel : Fintype Label := inferInstance

noncomputable local instance cqWork : Fintype ((Env × Env) × (Env × Env)) := inferInstance

noncomputable local instance cqRight : Fintype (Label × (Env × Env) × (Env × Env)) :=
  inferInstance

noncomputable local instance cqRec : Fintype Rec := inferInstance

/-- The terminal family has the actual dependent history of incoming
recoveries, conditional native SUM, outgoing recoveries, and the
last physical circuit, for passing and failing draws alike. -/
def chainReadoutOperators {gs : List (Gate X)} {K' : Fin gs.length → Type} [∀ j, Fintype (K' j)]
    (B : NativeKrausPattern gs K')
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (m n : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (F : Matrix W Q ℂ)
    (t : Sigma (chainLaterRecords P) × B.Outcome) : Matrix W Q ℂ :=
  B.operator t.2 * (recordedRecoveryChain P m n t.1 * F)

theorem chainReadoutOperators_complete {gs : List (Gate X)}
    {K' : Fin gs.length → Type} [∀ j, Fintype (K' j)]
    (B : NativeKrausPattern gs K')
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (m n : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hm : ∀ j, ∑ l, (m j l)ᴴ * m j l = 1)
    (hn : ∀ j, ∑ l, (n j l)ᴴ * n j l = 1) (F : Matrix W Q ℂ) (hF : Fᴴ * F = 1) :
    (∑ t, (chainReadoutOperators B P m n F t)ᴴ * chainReadoutOperators B P m n F t) = 1 := by
  let C := recordedRecoveryChain P m n
  have hC : ∑ a, (C a)ᴴ * C a = 1 := recordedRecoveryChain_complete P m n hm hn
  rw [Fintype.sum_prod_type, ← hF]
  calc
    _ = ∑ a, (C a * F)ᴴ * (∑ k, (B.operator k)ᴴ * B.operator k) * (C a * F) := by
      apply sum_congr rfl
      intro a _
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply sum_congr rfl
      intro k _
      simp only [chainReadoutOperators, C, conjTranspose_mul, Matrix.mul_assoc]
    _ = Fᴴ * (∑ a, (C a)ᴴ * C a) * F := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply sum_congr rfl
      intro a _
      simp only [B.operator_complete, Matrix.mul_one, conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hC, Matrix.mul_one]

/-- Pull a ket back along logical SUM. The decoded classical label is
the output label, so both normalization and ideal blocks use this
same inverse permutation. -/
def logicalSUMInput (ψ : R × Q → ℂ) (a : R × Q) : ℂ :=
  ψ (a.1, (a.2.1, a.2.2 - a.2.1))

theorem logicalSUMInput_totalMass [Fintype R] (ψ : R × Q → ℂ) :
    (∑ r, ∑ q : Q, logicalSUMInput ψ (r, q) * star (logicalSUMInput ψ (r, q))) =
      ∑ r, ∑ q : Q, ψ (r, q) * star (ψ (r, q)) := by
  let e : Q ≃ Q := {
    toFun := fun q => (q.1, q.2 - q.1)
    invFun := fun q => (q.1, q.2 + q.1)
    left_inv := fun q => by simp
    right_inv := fun q => by simp }
  apply sum_congr rfl
  intro r _
  exact Equiv.sum_comp e (fun q => ψ (r, q) * star (ψ (r, q)))

local notation "Draw" => (Finset A × Ω)

/-- Run the physical recovery and terminal readout, with the original
classical report kernel and with no filtering or postselection. -/
def ownedReadoutCQDraw [Fintype R] {kOut : ℕ}
    (i : Fin kOut ≃ R × Q)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T₀ J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (w₀ w₁ : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) (x : Draw)
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    {gs : List (Gate X)} {K' : Fin gs.length → Type} [∀ j, Fintype (K' j)]
    (B : NativeKrausPattern gs K') {E : Finset I} (k : PairReportKernel (p := p) E)
    (ψ : R × Q → ℂ) : Matrix (Fin kOut) (Fin kOut) ℂ :=
  let m j := ownedSelectedFamily (M j) (w₀ j) (e j) (z j) (bX j) (bZ j) x
  let n j := ownedSelectedFamily (N j) (w₁ j) 0 0 (uX j) (uZ j) x
  let F := chainReadoutOperators B P m n (preSUMCode α hα d)
  readoutCQ i (decodedReferenceBlock α d k
    (applyReadoutResponse (fun t => F t) (logicalSUMInput ψ)))

section Error

variable [Fintype A] [Fintype Ω] [Fintype R]

/-- Joint bad-event probability gives an unconditional output bound
for any family of normalized physical draws on this readout space. -/
theorem readoutCQ_traceNorm_le_event {n : ℕ} (law : FTQCLean.FaultRecordLaw A Ω)
    (F : Draw → Matrix (Fin n) (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ)
    (hF : ∀ x, (F x).PosSemidef) (ht : ∀ x, (F x).trace = 1)
    (hρ : ρ.PosSemidef) (htρ : ρ.trace = 1)
    (good : Finset A → Ω → Prop) (hg : ∀ x : Draw, good x.1 x.2 → F x = ρ) :
    traceNorm ((∑ x : Draw, (law.pairWeight x : ℂ) • F x) - ρ) ≤
      2 * law.jointEventMass (fun f o => ¬ good f o) := by
  classical
  let pass := (univ : Finset Draw).filter fun x => good x.1 x.2
  rw [← law.one_sub_pairWeight good]
  refine recoveryTraceNorm_of_goodEvent univ pass (filter_subset _ _)
    (fun x : Draw => (law.pairWeight x : ℂ) • F x) ?_ ρ hρ htρ ?_ _ ?_
  · intro x _
    exact (hF x).smul (α := ℝ) (law.pairWeight_nonneg x)
  · simp only [trace_sum, trace_smul, ht, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, law.sum_pairWeight, Complex.ofReal_one]
  · rw [Complex.ofReal_sum, sum_smul]
    exact sum_congr rfl fun x hx =>
      congrArg ((law.pairWeight x : ℂ) • ·) (hg x (mem_filter.mp hx).2)

set_option maxHeartbeats 3200000 in
-- Dependent Kraus alphabets remain attached to the original marked draw.
/-- The actual, averaged classical/quantum readout is close to ideal
without assigning a separate fault law or a success condition to the
terminal circuit. The error concerns the whole labeled reference
state, not just the marginal distribution of decoded symbols. -/
theorem ownedReadoutCQ_traceNorm_le {n : ℕ} (law : FTQCLean.FaultRecordLaw A Ω)
    (i : Fin n ≃ R × Q)
    (clock : Clock ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T₀ J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw b (incomingEmbedding (pipePre clock)) j)
    (hN : ∀ j, (N j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (w₀ w₁ : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (he : ∀ j, wordSupport (e j) ⊆ (b j).ditInput)
    (hz : ∀ j, wordSupport (z j) ⊆ (b j).phaseInput)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I)
    (h₀X : ∀ j, ((2 * (b j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).ditCode : Set U))
    (h₀Z : ∀ j, ((2 * (b j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).phaseCode : Set U))
    (h₁X : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (h₁Z : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (h₀C : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (b j).ditCode)
    (h₀F : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (w₀ j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 → y.2 ∈ (b j).phaseCode)
    (h₁C : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (h₁F : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (w₁ j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : pre.Nodup) (hall : ∀ i, i ∈ pre)
    (P : Draw → Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (hP : ∀ x j l k, (P x j l).marked k = true ↔ sumEmbedding (pipePre clock) k ∈ x.1)
    {gs : List (Gate X)} {K' : Fin gs.length → Type} [∀ j, Fintype (K' j)]
    (L : ReadoutOccurrenceLedger (I := I) (A := A) (p := p)
      (b := b) (s := s) (pre := pre) (post := post) clock gs)
    (B : Draw → NativeKrausPattern gs K')
    (hB : ∀ x j, (B x).marked j = true ↔ L.terminalOrigin j ∈ x.1)
    (k : (x : Draw) → PairReportKernel (p := p) (L.reporterColumns x.1))
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q : Q, ψ (r, q) * star (ψ (r, q))) = 1)
    {m r : ℕ} (hm : PipeHeadroom b s m) (hr : ∀ a, (L.columns a).card ≤ r)
    (hcard : 2 * (r * m) ≤ Fintype.card I - (d + 1))
    (η : ℝ) (hη : ∀ a, law.rates a ≤ η) :
    let F x := ownedReadoutCQDraw i M N w₀ w₁ e z bX bZ uX uZ α hα d x (P x) (B x) (k x) ψ
    let ρ := readoutCQ i (fun q => idealOutput (fun r => logicalSUMInput ψ (r, q)))
    traceNorm ((∑ x : Draw, (law.pairWeight x : ℂ) • F x) - ρ) ≤
      2 * ((Nat.choose (Fintype.card A) (m + 1) : ℝ) * η ^ (m + 1)) := by
  intro F ρ
  have htρ : ρ.trace = 1 := by
    change (readoutCQ i (fun q => idealOutput (fun r => logicalSUMInput ψ (r, q)))).trace = 1
    rw [idealReadoutCQ_trace, logicalSUMInput_totalMass, hψ]
  have ht (x : Draw) : (F x).trace = 1 := by
    let c j := ownedSelectedFamily (M j) (w₀ j) (e j) (z j) (bX j) (bZ j) x
    let t j := ownedSelectedFamily (N j) (w₁ j) 0 0 (uX j) (uZ j) x
    have hc := chainReadoutOperators_complete (p := p) (B x) (P x) c t
      (fun j => ownedSelectedFamily_complete (M j) (w₀ j) (e j) (z j) (bX j) (bZ j) x)
      (fun j => ownedSelectedFamily_complete (N j) (w₁ j) 0 0 (uX j) (uZ j) x)
      _ (preSUMCode_isometry α hi hα hd)
    simpa only [F, ownedReadoutCQDraw, readoutCQ_trace] using
      (decodedReferenceBlock_totalTrace α d (k x) _ hc
        (logicalSUMInput ψ)).trans ((logicalSUMInput_totalMass ψ).trans hψ)
  have hp (x : Draw) : (F x).PosSemidef := by
    apply readoutCQ_posSemidef
    intro q
    exact decodedReferenceBlock_posSemidef α d (k x) _ q
  have hρ : ρ.PosSemidef := readoutCQ_posSemidef _ _ fun _ =>
    posSemidef_vecMulVec_self_star _
  have hcorrect (x : Draw) (hx : ¬ L.Bad d x.1) : F x = ρ := by
    apply congrArg (readoutCQ i)
    funext q
    exact ownedRecoveryChainReadout_eq_onLedger (p := p) clock M N hM hN w₀ w₁ e z bX bZ uX uZ he hz
      α hi hα hd h₀X h₀Z h₁X h₁Z h₀C h₀F h₁C h₁F hn hall x
      (P x) (hP x) L (B x) (hB x) (k x) hg hx ψ q
  have hbound := readoutCQ_traceNorm_le_event law F ρ hp ht hρ htρ (fun f _ => ¬ L.Bad d f)
    hcorrect
  simp only [not_not] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (L.badMass_le law hm hr hcard η hη) (by norm_num))

end Error

end Physical

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

section

open scoped BigOperators ComplexOrder

namespace FTQCLean.AharonovBenOr

/-!
## Quantum marginal step of the published Aharonov–Ben-Or Lemma 10

For computational-basis measurement, the marginal of measured outcomes
on arbitrary retained wires is exactly the diagonal of QICLean's
physical partial trace over the complementary wires. Together with the
classical theorem this yields the output distribution; it does not claim
that the quantum state is restored after terminal measurement.
-/

section

private theorem eventMass_fst {C D : Type} [Fintype C] [Fintype D]
    (ρ : Matrix (C × D) (C × D) ℂ) (c : C) :
    eventMass (fun a : C × D => (ρ a a).re) (fun a => a.1 = c) =
      (ρ.partialTraceRight c c).re := by
  classical
  exact FTQCLean.sum_diagonal_fst ρ c

private theorem eventMass_fiberwise {X Y : Type} [Fintype X] [Fintype Y]
    (w : X → ℝ) (f : X → Y) (P : Y → Prop) :
    eventMass (fun y => eventMass w (fun x => f x = y)) P =
      eventMass w (fun x => P (f x)) := by
  classical
  simpa [eventMass] using
    (Finset.sum_fiberwise_eq_sum_filter univ (univ.filter P) f w)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m r k : Nat}

abbrev OutputBasis (mask : ι → Labels m r) :=
  (CleanAddress mask → Bool) × (DirtyAddress mask → Bool)

/-- Logical outputs obtained by raw computational-basis readout and
recursive majority. The mask only selects a coordinate system in the matrix
and is not an input to majority. -/
noncomputable def decodedBorn (mask : ι → Labels m r)
    (ρ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ) (b : ι → Bool) : ℝ :=
  eventMass (fun a : OutputBasis mask => (ρ a a).re)
    (fun a => (fun i => Labels.majority ((basisPartition mask).symm a i)) = b)

/-- Once the retained marginal is the one induced by the ideal repetition law,
the quantum and classical parts of the readout proof compose. For a normalized
density matrix the value is its actual decoded Born probability. -/
theorem decodedBorn_eq_of_partialTrace_diagonal (hradius : 2 * k < m)
    {mask : ι → Labels m r} (hs : ∀ i, Labels.Sparse k (mask i))
    {ρ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ} (hρ : ρ.PosSemidef)
    {p : (ι → Bool) → ℝ}
    (hclean : ∀ c, (ρ.partialTraceRight c c).re =
      eventMass p (fun b => (basisPartition mask (repeated r b)).1 = c))
    (b : ι → Bool) : decodedBorn mask ρ b = p b := by
  unfold decodedBorn
  apply decodedLaw_eq_of_clean_marginal hradius hs
  · intro a
    exact hρ.diag_nonneg.1
  · intro y
    simp_rw [← basisPartition_clean_eq_iff]
    simp only [Equiv.apply_symm_apply]
    rw [eventMass_fst, hclean]

/-- The diagonal of the ideal state is the pushforward of its logical
Born law through the terminal repetition basis. No assumption is made
about its off-diagonal entries. -/
def IdealDiagonal (mask : ι → Labels m r)
    (ρ₀ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ) (p : (ι → Bool) → ℝ) : Prop :=
  ∀ a, (ρ₀ a a).re = eventMass p (fun b => basisPartition mask (repeated r b) = a)

/-- Equal reduced density matrices on the clean wires give equal
decoded output laws. This applies to coherent states; only the ideal
terminal repetition diagonal is prescribed. -/
theorem decodedBorn_eq_of_partialTrace_eq (hradius : 2 * k < m)
    {mask : ι → Labels m r} (hs : ∀ i, Labels.Sparse k (mask i))
    {ρ ρ₀ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ} (hρ : ρ.PosSemidef)
    {p : (ι → Bool) → ℝ} (hdiag : IdealDiagonal mask ρ₀ p)
    (htrace : ρ.partialTraceRight = ρ₀.partialTraceRight) (b : ι → Bool) :
    decodedBorn mask ρ b = p b := by
  apply decodedBorn_eq_of_partialTrace_diagonal hradius hs hρ _ b
  intro c
  rw [htrace, ← eventMass_fst]
  have hw : (fun a : OutputBasis mask => (ρ₀ a a).re) =
      fun a => eventMass p (fun b => basisPartition mask (repeated r b) = a) :=
    funext hdiag
  rw [hw]
  exact eventMass_fiberwise p (fun b => basisPartition mask (repeated r b)) (fun a => a.1 = c)

end

/-!
## Probabilistic accuracy conditional on the physical good-path invariant

This composes the bad-path counting and the actual terminal quantum
readout. The missing simulation obligation is explicit: for every good
physical path, produce a sparse support and prove equality of the
retained reduced density matrix with that of the ideal encoded output.
-/

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m r : Nat}

/-- Every normalized positive state gives a normalized logical outcome
law by computational-basis readout followed by recursive majority. -/
theorem decodedBorn_isProbDist (mask : ι → Labels m r)
    {ρ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace.re = 1) :
    IsProbDist (decodedBorn mask ρ) := by
  classical
  constructor
  · intro b
    exact Finset.sum_nonneg (fun a _ => hρ.diag_nonneg.1)
  · unfold decodedBorn eventMass
    let f (a : OutputBasis mask) : ι → Bool :=
      fun i => Labels.majority ((basisPartition mask).symm a i)
    have hm : (∑ b, ∑ a with f a = b, (ρ a a).re) = ∑ a, (ρ a a).re :=
      Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => mem_univ _) _
    have ht' : ∑ a, (ρ a a).re = 1 := by
      simpa only [Matrix.trace, Matrix.diag, Complex.re_sum] using ht
    simpa only [f] using hm.trans ht'

/-- A terminal density matrix together with the coordinate split chosen
by the proof. The actual decoded law is independent of whether the proof
restricts the chosen mask. -/
structure TerminalState (ι : Type) [Fintype ι] [DecidableEq ι] (m r : Nat) where
  mask : ι → Labels m r
  ρ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ
  positive : ρ.PosSemidef
  trace_one : ρ.trace.re = 1

noncomputable def TerminalState.out (s : TerminalState ι m r) : (ι → Bool) → ℝ :=
  decodedBorn s.mask s.ρ

theorem TerminalState.out_isProbDist (s : TerminalState ι m r) : IsProbDist s.out :=
  decodedBorn_isProbDist s.mask s.positive s.trace_one

variable {L ν : Type} [Fintype L] [DecidableEq L] [Fintype ν]

/-- At each realization of the physical fault set, select its actual
terminal state. The proof of goodness is per path; the input noise need
not be independent, nor are any accepted branches renormalized. -/
theorem probabilistic_accuracy_of_goodPath {width k d : Nat} (hradius : 2 * d < m)
    (loc : ν → Address width r ↪ L) {w : Finset L → ℝ} {η : ℝ}
    (hnoise : IsLocalStochastic w (fun _ => η))
    (terminal : Finset L → TerminalState ι m r)
    {ideal : (ι → Bool) → ℝ} (hideal : IsProbDist ideal)
    (hgood : ∀ φ, (∀ j, Labels.Sparse k (Address.faultLabels (loc j) φ)) →
      (∀ i, Labels.Sparse d ((terminal φ).mask i)) ∧
      ∃ (ρ₀ : Matrix (OutputBasis (terminal φ).mask) (OutputBasis (terminal φ).mask) ℂ),
        IdealDiagonal (terminal φ).mask ρ₀ ideal ∧
          (terminal φ).ρ.partialTraceRight = ρ₀.partialTraceRight) :
    statDist (fun b => ∑ φ, w φ * (terminal φ).out b) ideal ≤
      Fintype.card ν * bound width k η r := by
  classical
  let bad (φ : Finset L) := ∃ j, Labels.bad k (Address.faultLabels (loc j) φ) = true
  calc
    _ ≤ eventMass w bad := by
      let _ : DecidablePred bad := Classical.decPred bad
      unfold eventMass
      apply statDist_mixture_le hnoise.nonneg hnoise.sum_eq_one
        (fun φ => (terminal φ).out_isProbDist) hideal bad
      intro φ hφ
      have hgood' : ∀ j, Labels.Sparse k (Address.faultLabels (loc j) φ) := by
        intro j
        unfold Labels.Sparse
        cases hh : Labels.bad k (Address.faultLabels (loc j) φ)
        · rfl
        · exact (hφ ⟨j, hh⟩).elim
      obtain ⟨hs, ρ₀, hi, ht⟩ := hgood φ hgood'
      funext b
      exact decodedBorn_eq_of_partialTrace_eq hradius hs (terminal φ).positive hi ht b
    _ ≤ _ := badMass_of_stochastic loc hnoise

end

end FTQCLean.AharonovBenOr

end

end

/-!
## Sharpness of the repeated-address accounting

One physical wire is used at every virtual site. Even a Bernoulli
physical draw produces simultaneous marks everywhere, so any constant
virtual rate must have its full cardinality power at least the original
rate. The square-root loss for two overlapping windows is necessary.
-/

section

open Finset

namespace FTQCLean.AharonovBenOr.PhysicalClock

noncomputable section

def coin (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : FaultRecordLaw Unit Unit where
  joint F _ := faultWeight (fun _ => η) F
  rates _ := η
  joint_nonneg F _ := faultWeight_nonneg (fun _ => h₀) (fun _ => h₁) F
  stochastic := by
    simpa only [Fintype.sum_unique] using
      isLocalStochastic_faultWeight (p := fun _ : Unit => η) (fun _ => h₀) (fun _ => h₁)

variable (B : Type) [Fintype B] [DecidableEq B]

def shared (_ : B) : Option Unit := some ()

omit [DecidableEq B] in
theorem shared_count : ReuseLE (shared B) (Fintype.card B) := by
  rintro ⟨⟩
  simp [shared]

omit [DecidableEq B] in
theorem shared_request [Nonempty B] (F : Finset Unit) :
    univ ⊆ pull (shared B) F ↔ ({()} : Finset Unit) ⊆ F := by
  obtain ⟨b⟩ := ‹Nonempty B›
  constructor
  · intro h
    obtain ⟨⟨⟩, ha, _⟩ := (mem_pull _ _ b).mp (h (mem_univ _))
    exact singleton_subset_iff.mpr ha
  · intro h i _
    exact (mem_pull _ _ i).mpr ⟨(), singleton_subset_iff.mp h, rfl⟩

theorem reuse_sharp [Nonempty B] {η q : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (h : IsLocalStochastic (fun S =>
      ∑ o, (coin η h₀ h₁).pushJoint (fun F _ => pull (shared B) F) S o) (fun _ => q)) :
    η ≤ q ^ Fintype.card B := by
  have hh := h.sum_superset_le univ
  rw [FaultRecordLaw.sum_superset_pushJoint, prod_const, card_univ] at hh
  refine le_trans (le_of_eq ?_) hh
  have he := sum_faultWeight_superset (fun _ : Unit => η) {()}
  rw [prod_singleton] at he
  refine he.symm.trans ?_
  simp only [FaultRecordLaw.jointEventMass, sum_filter, Fintype.sum_unique,
    shared_request, coin]

theorem two_flags {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1) :
    ¬IsLocalStochastic (fun S => ∑ o, (coin η h₀.le h₁.le).pushJoint
      (fun F _ => pull (shared Bool) F) S o) (fun _ => η) := by
  intro h
  have he := reuse_sharp Bool h₀.le h₁.le h
  rw [Fintype.card_bool, sq] at he
  exact (not_lt.mpr he) (mul_lt_of_lt_one_right h₀ h₁)

end

end FTQCLean.AharonovBenOr.PhysicalClock

end

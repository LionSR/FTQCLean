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

/-- Pull a ket back along logical SUM. The decoded classical label is
the output label, so both normalization and ideal blocks use this
same inverse permutation. -/
def logicalSUMInput (ψ : R × Q → ℂ) (a : R × Q) : ℂ :=
  ψ (a.1, (a.2.1, a.2.2 - a.2.1))

local notation "Draw" => (Finset A × Ω)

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

variable {L ν : Type} [Fintype L] [DecidableEq L] [Fintype ν]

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

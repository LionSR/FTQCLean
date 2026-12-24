/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.SUMInstrument
import QICLean.Analysis.TraceNorm.Variational

/-!
# Trace error of the paired recovery

The shared clock of the input corrections and the SUM, and the trace error of the recovery in terms
of the probability of bad events.
-/

/-!
## Unconditional trace error from recovery event mass

Environment ports are traced inside each coherent branch. Different true
reports and classical fault patterns are then summed, not postselected.
A positive bad-event operator has trace norm equal to its trace.
-/

section

open Matrix
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr

noncomputable section

/-- The reduced matrix of one ket, with an explicit finite environment. -/
def recoveryReduced {X E : Type*} [Fintype E] (v : X → E → ℂ) : Matrix X X ℂ :=
  ∑ e, vecMulVec (fun x => v x e) (fun x => star (v x e))

@[simp]
theorem recoveryReduced_apply {X E : Type*} [Fintype E] (v : X → E → ℂ) (i j : X) :
    recoveryReduced v i j = ∑ e, v i e * star (v j e) := by
  simp [recoveryReduced, Matrix.sum_apply, vecMulVec]

theorem recoveryReduced_posSemidef {X E : Type*} [Fintype E]
    (v : X → E → ℂ) : (recoveryReduced v).PosSemidef :=
  Matrix.posSemidef_sum _ fun e _ => Matrix.posSemidef_vecMulVec_self_star (fun x => v x e)

theorem recoveryReduced_trace {X E : Type*} [Fintype X] [Fintype E] (v : X → E → ℂ) :
    (recoveryReduced v).trace = ∑ x, ∑ e, star (v x e) * v x e := by
  simp only [Matrix.trace, Matrix.diag_apply, recoveryReduced_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Summing quantum outputs for a classical event retains positivity
while retaining the off-diagonal entries inside each branch. -/
theorem recoveryEvent_posSemidef {X P : Type*}
    (a : Finset P) (F : P → Matrix X X ℂ) (hF : ∀ t ∈ a, (F t).PosSemidef) :
    (∑ t ∈ a, F t).PosSemidef :=
  Matrix.posSemidef_sum a hF

theorem recoveryTraceNorm_of_posSemidef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) : traceNorm A = A.trace.re := by
  rw [traceNorm_eq_re_trace_abs, CFC.abs_of_nonneg A (nonneg_iff_posSemidef.mpr hA)]

/-- A trace-one ideal output plus a positive residual of mass `β` has
trace distance at most `β`, i.e. trace norm error at most `2 * β`. -/
theorem recoveryTraceNorm_of_bad {d : ℕ} (ρ B : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hB : B.PosSemidef)
    (β : ℝ) (hβ : B.trace.re = β) :
    traceNorm (((1 - (β : ℂ)) • ρ + B) - ρ) ≤ 2 * β := by
  have hn : 0 ≤ β := by
    rw [← hβ, ← recoveryTraceNorm_of_posSemidef B hB]
    exact traceNorm_nonneg _
  have hid : ((1 - (β : ℂ)) • ρ + B) - ρ = (-(β : ℂ)) • ρ + B := by
    simp only [sub_smul, one_smul, neg_smul]
    abel
  rw [hid]
  calc
    _ ≤ traceNorm ((-(β : ℂ)) • ρ) + traceNorm B := traceNorm_add_le _ _
    _ = _ := by
      rw [traceNorm_smul, recoveryTraceNorm_of_posSemidef ρ hρ,
        recoveryTraceNorm_of_posSemidef B hB, hρtr, hβ, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hn, Complex.one_re, mul_one, two_mul]

/-- Convert a certified good-event weight into a bound for the full
output. No condition is imposed on the states in the complement. -/
theorem recoveryTraceNorm_of_goodEvent {d : ℕ} {P : Type*}
    (a good : Finset P) (hg : good ⊆ a)
    (F : P → Matrix (Fin d) (Fin d) ℂ) (hF : ∀ t ∈ a, (F t).PosSemidef)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hfull : (∑ t ∈ a, F t).trace = 1)
    (g : ℝ) (hgood : (∑ t ∈ good, F t) = (g : ℂ) • ρ) :
    traceNorm ((∑ t ∈ a, F t) - ρ) ≤ 2 * (1 - g) := by
  classical
  let B := ∑ t ∈ a \ good, F t
  have hB : B.PosSemidef :=
    recoveryEvent_posSemidef _ F fun t ht => hF t (Finset.mem_sdiff.mp ht).1
  have hs : B + ∑ t ∈ good, F t = ∑ t ∈ a, F t := Finset.sum_sdiff hg
  rw [hgood] at hs
  have hBt : B.trace.re = 1 - g := by
    have H := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A.trace.re) hs
    change (B + (g : ℂ) • ρ).trace.re = _ at H
    rw [Matrix.trace_add, Matrix.trace_smul, hfull, hρtr, smul_eq_mul, mul_one,
      Complex.add_re, Complex.ofReal_re, Complex.one_re] at H
    linarith
  rw [← hs, add_comm B, show (g : ℂ) = 1 - ((1 - g : ℝ) : ℂ) by push_cast; ring]
  exact recoveryTraceNorm_of_bad ρ B hρ hρtr hB (1 - g) hBt

/-- Trace normalization controls the coefficient of an exact ideal
term even when the remaining contribution is a signed operator.
The error bound here uses its trace norm, not its trace mass. -/
theorem recoveryTraceNorm_of_signedRemainder {d : ℕ} (F ρ B : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hFtr : F.trace = 1)
    (a : ℂ) (hF : F = a • ρ + B) : traceNorm (F - ρ) ≤ 2 * traceNorm B := by
  have ht : 1 = a + B.trace := by rw [← hFtr, hF, trace_add, trace_smul, hρtr, smul_eq_mul, mul_one]
  have hc : a - 1 = -B.trace := by rw [ht]; ring
  have htrace : ‖B.trace‖ ≤ traceNorm B := by
    have H := norm_trace_conjTranspose_mul_unitary_le B (U := 1) (one_mem _)
    rw [Matrix.mul_one, trace_conjTranspose] at H
    simpa using H
  have hrepr : F - ρ = (a - 1) • ρ + B := by
    rw [hF, sub_smul, one_smul]
    abel
  rw [hrepr]
  calc
    _ ≤ traceNorm ((a - 1) • ρ) + traceNorm B := traceNorm_add_le _ _
    _ = ‖B.trace‖ + traceNorm B := by
      rw [traceNorm_smul, recoveryTraceNorm_of_posSemidef ρ hρ, hρtr, Complex.one_re,
        hc, norm_neg, mul_one]
    _ ≤ _ := by linarith

end

end FTQCLean.AharonovBenOr

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open QuantumCircuit FeedbackGate AddressedFaultSupport
open JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Record" => Raw I p
local notation "Ports" => PrivateReports.Site I p

noncomputable local instance outputEnvFintype : Fintype Env := inferInstance

/-- An equivalence for gathering the three discarded workspaces while
keeping the logical word and the external reference as matrix indices. -/
def recoveryOutputOrder (R : Type) :
    (R × W) × ((Env × Env) × Env × Env) ≃ (((R × (Env × Env)) × Env) × Output I p) where
  toFun y := (((y.1.1, y.2.1), y.2.2.1), outputSplit.symm (y.1.2, y.2.2.2))
  invFun y := ((y.1.1.1, (outputSplit y.2).1), (y.1.1.2, y.1.2, (outputSplit y.2).2))
  left_inv := by
    rintro ⟨⟨r, x⟩, u, t, v⟩
    simp
  right_inv := by
    rintro ⟨⟨⟨r, u⟩, t⟩, y⟩
    simp

/-- The full logical/reference matrix produced by the actual clean
terminal pair on a particular subnormalized outcome. -/
noncomputable def recoveryOutputMatrix {R X : Type}
    (i : X ≃ R × W) (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (bTX bTZ : W)
    (w : (R × Env) × Output I p → ℂ) : Matrix X X ℂ :=
  let out := cleanWeylKet B C qX qZ sX sZ c bTX bTZ (keepBothEarlier w)
  recoveryReduced fun x y => out (recoveryOutputOrder R (i x, y))

theorem recoveryOutputMatrix_entry {R X : Type}
    (i : X ≃ R × W) (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (bTX bTZ : W)
    (w : (R × Env) × Output I p → ℂ) (x y : X) :
    recoveryOutputMatrix i B C qX qZ sX sZ c bTX bTZ w x y =
      recoveryTraceEntry B C qX qZ sX sZ c bTX bTZ w (i x).1 (i y).1 (i x).2 (i y).2 := by
  rw [recoveryOutputMatrix, recoveryReduced_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := Env) (α₂ := Env),
    recoveryTraceEntry, recoveryOutputOrder, Equiv.coe_fn_mk]

theorem recoveryOutputMatrix_posSemidef {R X : Type}
    (i : X ≃ R × W) (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (bTX bTZ : W)
    (w : (R × Env) × Output I p → ℂ) :
    (recoveryOutputMatrix i B C qX qZ sX sZ c bTX bTZ w).PosSemidef := by
  unfold recoveryOutputMatrix
  exact recoveryReduced_posSemidef _

theorem recoveryOutputMatrix_trace {R X : Type} [Fintype R] [Fintype X]
    (i : X ≃ R × W) (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (bTX bTZ : W)
    (w : (R × Env) × Output I p → ℂ) :
    (recoveryOutputMatrix i B C qX qZ sX sZ c bTX bTZ w).trace = jointPair w w := by
  classical
  let out := cleanWeylKet B C qX qZ sX sZ c bTX bTZ (keepBothEarlier w)
  let f (z : (((R × (Env × Env)) × Env) × Output I p)) := star (out z) * out z
  rw [← cleanWeylKet_stitched_jointPair B C qX qZ sX sZ c bTX bTZ w w]
  unfold recoveryOutputMatrix
  rw [recoveryReduced_trace]
  change (∑ x : X, ∑ y : (Env × Env) × Env × Env, f (recoveryOutputOrder R (i x, y))) =
    jointPair out out
  let a := (i.prodCongr (Equiv.refl ((Env × Env) × Env × Env))).trans (recoveryOutputOrder R)
  calc
    _ = ∑ z, f (a z) := (Fintype.sum_prod_type (fun z => f (a z))).symm
    _ = ∑ z, f z := Equiv.sum_comp a f
    _ = _ := Fintype.sum_prod_type f

/-- An unconditional trace-norm guarantee for a whole normalized
stochastic draw, not merely its good branch. This still assumes complete
conditional instruments, common code support and a clean terminal pair. -/
theorem stochasticRecovery_traceNorm_le {R P K L J M : Type} {d : ℕ}
    [Fintype R] [Fintype K] [Fintype L] [Fintype J] [Fintype M]
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports} (i : Fin d ≃ R × W)
    (HX : P → K → ExtractionHistory sX p)
    (TX : P → L → TailHistory B qX sX.order waitsX)
    (HZ : P → K × L → J → ExtractionHistory sZ p)
    (TZ : P → K × L → M → TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ bTX bTZ : W)
    (a good : Finset P) (hsub : good ⊆ a) (weight : P → ℝ)
    (hw : ∀ t ∈ a, 0 ≤ weight t) (hnorm : ∑ t ∈ a, weight t = 1)
    (hA : ∀ t ∈ a, ∑ k, (evalHistory (HX t k).steps)ᴴ * evalHistory (HX t k).steps = 1)
    (hT : ∀ t ∈ a, ∑ l, (evalHistory (TX t l).steps)ᴴ * evalHistory (TX t l).steps = 1)
    (hD : ∀ t ∈ a, ∀ kl, ∑ j,
      (evalHistory (HZ t kl j).steps)ᴴ * evalHistory (HZ t kl j).steps = 1)
    (hE : ∀ t ∈ a, ∀ kl, ∑ m,
      (evalHistory (TZ t kl m).steps)ᴴ * evalHistory (TZ t kl m).steps = 1)
    (hg : ∀ t ∈ good, ∀ (kl : K × L) (jm : J × M),
      (historyMasks (HX t kl.1) (TX t kl.2) (HZ t kl jm.1) (TZ t kl jm.2)).Good e z qX qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hunit : jointPair ψ ψ = 1) :
    let w (t : P) (kl : K × L) (jm : J × M) (rs : Record × Record) :=
      (Real.sqrt (weight t) : ℂ) • historyOutcome (HX t kl.1) (TX t kl.2) (HZ t kl jm.1)
        (TZ t kl jm.2) c bX bZ rs (dataWeyl e z ψ)
    let F (t : P) := ∑ kl : K × L, ∑ jm : J × M, ∑ rs : Record × Record,
      recoveryOutputMatrix i B C qX qZ sX sZ c bTX bTZ (w t kl jm rs)
    let ρ := vecMulVec (ψ ∘ i) (fun x => star (ψ (i x)))
    traceNorm ((∑ t ∈ a, F t) - ρ) ≤ 2 * (1 - ∑ t ∈ good, weight t) := by
  classical
  intro w F ρ
  have hρtr : ρ.trace = 1 := by
    rw [← hunit]
    change (∑ x, ψ (i x) * star (ψ (i x))) = jointPair ψ ψ
    simp_rw [mul_comm (ψ _)]
    let f (y : R × W) := star (ψ y) * ψ y
    calc
      _ = ∑ y, f y := Equiv.sum_comp i f
      _ = _ := Fintype.sum_prod_type f
  refine recoveryTraceNorm_of_goodEvent a good hsub F ?_ ρ
    (posSemidef_vecMulVec_self_star (ψ ∘ i)) hρtr ?_ _ ?_
  · intro t _
    exact posSemidef_sum _ fun kl _ => posSemidef_sum _ fun jm _ => posSemidef_sum _ fun rs _ =>
      recoveryOutputMatrix_posSemidef i B C qX qZ sX sZ c bTX bTZ (w t kl jm rs)
  · simp only [F, Matrix.trace_sum, recoveryOutputMatrix_trace]
    have H := physicalPattern_event_jointPair B C c bX bZ
      (fun t k => evalHistory (HX t k).steps) (fun t l => evalHistory (TX t l).steps)
      (fun t kl j => evalHistory (HZ t kl j).steps) (fun t kl m => evalHistory (TZ t kl m).steps)
      a weight hw hA hT hD hE (dataWeyl e z ψ) (dataWeyl e z ψ)
    rw [dataWeyl_jointPair, hunit, hnorm, Complex.ofReal_one, mul_one] at H
    exact H
  · ext x y
    simp only [F, ρ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec,
      Function.comp_apply, recoveryOutputMatrix_entry]
    exact stochasticGoodRecovery_traceEntry HX TX HZ TZ c e z bX bZ bTX bTZ
      good weight (fun t ht => hw t (hsub ht)) (fun t ht => hA t (hsub ht))
      (fun t ht => hT t (hsub ht)) (fun t ht => hD t (hsub ht)) (fun t ht => hE t (hsub ht))
      hg hB hC ψ hψ hF hunit (i x).1 (i y).1 (i x).2 (i y).2

end FTQCLean.AharonovBenOr.RecoveryFaultSets

end

/-!
## Physical recovery error from an owned fault law

The external fault draw and classical side record index complete
instruments. A native recovery's internal Kraus labels and final
syndrome records are summed inside each instrument, not resampled from
the external record. A single physical fault law determines both the
unconditional quantum output and the coarse bad event.
-/

section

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

end

/-!
## Shared input-correction and transversal SUM clock

The two recoveries and the transversal gate each have their own physical
occurrences. A single embedding into the underlying fault draw separates
ownership, but does not impose any independence on the three restrictions.
-/

section

open Finset Matrix
open scoped BigOperators Matrix

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport RecoveryFaultSets
open NativeKrausPattern (selected)

variable {I L : Type} [Fintype I] [DecidableEq I]

variable {p : ℕ} [Fact p.Prime]

/-- An incoming pair uses two independently specified schedules. -/
abbrev IncomingClock (s : Bool → OwnedRecovery.NativeSchedule I p) :=
  Σ i, (s i).Clock

/-- This records the actual repeated occurrences, including repeated
uses of one column at distinct times. -/
abbrev SUMClock (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime]
    (order : List I) :=
  Fin (addressedSUM (p := p) order).length

/-- The order on either local clock is unchanged by ownership. -/
abbrev PairedClock (s : Bool → OwnedRecovery.NativeSchedule I p) (order : List I) :=
  IncomingClock s ⊕ SUMClock I p order

variable {s : Bool → OwnedRecovery.NativeSchedule I p} {order : List I}

def incomingEmbedding (clock : PairedClock s order ↪ L) : IncomingClock s ↪ L :=
  ⟨fun u => clock (Sum.inl u), fun _ _ h => Sum.inl.inj (clock.injective h)⟩

def sumEmbedding (clock : PairedClock s order ↪ L) : SUMClock I p order ↪ L :=
  ⟨fun u => clock (Sum.inr u), fun _ _ h => Sum.inr.inj (clock.injective h)⟩

noncomputable def pairedIncoming (clock : PairedClock s order ↪ L) :
    OwnedRecovery (fun j => (s j).Clock) L I :=
  OwnedRecovery.ofNativeEmbedding s (incomingEmbedding clock)

theorem incoming_tag (clock : PairedClock s order ↪ L) (j : Bool) (u : (s j).Clock) :
    (pairedIncoming clock).tag j u = clock (Sum.inl ⟨j, u⟩) :=
  rfl

theorem input_sum_ne (clock : PairedClock s order ↪ L) (j : Bool) (u : (s j).Clock)
    (v : SUMClock I p order) : (pairedIncoming clock).tag j u ≠ sumEmbedding clock v := by
  intro h
  have he : clock (Sum.inl ⟨j, u⟩) = clock (Sum.inr v) := h
  have hh := clock.injective he
  cases hh

variable [DecidableEq L]

/-- The two incoming masks are computed from the same raw draw.
No terminal filter or measured record enters this definition. -/
noncomputable def incomingMasks (clock : PairedClock s order ↪ L) (j : Bool)
    (F : Finset L) : RecoveryMasks I :=
  RecoveryMasks.ofOccurrences ((pairedIncoming clock).footprint j) ((pairedIncoming clock).draw j F)

theorem incoming_good (clock : PairedClock s order ↪ L) (j : Bool) {F : Finset L}
    (h : j ∉ (pairedIncoming clock).badParents F) :
    (incomingMasks clock j F).Fits (s j).ditInput (s j).phaseInput
      (s j).ditRadius (s j).phaseRadius :=
  (RecoveryMasks.mem_certifiedPatterns.mp
    ((pairedIncoming clock).good_of_not_mem_badParents h)).2

/-- Explicitly restrict the marked draw to SUM occurrences. -/
def sumDraw (clock : PairedClock s order ↪ L) (F : Finset L) : Finset (SUMClock I p order) :=
  Finset.univ.filter fun k => sumEmbedding clock k ∈ F

@[simp] theorem mem_sumDraw (clock : PairedClock s order ↪ L) {F : Finset L}
    {k : SUMClock I p order} :
    k ∈ sumDraw clock F ↔ sumEmbedding clock k ∈ F := by
  simp [sumDraw]

/-- Later gate faults are charged by column, not by port or Kraus label. -/
def sumDrawColumns (clock : PairedClock s order ↪ L) (F : Finset L) : Finset I :=
  (sumDraw clock F).biUnion fun k => (addressedSUM (p := p) order)[k].ports.image Prod.snd

theorem sumDraw_singleton_gate (clock : PairedClock s order ↪ L) (i : SUMClock I p order) :
    sumDraw clock {sumEmbedding clock i} = {i} := by
  ext j
  rw [mem_sumDraw, mem_singleton, mem_singleton]
  exact ⟨fun h => (sumEmbedding clock).injective h, congrArg (sumEmbedding clock)⟩

theorem sumDraw_singleton_input (clock : PairedClock s order ↪ L) (b : Bool) (u : (s b).Clock) :
    sumDraw clock {(pairedIncoming clock).tag b u} = ∅ := by
  ext i
  simp only [mem_sumDraw, mem_singleton, notMem_empty, iff_false]
  exact (input_sum_ne clock b u i).symm

/-- A single SUM fault is charged to exactly one physical column,
even though it can change both addressed wires at that column. -/
theorem sumDrawColumns_singleton_gate (clock : PairedClock s order ↪ L)
    (i : SUMClock I p order) :
    ∃ h : i.val < order.length, sumDrawColumns clock {sumEmbedding clock i} = {order[i.val]} := by
  obtain ⟨h, he⟩ := addressedSUM_portColumn (p := p) order i.val i.isLt
  refine ⟨h, ?_⟩
  rw [sumDrawColumns, sumDraw_singleton_gate]
  ext j
  simp only [Finset.mem_biUnion, mem_singleton, exists_eq_left]
  change j ∈ (addressedSUM (p := p) order)[i.val].ports.image Prod.snd ↔ _
  rw [he, mem_singleton]

theorem sumDrawColumns_mono (clock : PairedClock s order ↪ L) {F G : Finset L} (h : F ⊆ G) :
    sumDrawColumns clock F ⊆ sumDrawColumns clock G := by
  apply Finset.biUnion_subset_biUnion_of_subset_left
  intro k hk
  exact (mem_sumDraw clock).mpr (h ((mem_sumDraw clock).mp hk))

theorem native_columns_from_pairedClock (clock : PairedClock s order ↪ L)
    (F : Finset L) {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (hmark : ∀ i, P.marked i = true ↔ sumEmbedding clock i ∈ F) :
    nativeSUMColumns P = sumDrawColumns clock F := by
  ext i
  simp only [nativeSUMColumns, sumDrawColumns, Finset.mem_biUnion,
    NativeKrausPattern.mem_selected, mem_sumDraw, hmark]

/-- The physical residual supplied to the clean-terminal theorem.
The same conservative column union is used for both blocks. -/
noncomputable def pairedResidual (clock : PairedClock s order ↪ L) (F : Finset L) : Finset I :=
  ((incomingMasks clock false F).terminal ∪ (incomingMasks clock true F).terminal) ∪
    sumDrawColumns clock F

theorem incomingTerminal_mono (clock : PairedClock s order ↪ L) (j : Bool) {F G : Finset L}
    (h : F ⊆ G) : (incomingMasks clock j F).terminal ⊆ (incomingMasks clock j G).terminal := by
  obtain ⟨hX, hT, hZ, hU⟩ := RecoveryMasks.ofOccurrences_mono ((pairedIncoming clock).footprint j)
    ((pairedIncoming clock).draw_mono j h)
  exact union_subset_union (union_subset_union (union_subset_union hX hT) hZ) hU

theorem pairedResidual_mono (clock : PairedClock s order ↪ L) {F G : Finset L} (h : F ⊆ G) :
    pairedResidual clock F ⊆ pairedResidual clock G :=
  union_subset_union
    (union_subset_union (incomingTerminal_mono clock false h) (incomingTerminal_mono clock true h))
    (sumDrawColumns_mono clock h)

/-- The terminal support test is separated from code distance and the
encoding support hypotheses, which do not depend on the draw. -/
def TerminalBlock.Nominal {Q : Type} (b : TerminalBlock I p)
    (C : Q → (I → ZMod p) → ℂ) : Prop :=
  b.Fits ∅ C

theorem TerminalBlock.fits_of_nominal {Q : Type} (b : TerminalBlock I p)
    {C : Q → (I → ZMod p) → ℂ} {D : Finset I} (h : b.Nominal C)
    (hX : D.card ≤ b.bitRadius) (hZ : D.card ≤ b.phaseRadius) : b.Fits D C :=
  ⟨hX, hZ, h.bitDistance, h.phaseDistance, h.bitSupport, h.phaseSupport⟩

/-- One conservative threshold on the residual is equivalent to all
four terminal cardinality tests, without shrinking the actual set. -/
def terminalBudget (c d : TerminalBlock I p) : ℕ :=
  min (min c.bitRadius c.phaseRadius) (min d.bitRadius d.phaseRadius)

theorem both_fit {Q : Type} (c d : TerminalBlock I p) {C : Q → (I → ZMod p) → ℂ}
    {D : Finset I} (hc : c.Nominal C) (hd : d.Nominal C)
    (h : D.card ≤ terminalBudget c d) : c.Fits D C ∧ d.Fits D C := by
  simp only [terminalBudget, le_min_iff] at h
  exact ⟨c.fits_of_nominal hc h.1.1 h.1.2, d.fits_of_nominal hd h.2.1 h.2.2⟩

/-- A single event for the whole rectangle; failure need not mean
logical corruption. Its definition involves only the physical draw. -/
noncomputable def PairedBad (clock : PairedClock s order ↪ L) (b : ℕ) (F : Finset L) : Prop :=
  (pairedIncoming clock).badParents F ≠ ∅ ∨ b < (pairedResidual clock F).card

theorem pairedBad_mono (clock : PairedClock s order ↪ L) (b : ℕ) {F G : Finset L} (h : F ⊆ G) :
    PairedBad clock b F → PairedBad clock b G := by
  rintro (hin | hout)
  · apply Or.inl
    intro he
    apply hin
    ext j
    simp only [notMem_empty, iff_false]
    intro hj
    have hm := (pairedIncoming clock).badParents_mono h hj
    simp only [he, notMem_empty] at hm
  · exact Or.inr (hout.trans_le (card_le_card (pairedResidual_mono clock h)))

theorem paired_good (clock : PairedClock s order ↪ L) {b : ℕ} {F : Finset L}
    (h : ¬ PairedBad clock b F) :
    (∀ j, (incomingMasks clock j F).Fits (s j).ditInput (s j).phaseInput
      (s j).ditRadius (s j).phaseRadius) ∧ (pairedResidual clock F).card ≤ b := by
  constructor
  · intro j
    apply incoming_good
    intro hj
    exact h (Or.inl (ne_empty_of_mem hj))
  · exact Nat.le_of_not_gt fun hlt => h (Or.inr hlt)

/-- Instantiate the native SUM instrument rather than just assuming
its support ledger. The supplied replacement family is complete on
each marked location of the original draw. -/
def ownedSUMPattern (clock : PairedClock s order ↪ L) (F : Finset L)
    {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]
    (replacement : (i : SUMClock I p order) → K i → Matrix (WordPair I p) (WordPair I p) ℂ)
    (supported : ∀ i k, replacement i k ∈
      ManyBody.supportedOperators (fun _ : Wire I => ZMod p) (addressedSUM (p := p) order)[i].ports)
    (complete : ∀ i, sumEmbedding clock i ∈ F →
      ∑ k, (replacement i k)ᴴ * replacement i k = 1) :
    NativeKrausPattern (addressedSUM (p := p) order) K :=
  NativeKrausPattern.fromDraw (sumEmbedding clock) F replacement supported complete

@[simp] theorem ownedSUMPattern_columns (clock : PairedClock s order ↪ L) (F : Finset L)
    {K : SUMClock I p order → Type} [∀ i, Fintype (K i)] (replacement supported complete) :
    nativeSUMColumns (ownedSUMPattern clock F (K := K) replacement supported complete) =
      sumDrawColumns clock F :=
  native_columns_from_pairedClock clock F _ fun i =>
    NativeKrausPattern.fromDraw_marked (sumEmbedding clock) F replacement supported complete i

theorem actual_terminalFits_of_good {Q : Type} (clock : PairedClock s order ↪ L) {F : Finset L}
    {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (hmark : ∀ i, P.marked i = true ↔ sumEmbedding clock i ∈ F)
    (c d : TerminalBlock I p) {C : Q → (I → ZMod p) → ℂ}
    (hc : c.Nominal C) (hd : d.Nominal C)
    (h : ¬ PairedBad clock (terminalBudget c d) F) :
    let D := (incomingMasks clock false F).terminal ∪ (incomingMasks clock true F).terminal
    c.Fits (D ∪ nativeSUMColumns P) C ∧ d.Fits (D ∪ nativeSUMColumns P) C := by
  rw [native_columns_from_pairedClock clock F P hmark]
  exact both_fit c d hc hd (paired_good clock h).2

/-- For either incoming block, the exact native coverage certificate
for this clock supplies correctness budgets for every internal label,
not merely for the most likely final syndrome. -/
theorem paired_incoming_good_history {Ω A T B V : Type}
    [Fintype A] [Fintype T] [Fintype B] [Fintype V]
    (clock : PairedClock s order ↪ L) (j : Bool)
    (M : OwnedRecoveryInstrument (s j) L Ω A T B V)
    (hM : M.MatchesDraw s (incomingEmbedding clock) j)
    (e z : RepeatedExtraction.Word I p)
    (he : wordSupport e ⊆ (s j).ditInput)
    (hz : wordSupport z ⊆ (s j).phaseInput)
    {b : ℕ} {x : Finset L × Ω} (hx : ¬ PairedBad clock b x.1) (kl : A × T) (mu : B × V) :
    (historyMasks (M.ditExtract x kl.1) (M.ditTail x kl.2)
      (M.phaseExtract x kl mu.1) (M.phaseTail x kl mu.2)).Good e z
        (s j).ditRadius (s j).phaseRadius := by
  apply M.good_history s (incomingEmbedding clock) j hM e z he hz _ kl mu
  intro hj
  exact hx (Or.inl (ne_empty_of_mem hj))

section Witnesses

variable [Fintype L]

/-- Minimal conservative failures on the original clock. This is
one family of witnesses for the whole rectangle, not a product of
three marginal failure probabilities. -/
noncomputable def pairedWitnesses (clock : PairedClock s order ↪ L) (b : ℕ) :
    Finset (Finset L) := by
  classical
  exact Finset.univ.filter fun F => PairedBad clock b F ∧
    ∀ G ∈ F.powerset.erase F, ¬ PairedBad clock b G

theorem mem_pairedWitnesses (clock : PairedClock s order ↪ L) (b : ℕ) {F : Finset L} :
    F ∈ pairedWitnesses clock b ↔ PairedBad clock b F ∧
      ∀ G ⊂ F, ¬ PairedBad clock b G := by
  classical
  simp only [pairedWitnesses, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, Finset.mem_powerset]
  constructor
  · rintro ⟨hb, hm⟩
    exact ⟨hb, fun G hG => hm G ⟨hG.ne, hG.subset⟩⟩
  · rintro ⟨hb, hm⟩
    exact ⟨hb, fun G hG => hm G (Finset.ssubset_iff_subset_ne.mpr ⟨hG.2, hG.1⟩)⟩

theorem pairedWitness_exists (clock : PairedClock s order ↪ L) (b : ℕ) (F : Finset L)
    (h : PairedBad clock b F) : ∃ G ∈ pairedWitnesses clock b, G ⊆ F := by
  classical
  revert h
  refine Finset.strongInductionOn F ?_
  intro F ih h
  by_cases hm : F ∈ pairedWitnesses clock b
  · exact ⟨F, hm, Subset.rfl⟩
  · have hn : ¬ ∀ G ⊂ F, ¬ PairedBad clock b G :=
      fun ha => hm ((mem_pairedWitnesses clock b).mpr ⟨h, ha⟩)
    obtain ⟨G, hG⟩ := not_forall.mp hn
    have hGF : G ⊂ F := by
      by_contra hneg
      exact hG (fun hg => (hneg hg).elim)
    have hb : PairedBad clock b G := not_not.mp fun hneg => hG (fun _ => hneg)
    obtain ⟨H, hw, hH⟩ := ih G hGF hb
    exact ⟨H, hw, hH.trans hGF.subset⟩

theorem pairedBad_iff_witness (clock : PairedClock s order ↪ L) (b : ℕ) (F : Finset L) :
    PairedBad clock b F ↔ ∃ G ∈ pairedWitnesses clock b, G ⊆ F := by
  constructor
  · exact pairedWitness_exists clock b F
  · rintro ⟨G, hg, hGF⟩
    exact pairedBad_mono clock b hGF ((mem_pairedWitnesses clock b).mp hg).1

/-- Count the exact flag using one correlated distribution of the
original draw and its external information. -/
theorem pairedBadMass_le {Ω : Type} [Fintype Ω] (a : FTQCLean.FaultRecordLaw L Ω)
    (clock : PairedClock s order ↪ L) (b : ℕ) :
    a.jointEventMass (fun F _ => PairedBad clock b F) ≤ a.budget (pairedWitnesses clock b) := by
  classical
  refine (a.jointEventMass_le_marginal _ (PairedBad clock b) (fun _ _ _ h => h)).trans ?_
  exact a.stochastic.sum_le_sum_of_exists_subset _ _ (pairedWitness_exists clock b)

/-- The good weight is the old joint law restricted to passing draws.
This is the coefficient that the coherent output assembly must retain. -/
noncomputable def pairedGoodWeight {Ω : Type} [Fintype Ω] (a : FTQCLean.FaultRecordLaw L Ω)
    (clock : PairedClock s order ↪ L) (b : ℕ) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : Finset L × Ω => ¬ PairedBad clock b x.1),
    a.pairWeight x

theorem one_sub_pairedGoodWeight {Ω : Type} [Fintype Ω] (a : FTQCLean.FaultRecordLaw L Ω)
    (clock : PairedClock s order ↪ L) (b : ℕ) :
    1 - pairedGoodWeight a clock b = a.jointEventMass (fun F _ => PairedBad clock b F) := by
  classical
  simpa only [pairedGoodWeight, not_not] using
    (a.one_sub_pairWeight (fun F _ => ¬ PairedBad clock b F))

theorem pairedGoodWeight_ge {Ω : Type} [Fintype Ω] (a : FTQCLean.FaultRecordLaw L Ω)
    (clock : PairedClock s order ↪ L) (b : ℕ) :
    1 - a.budget (pairedWitnesses clock b) ≤ pairedGoodWeight a clock b := by
  have hh := pairedBadMass_le a clock b
  rw [← one_sub_pairedGoodWeight a clock b] at hh
  linarith

end Witnesses

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

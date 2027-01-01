/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Rounds

/-!
# The outcome law of computations whose gates depend on outcomes

In a computation by teleportations a gate can depend on earlier outcomes: the correction after a
teleported `T` gate is a Clifford gate that depends on the Bell record. `CircuitExactOutput`
describes every branch of such a computation. Here the branches are added up, and the result is the
outcome law of the whole computation.

## Main statements

* `ConstantOverheadProtocol.AdaptiveRun`: a computation with the noise `e`, whose gates, faults and
  readout may depend on earlier outcomes. `ConstantOverheadProtocol.exists_adaptiveRun`: there is
  one for every causal choice of the gates.
* `ConstantOverheadProtocol.recOut`, `ConstantOverheadProtocol.recDecode`: the decoded outcomes that
  the controller computes from the record alone.
  `ConstantOverheadProtocol.AdaptiveRun.out_eq_recOut` and
  `ConstantOverheadProtocol.decodeOut_eq_recDecode`: they are those of the model.
* `ConstantOverheadProtocol.AdaptiveRun.law`: its outcome law.
  `ConstantOverheadProtocol.AdaptiveRun.sum_law`: it is a probability law.
* `ConstantOverheadProtocol.AdaptiveRun.law_eq`: it is the ideal law, if the output is exact under
  the noise.
* `ConstantOverheadProtocol.AdaptiveRun.sum_abs_mean_law_le`: if the output is exact except with
  probability `ε`, then the mean law is within total variation distance `ε` of the ideal law.
* `ConstantOverheadProtocol.IsCausal`, `ConstantOverheadProtocol.Strategy`: errors that depend on
  earlier outcomes. `ConstantOverheadProtocol.AdaptiveRun.sum_abs_mean_strategy_le`: the mean law
  for an adversary that chooses such errors at the faulty locations.

## Restrictions

`ConstantOverheadProtocol.AdaptiveRun.HasIdealLaw` is a hypothesis on the choice of the gates: on
every record that the noise can cause they correct the logical Pauli operators of the Bell outcomes,
so that the ideal readout has the same law. Every circuit has such a choice, by a controller that
knows only the outcomes, see `ConstantOverheadProtocol.Compiled.exists_controller` and
`MagicRealize.IsEncoder.exists_compiled`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Main Theorem and Sections 3–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule

namespace ConstantOverheadProtocol

section Adaptive

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D : ℕ}

/-- The outcomes of the round `t` and of the teleportation after it: those of the checks, and the
Bell record. -/
abbrev RoundRec (β Q Cp Cb : Type) (act : ℕ → β → Prop) (t : ℕ) : Type :=
  ((β × Cp → F2) × (β × Cb → F2)) ×
    (({b // act t b} × Q → F2) × ({b // act t b} × Q → F2))

/-- The outcomes of a computation of `D` rounds. -/
abbrev Record (β Q Cp Cb : Type) (act : ℕ → β → Prop) (D : ℕ) : Type :=
  ∀ t : Fin D, RoundRec β Q Cp Cb act t

/-- The outcomes of the `X`-type checks in a record. -/
def recP {act : ℕ → β → Prop} (r : Record β Q Cp Cb act D) (t : ℕ) : β × Cp → F2 :=
  if h : t < D then (r ⟨t, h⟩).1.1 else 0

/-- The outcomes of the `Z`-type checks in a record. -/
def recB {act : ℕ → β → Prop} (r : Record β Q Cp Cb act D) (t : ℕ) : β × Cb → F2 :=
  if h : t < D then (r ⟨t, h⟩).1.2 else 0

/-- The first half of the Bell record of a step. -/
def recX {act : ℕ → β → Prop} (r : Record β Q Cp Cb act D) (t : ℕ) : {b // act t b} × Q → F2 :=
  if h : t < D then (r ⟨t, h⟩).2.1 else 0

/-- The second half of the Bell record of a step. -/
def recZ {act : ℕ → β → Prop} (r : Record β Q Cp Cb act D) (t : ℕ) : {b // act t b} × Q → F2 :=
  if h : t < D then (r ⟨t, h⟩).2.2 else 0

variable (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)

/-! ### The controller: only the outcomes are known -/

/-- **The decoded Bell outcome of the step `t`**, computed from the record `r` alone: the Bell
record, corrected by the decoders on the check outcomes since the last teleportation of every
block. -/
def recOut (decP : ∀ T, Decoder (spacetime Pp T)) (decB : ∀ T, Decoder (spacetime Pb T))
    (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (r : Record β Q Cp Cb act D) (t : ℕ) :
    Symp ({b // act t b} × Q) F2 :=
  Symp.mk (recX r t) (recZ r t) + if t < D then Symp.mk
    (fun x => totalData (t + 1 - start act x.1.val t) ((decB _).decode
      (detOf (fun i j => recB r (start act x.1.val t + i) (x.1.val, j))
        (Pb.H *ᵥ fun q => recX r t (x.1, q)))) x.2)
    (fun x => totalData (t + 1 - start act x.1.val t) ((decP _).decode
      (detOf (fun i j => recP r (start act x.1.val t + i) (x.1.val, j))
        (Pp.H *ᵥ fun q => recZ r t (x.1, q)))) x.2) else 0

/-- **The corrected outcomes of the final `Z` measurement**, computed from the measured string `y`
and the record `r` alone. -/
def recDecode (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop)
    [∀ t, DecidablePred (act t)] (r : Record β Q Cp Cb act D) (y : β × Q → F2) : β × Q → F2 :=
  fun x => y x + totalData (D - start act x.1 D) ((decB _).decode
    (detOf (fun i j => recB r (start act x.1 D + i) (x.1, j))
      (Pb.H *ᵥ fun q => y (x.1, q)))) x.2

/-- The check outcomes in the record `r` are those that the noise `e` causes. All other records
have probability zero if no decoding fails (`circRun_eq`). -/
def Caused (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (e : RegLoc β Q Cp Cb S D → Pauli2)
    (r : Record β Q Cp Cb act D) : Prop :=
  ∀ t : Fin D, ∀ b, (fun j => recP r t (b, j)) = outP Pp τp Pb τb act e t b ∧
    (fun j => recB r t (b, j)) = outB Pp τp Pb τb act e t b

variable {Pp τp Pb τb} in
omit [Fintype β] [DecidableEq β] in
/-- The corrected final outcomes of the model (`decodeOut`) are those that the controller computes
from the record. -/
theorem decodeOut_eq_recDecode {decB : ∀ T, Decoder (spacetime Pb T)} {act : ℕ → β → Prop}
    [∀ t, DecidablePred (act t)] {e : RegLoc β Q Cp Cb S D → Pauli2} {r : Record β Q Cp Cb act D}
    (hr : Caused Pp τp Pb τb act e r) (y : β × Q → F2) :
    decodeOut Pp τp Pb τb decB act e y = recDecode Pb decB act r y := by
  funext x
  have h1 : (fun (i : Fin (D - start act x.1 D)) j => recB r (start act x.1 D + i) (x.1, j)) =
      measured Pb.H τb (finalWin Pp τp Pb τb act e x.1) := by
    funext i
    rw [measured_finalWin Pp τp Pb τb act e x.1 i]
    exact (hr ⟨_, _⟩ _).2
  rw [recDecode, h1]
  rfl

omit [Fintype β] [DecidableEq β] [DecidableEq Q] in
/-- The decoded outcomes of a step depend only on the record up to this step. -/
theorem recOut_congr (decP : ∀ T, Decoder (spacetime Pp T)) (decB : ∀ T, Decoder (spacetime Pb T))
    (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] {r r' : Record β Q Cp Cb act D} {t : ℕ}
    (h : ∀ i : Fin D, i.val ≤ t → r i = r' i) :
    recOut Pp Pb decP decB act r t = recOut Pp Pb decP decB act r' t := by
  have h1 : ∀ i ≤ t, recX r i = recX r' i ∧ recZ r i = recZ r' i ∧ recP r i = recP r' i ∧
      recB r i = recB r' i := fun i hi => by
    by_cases hD : i < D
    · simp only [recX, recZ, recP, recB, h ⟨i, hD⟩ hi, and_self]
    · simp only [recX, recZ, recP, recB, hD, dite_false, and_self]
  obtain ⟨hx, hz, -, -⟩ := h1 t le_rfl
  have h2 : ∀ (b : β) (i : Fin (t + 1 - start act b t)), start act b t + i ≤ t := fun b i => by
    omega
  simp only [recOut, hx, hz, fun b i => (h1 _ (h2 b i)).2.2]

/-- **Errors that depend on earlier outcomes.** The adversary knows the record when it chooses the
errors, but only the outcomes before the location:

* at a location of the extraction round `t`, the outcomes of the rounds and steps before `t`;
* at the Bell record of the step `t`, also the check outcomes of the round `t`;
* at the output of the step `t`, also the Bell record of the step `t`;
* at the final measurement, the whole record. -/
structure IsCausal {act : ℕ → β → Prop}
    (e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2) : Prop where
  round : ∀ b l r r', (∀ i : Fin D, i.val < roundOf l → r i = r' i) →
    e r (.inl (b, l)) = e r' (.inl (b, l))
  meas : ∀ b (t : Fin D) q r r', (∀ i < t, r i = r' i) → (r t).1 = (r' t).1 →
    e r (.inr (.inr (b, t, q))) = e r' (.inr (.inr (b, t, q)))
  out : ∀ b (t : Fin D) q r r', (∀ i ≤ t, r i = r' i) →
    e r (.inr (.inl (b, t, q))) = e r' (.inr (.inl (b, t, q)))

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] [Fintype Cp] [DecidableEq Cp]
  [Fintype Cb] [DecidableEq Cb] in
/-- Fixed errors are causal. -/
theorem isCausal_const {act : ℕ → β → Prop} (e : RegLoc β Q Cp Cb S D → Pauli2) :
    IsCausal fun _ : Record β Q Cp Cb act D => e :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

omit [Fintype β] [Fintype Q] [Fintype Cp] [Fintype Cb] in
/-- The errors on a fixed set of faulty locations are causal, if the adversary's choice is. -/
theorem IsCausal.regRealize {act : ℕ → β → Prop}
    {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2} (h : IsCausal e)
    (ω : Finset (RegLoc β Q Cp Cb S D)) :
    IsCausal fun r => ConstantOverheadMemory.regRealize ω (e r) :=
  ⟨fun b l r r' hr => by simp only [ConstantOverheadMemory.regRealize, h.round b l r r' hr],
    fun b t q r r' hr hr' => by
      simp only [ConstantOverheadMemory.regRealize, h.meas b t q r r' hr hr'],
    fun b t q r r' hr => by simp only [ConstantOverheadMemory.regRealize, h.out b t q r r' hr]⟩

/-- **The strategies of the adversary**: the errors that depend only on earlier outcomes. -/
abbrev Strategy (β Q Cp Cb : Type) (act : ℕ → β → Prop) (S D : ℕ) : Type :=
  {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2 // IsCausal e}

noncomputable instance (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] :
    Fintype (Strategy β Q Cp Cb act S D) :=
  have : Finite (Record β Q Cp Cb act D) := inferInstance
  have : Finite (RegLoc β Q Cp Cb S D) := inferInstance
  Fintype.ofFinite _

/-- **An adaptive computation with the noise `e`**, whose errors `e r` can depend on the record `r`.
For every record there are teleportations that
follow `e r` and the decoders (`Follows`), with gates that preserve the code space, and Pauli faults
of the extraction circuits with the errors `e r`. The faults of a round, the gate and the ancilla of
a step depend only on the outcomes before them. The readout is a logical function of the corrected
outcomes of the final `Z` measurement, and may depend on the record. -/
structure AdaptiveRun (C : CSSCode Q) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2) (V : Type) where
  /-- The teleportations. -/
  steps : Record β Q Cp Cb act D → ∀ t, Step ({b // act t b} × Q)
  /-- The faults before the steps of the extraction rounds. -/
  F : Record β Q Cp Cb act D → ℕ → ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))
  /-- The faults of the gates of the extraction rounds. -/
  G : Record β Q Cp Cb act D → ℕ → ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))
  /-- The readout. -/
  read : Record β Q Cp Cb act D → (β × Q → F2) → V
  follows : ∀ r, Follows Pp τp Pb τb decP decB act (e r) (steps r)
  code : ∀ r t, ∀ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace,
    (steps r t).U *ᵥ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace
  supp : ∀ r t, FaultSupports (steps r t).G (steps r t).Mx (steps r t).Mz (steps r t).Cf
  round : ∀ r, ∀ t : Fin D, RoundFaults (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H)
    (blockSched β τb) (regErr (e r)) t (F r t) (G r t)
  logical : ∀ r y, ∀ c ∈ (blockCSS β C).C_X, read r (y + c) = read r y
  /-- The Bell record of a step is that of the record. -/
  bell : ∀ r (t : Fin D), (steps r t).mx = (r t).2.1 ∧ (steps r t).mz = (r t).2.2
  /-- The faults of a round do not depend on its outcomes and on later ones. -/
  round_causal : ∀ (t : Fin D) r r', (∀ i < t, r i = r' i) → F r t = F r' t ∧ G r t = G r' t
  /-- A step does not depend on later outcomes. -/
  step_causal : ∀ (t : Fin D) r r', (∀ i ≤ t, r i = r' i) → steps r t = steps r' t
  /-- The gate, the ancilla and the faults of a step do not depend on its Bell record. -/
  gate_causal : ∀ (t : Fin D) r r', (∀ i < t, r i = r' i) → (r t).1 = (r' t).1 →
    (steps r t).U = (steps r' t).U ∧ (steps r t).mem = (steps r' t).mem ∧
    (steps r t).G = (steps r' t).G ∧ (steps r t).Mx = (steps r' t).Mx ∧
    (steps r t).Mz = (steps r' t).Mz ∧ (steps r t).Cf = (steps r' t).Cf ∧
    (steps r t).a₁ = (steps r' t).a₁ ∧ (steps r t).a₂ = (steps r' t).a₂

namespace AdaptiveRun

variable {Pp τp Pb τb} {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)}
  {decB : ∀ T, Decoder (spacetime Pb T)} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2} {V : Type}
  (R : AdaptiveRun Pp τp Pb τb C decP decB act e V)

/-- The unnormalized state of the register after `n` rounds and steps, on the branch of a record. -/
noncomputable def state (Ψ₀ : (β × Q → F2) → ℂ) (r : Record β Q Cp Cb act D) (n : ℕ) :
    (β × Q → F2) → ℂ :=
  circRun Pp τp Pb τb C act (R.steps r) (R.F r) (R.G r) (recP r) (recB r) Ψ₀ n

/-- The squared norm of the ancillas `vecState (U Π)` of the steps before `n`. -/
noncomputable def ancNorm (r : Record β Q Cp Cb act D) (n : ℕ) : ℝ :=
  ∏ t ∈ range n, vecNormSq (vecState ((R.steps r t).U *
    (blockCSS {b // act t b} C).toStabCode.projector))

/-- The probability of the record `r` and the value `v` of the readout, with normalized ancillas.
The final outcomes `y` are corrected from the record (`recDecode`). -/
noncomputable def recLaw [DecidableEq V] (Ψ₀ : (β × Q → F2) → ℂ) (r : Record β Q Cp Cb act D)
    (v : V) : ℝ :=
  (∑ y with R.read r (recDecode Pb decB act r y) = v,
    ‖R.state Ψ₀ r D (y + fun x => outErr Pp τp Pb τb (e r) x.1 x.2)‖ ^ 2) / R.ancNorm r D

/-- **The outcome law of an adaptive computation**: the probability of the value `v` of the readout,
summed over all records (`recLaw`). -/
noncomputable def law [DecidableEq V] (Ψ₀ : (β × Q → F2) → ℂ) (v : V) : ℝ :=
  ∑ r, R.recLaw Ψ₀ r v

theorem recLaw_nonneg [DecidableEq V] (Ψ₀ : (β × Q → F2) → ℂ) (r : Record β Q Cp Cb act D)
    (v : V) : 0 ≤ R.recLaw Ψ₀ r v :=
  div_nonneg (sum_nonneg fun _ _ => by positivity)
    (prod_nonneg fun _ _ => vecNormSq_nonneg _)

theorem law_nonneg [DecidableEq V] (Ψ₀ : (β × Q → F2) → ℂ) (v : V) : 0 ≤ R.law Ψ₀ v :=
  sum_nonneg fun _ _ => R.recLaw_nonneg Ψ₀ _ v

/-- The state after `n` rounds depends only on their outcomes. -/
theorem state_congr (Ψ₀ : (β × Q → F2) → ℂ) {r r' : Record β Q Cp Cb act D} {n : ℕ} (hn : n ≤ D)
    (h : ∀ i : Fin D, i.val < n → r i = r' i) : R.state Ψ₀ r n = R.state Ψ₀ r' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := R.step_causal ⟨n, hn⟩ r r' fun i hi => h i (Nat.lt_succ_of_le hi)
    have h2 := R.round_causal ⟨n, hn⟩ r r' fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h3 := h ⟨n, hn⟩ (Nat.lt_succ_self n)
    have h4 := ih (Nat.le_of_succ_le hn) fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hP : recP r n = recP r' n := by simp only [recP, dite_eq_left (show n < D from hn), h3]
    have hB : recB r n = recB r' n := by simp only [recB, dite_eq_left (show n < D from hn), h3]
    unfold state at h4 ⊢
    rw [circRun, circRun, h4, hP, hB, h1, h2.1, h2.2]

theorem ancNorm_congr {r r' : Record β Q Cp Cb act D} {n : ℕ} (hn : n ≤ D)
    (h : ∀ i : Fin D, i.val < n → r i = r' i) : R.ancNorm r n = R.ancNorm r' n :=
  prod_congr rfl fun t ht => by
    have ht := mem_range.1 ht
    rw [R.step_causal ⟨t, ht.trans_le hn⟩ r r' fun i hi => h i (lt_of_le_of_lt hi ht)]

/-- **Every round and step preserves the total probability.** -/
theorem sum_state_succ (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    (hanc : ∀ r (t : Fin D), vecState ((R.steps r t).U *
      (blockCSS {b // act t b} C).toStabCode.projector) ≠ 0)
    (Ψ₀ : (β × Q → F2) → ℂ) (n : Fin D) (r : Record β Q Cp Cb act D) :
    ∑ x, vecNormSq (R.state Ψ₀ (Function.update r n x) (n + 1)) /
        R.ancNorm (Function.update r n x) (n + 1) =
      vecNormSq (R.state Ψ₀ r n) / R.ancNorm r n := by
  have hne : ∀ x (i : Fin D), i.val < n.val → Function.update r n x i = r i := fun x i hi =>
    Function.update_of_ne (fun h => (h ▸ hi).ne rfl) _ _
  have hproper : IsProperCSS (blockMat β Pp.H) (blockMat β Pb.H) (blockSched β τp)
    (blockSched β τb) := (isMeasuringCSS_block hτ).proper
  -- the state before the teleportation
  set E : (β × Cp → F2) → (β × Cb → F2) → (β × Q → F2) → ℂ := fun mX mZ =>
    extractionRound (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H) (blockSched β τb)
      (R.F r n) (R.G r n) mX mZ (R.state Ψ₀ r n) with hE
  have h1 : ∀ x, R.state Ψ₀ (Function.update r n x) (n + 1) = onPart (blockSplit Q (act n))
      ((R.steps (Function.update r n x) n).apply (blockCSS {b // act n b} C).toStabCode)
      (E x.1.1 x.1.2) := fun x => by
    have h2 := R.round_causal n (Function.update r n x) r fun i hi => hne x i hi
    have h3 := R.state_congr Ψ₀ n.isLt.le (hne x)
    unfold state at h3 ⊢
    rw [circRun, h3, h2.1, h2.2]
    simp only [recP, recB, n.isLt, dite_true, Fin.eta, Function.update_self]
    rfl
  have h2 : ∀ x, R.ancNorm (Function.update r n x) (n + 1) = R.ancNorm r n *
      vecNormSq (vecState ((R.steps (Function.update r n x) n).U *
        (blockCSS {b // act n b} C).toStabCode.projector)) := fun x => by
    rw [← R.ancNorm_congr n.isLt.le (hne x), ancNorm, prod_range_succ]
    rfl
  -- the sum over the Bell records
  have h3 : ∀ m, ∑ b, vecNormSq (R.state Ψ₀ (Function.update r n (m, b)) (n + 1)) /
      R.ancNorm (Function.update r n (m, b)) (n + 1) =
        vecNormSq (E m.1 m.2) / R.ancNorm r n := fun m => by
    set s := R.steps (Function.update r n (m, 0)) n with hs
    have hg := fun b => R.gate_causal n (Function.update r n (m, b)) (Function.update r n (m, 0))
      (fun i hi => (hne _ i hi).trans (hne _ i hi).symm) (by simp)
    have hN : 0 < vecNormSq (vecState (s.U * (blockCSS {b // act n b} C).toStabCode.projector)) :=
      vecNormSq_pos (hanc _ n)
    have h4 : ∀ b, (R.steps (Function.update r n (m, b)) n).apply
        (blockCSS {b // act n b} C).toStabCode = fun χ =>
          teleBranch (s.U * (blockCSS {b // act n b} C).toStabCode.projector)
            (R.steps (Function.update r n (m, b)) n).c s.G s.Mx s.Mz s.Cf s.a₁ s.a₂ b.1 b.2
            (Pauli.toMatrix s.mem *ᵥ χ) := fun b => by
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg b
      obtain ⟨b1, b2⟩ := R.bell (Function.update r n (m, b)) n
      rw [Function.update_self] at b1 b2
      funext χ
      rw [Step.apply, g1, g2, g3, g4, g5, g6, g7, g8, b1, b2]
    have h5 := sum_vecNormSq_onPart (blockSplit Q (act n)) (fun b => (R.steps
      (Function.update r n (m, b)) n).apply (blockCSS {b // act n b} C).toStabCode)
      (c := vecNormSq (vecState (s.U * (blockCSS {b // act n b} C).toStabCode.projector)))
      (fun χ => by
        simp only [h4]
        rw [Fintype.sum_prod_type]
        refine (sum_vecNormSq_teleBranch _ (fun mx mz =>
          (R.steps (Function.update r n (m, (mx, mz))) n).c) (R.supp _ n) _ _ _).trans ?_
        rw [Pauli.vecNormSq_toMatrix_mulVec]) (E m.1 m.2)
    simp only [h1, h2, fun b => (hg b).1]
    rw [← sum_div, h5, mul_comm (R.ancNorm r n), mul_div_mul_left _ _ hN.ne']
  rw [Fintype.sum_prod_type]
  simp only [h3]
  rw [← sum_div, Fintype.sum_prod_type]
  exact congrArg (· / _) (sum_vecNormSq_extractionRound hproper _ _ _)

/-- **The outcome law is a probability law**, if the ancillas are not zero. -/
theorem sum_law [Fintype V] [DecidableEq V] (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    (hanc : ∀ r (t : Fin D), vecState ((R.steps r t).U *
      (blockCSS {b // act t b} C).toStabCode.projector) ≠ 0)
    {Ψ₀ : (β × Q → F2) → ℂ} (h1 : vecNormSq Ψ₀ = 1) : ∑ v, R.law Ψ₀ v = 1 := by
  have h := sum_records (fun n r => vecNormSq (R.state Ψ₀ r n) / R.ancNorm r n) (a := 1)
    (fun r => by simp [state, circRun, ancNorm, h1]) (R.sum_state_succ hτ hanc Ψ₀)
  refine Eq.trans ?_ h
  unfold law recLaw
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_div]
  congr 1
  rw [sum_fiberwise, vecNormSq_eq_sum_norm_sq]
  exact Equiv.sum_comp (Equiv.addRight fun x : β × Q => outErr Pp τp Pb τb (e r) x.1 x.2)
    fun y => ‖R.state Ψ₀ r D y‖ ^ 2

/-- **The adaptive computation has the ideal law `l`**: on every record that the noise can cause
(`Caused`) and whose decoded Bell outcomes are logical operators, the readout of the ideal
computation has the law `l`. In the ideal computation of a record every gate acts after the logical
Pauli operator of the decoded Bell outcome (`regIdeal`), and the later gates, which depend on the
record, have to correct it. -/
def HasIdealLaw [DecidableEq V] (Ψ₀ : (β × Q → F2) → ℂ) (l : V → ℝ) : Prop :=
  ∀ r, Caused Pp τp Pb τb act (e r) r →
    (∀ t < D, (R.steps r t).out ∈ Symp.dual (blockCSS {b // act t b} C).toStabCode.hat) →
    ∀ v, ∑ y with R.read r y = v,
      ‖regIdeal (regSteps C Pp τp Pb τb act (e r) (R.steps r)) Ψ₀ D y‖ ^ 2 = l v

/-- **The decoded Bell outcomes of a computation** are those that the controller computes from the
record, on every record that the noise can cause. -/
theorem out_eq_recOut {r : Record β Q Cp Cb act D} (hr : Caused Pp τp Pb τb act (e r) r) {t : ℕ}
    (ht : t < D) : (R.steps r t).out = recOut Pp Pb decP decB act r t := by
  have hx : (R.steps r t).mx = recX r t := by
    rw [recX, dite_eq_left ht]
    exact (R.bell r ⟨t, ht⟩).1
  have hz : (R.steps r t).mz = recZ r t := by
    rw [recZ, dite_eq_left ht]
    exact (R.bell r ⟨t, ht⟩).2
  have h1 : ∀ x : {b // act t b} × Q, (fun (i : Fin (t + 1 - start act x.1.val t)) j =>
      recP r (start act x.1.val t + i) (x.1.val, j)) = measured Pp.H τp (phaseWin Pp.H τp Pb.H τb
        (e r) x.1.val (start act x.1.val t) _ (start_add_le act x.1.val ht)) := fun x => by
    funext i
    rw [measured_phaseWin Pp τp Pb τb act (e r) x.1.val _ i (by omega)]
    exact (hr ⟨_, _⟩ _).1
  have h2 : ∀ x : {b // act t b} × Q, (fun (i : Fin (t + 1 - start act x.1.val t)) j =>
      recB r (start act x.1.val t + i) (x.1.val, j)) = measured Pb.H τb (bitWin Pp.H τp Pb.H τb
        (e r) x.1.val (start act x.1.val t) _ (start_add_le act x.1.val ht)) := fun x => by
    funext i
    rw [measured_bitWin Pp τp Pb τb act (e r) x.1.val _ i (by omega)]
    exact (hr ⟨_, _⟩ _).2
  unfold Step.out recOut
  rw [ite_eq_left ht, hx, hz]
  refine congrArg _ (sympExt (funext fun x => ?_) (funext fun x => ?_))
  · rw [(R.follows r).estx t ht x, hx, hz, Symp.x_mk, h2]
    rfl
  · rw [(R.follows r).estz t ht x, hx, hz, Symp.z_mk, h1]
    rfl

/-- **One branch**: if the output is exact under the noise on the record `r`, then the readout has
the ideal law on this record, up to the probability of the record. -/
theorem exists_recLaw_eq [DecidableEq V] {Ψ₀ : (β × Q → F2) → ℂ}
    (hΨ₀ : Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace) {l : V → ℝ} (hl : R.HasIdealLaw Ψ₀ l)
    {r : Record β Q Cp Cb act D} (hex : CircuitExactOutput Pp τp Pb τb C decP decB act (e r)) :
    ∃ w : ℝ, ∀ v, R.recLaw Ψ₀ r v = w * l v := by
  obtain ⟨z, hz, h⟩ := hex (R.steps r) (R.follows r) (R.code r) (R.supp r) (R.F r) (R.G r)
    (R.round r) Ψ₀ hΨ₀
  by_cases hc : Caused Pp τp Pb τb act (e r) r ∧ z ≠ 0
  · refine ⟨‖z‖ ^ 2 / R.ancNorm r D, fun v => ?_⟩
    have h4 := h (R.read r) (R.logical r) v (recP r) (recB r)
    have h5 := hc.1
    unfold Caused at h5
    rw [hl r hc.1 (hz hc.2) v, ite_eq_left h5] at h4
    simp only [decodeOut_eq_recDecode hc.1] at h4
    exact (congrArg (· / _) h4).trans (by ring)
  · -- The record has probability zero
    have h4 := h (fun _ => ()) (fun _ _ _ => rfl) () (recP r) (recB r)
    have h5 : (if ∀ t : Fin D, ∀ b, (fun j => recP r t (b, j)) = outP Pp τp Pb τb act (e r) t b ∧
        (fun j => recB r t (b, j)) = outB Pp τp Pb τb act (e r) t b then
          ‖z‖ ^ 2 * ∑ y : β × Q → F2 with () = (),
            ‖regIdeal (regSteps C Pp τp Pb τb act (e r) (R.steps r)) Ψ₀ D y‖ ^ 2 else 0) = 0 := by
      split_ifs with h6
      · rw [not_not.1 fun h7 => hc ⟨h6, h7⟩, norm_zero, zero_pow two_ne_zero, zero_mul]
      · rfl
    rw [h5, filter_true_of_mem fun _ _ => rfl,
      sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h4
    refine ⟨0, fun v => ?_⟩
    rw [zero_mul]
    exact (congrArg (· / _) (sum_eq_zero fun y _ => h4 y (mem_univ y))).trans (zero_div _)

/-- **The outcome law of an adaptive computation is the ideal one**, if the output is exact under
the noise on every record. -/
theorem law_eq [Fintype V] [DecidableEq V] (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    (hanc : ∀ r (t : Fin D), vecState ((R.steps r t).U *
      (blockCSS {b // act t b} C).toStabCode.projector) ≠ 0)
    (hex : ∀ r, CircuitExactOutput Pp τp Pb τb C decP decB act (e r)) {Ψ₀ : (β × Q → F2) → ℂ}
    (hΨ₀ : Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace) (h1 : vecNormSq Ψ₀ = 1) {l : V → ℝ}
    (hl : R.HasIdealLaw Ψ₀ l) (hl1 : ∑ v, l v = 1) : R.law Ψ₀ = l := by
  choose w hw using fun r => R.exists_recLaw_eq hΨ₀ hl (hex r)
  have h3 : ∀ v, R.law Ψ₀ v = (∑ r, w r) * l v := fun v => by
    rw [law, sum_mul]
    exact sum_congr rfl fun r _ => hw r v
  have h4 := R.sum_law hτ hanc h1
  simp only [h3, ← mul_sum, hl1, mul_one] at h4
  funext v
  rw [h3, h4, one_mul]

end AdaptiveRun

/-- **The mean of laws that are right except with probability `ε`** is within `2 ε` in the sum of
the absolute differences, that is within `ε` in total variation distance. -/
theorem sum_abs_mean_sub_le {I V : Type*} [Fintype I] [Fintype V] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {P : I → V → ℝ} (hP : ∀ i v, 0 ≤ P i v) (hP1 : ∀ i, ∑ v, P i v = 1)
    {l : V → ℝ} (hl : ∀ v, 0 ≤ l v) (hl1 : ∑ v, l v = 1) {good : I → Prop} [DecidablePred good]
    (hg : ∀ i, good i → P i = l) {ε : ℝ} (hε : ∑ i, (if ¬ good i then w i else 0) ≤ ε) :
    ∑ v, |∑ i, w i * P i v - l v| ≤ 2 * ε := by
  have h1 : ∀ v, |∑ i, w i * P i v - l v| ≤
      ∑ i, (if ¬ good i then w i else 0) * (P i v + l v) := fun v => by
    have h2 : ∑ i, w i * P i v - l v = ∑ i, w i * (P i v - l v) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
    rw [h2]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    by_cases h : good i
    · simp [h, hg i h]
    · rw [ite_eq_left h, abs_mul, abs_of_nonneg (hw i)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (hw i)
      rw [abs_of_nonneg (hP i v), abs_of_nonneg (hl v)]
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_add_distrib, hP1, hl1]
  rw [← sum_mul]
  linarith

end Adaptive

section Exists

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D : ℕ}
  {Pp : DistProblem Cp Op Q} {τp : Cp → Q → Fin S} {Pb : DistProblem Cb Ob Q}
  {τb : Cb → Q → Fin S}

/-- The errors of the extraction circuits in the round `t`, without those of the other rounds. -/
def roundOnly (e : RegLoc β Q Cp Cb S D → Pauli2) (t : ℕ) :
    CSSLoc (β × Q) (β × Cp) (β × Cb) S D → Pauli2 :=
  fun l => if roundOf l = t then regErr e l else 0

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] [Fintype Cp] [DecidableEq Cp]
  [Fintype Cb] [DecidableEq Cb] in
theorem roundOnly_congr {e e' : RegLoc β Q Cp Cb S D → Pauli2} {t : ℕ}
    (h : ∀ b l, roundOf l = t → e (.inl (b, l)) = e' (.inl (b, l))) :
    roundOnly e t = roundOnly e' t := funext fun l => by
  unfold roundOnly
  split_ifs with hl
  · exact h _ _ ((roundOf_blockOf l).trans hl)
  · rfl

section Noisy

variable (Pp τp Pb τb)

/-- Pauli faults of the extraction circuits with the errors `e`: those before the steps, and those
of the gates. -/
noncomputable def noisyFaults (e : CSSLoc (β × Q) (β × Cp) (β × Cb) S D → Pauli2) :
    {FG : (ℕ → ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))) ×
        (ℕ → ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))) //
      ∀ t : Fin D, RoundFaults (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H)
        (blockSched β τb) e t (FG.1 t) (FG.2 t)} :=
  Classical.choice (by
    obtain ⟨F, G, h⟩ := exists_roundFaults (blockMat β Pp.H) (blockSched β τp)
      (blockMat β Pb.H) (blockSched β τb) e
    exact ⟨⟨(F, G), h⟩⟩)

omit [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb] in
theorem roundFaults_noisyFaults (e : RegLoc β Q Cp Cb S D → Pauli2) (t : Fin D) :
    RoundFaults (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H) (blockSched β τb) (regErr e) t
      ((noisyFaults Pp τp Pb τb (roundOnly e t)).val.1 t)
      ((noisyFaults Pp τp Pb τb (roundOnly e t)).val.2 t) :=
  ((noisyFaults Pp τp Pb τb (roundOnly e t)).property t).congr fun _ hl => ite_eq_left hl

omit [DecidableEq β] in
/-- A step of the computation with the noise depends only on the errors up to this step. -/
theorem noisyStep_congr (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    {e e' : RegLoc β Q Cp Cb S D → Pauli2} {t : Fin D} (h : ∀ b, AgreeUpTo e e' b t)
    (hm : ∀ b q, e (.inr (.inr (b, t, q))) = e' (.inr (.inr (b, t, q))))
    (ho : ∀ b q, e (.inr (.inl (b, t, q))) = e' (.inr (.inl (b, t, q))))
    (U : Matrix ({b // act t b} × Q → F2) ({b // act t b} × Q → F2) ℂ)
    (mx mz : {b // act t b} × Q → F2) :
    noisyStep Pp τp Pb τb decP decB act e t U mx mz =
      noisyStep Pp τp Pb τb decP decB act e' t U mx mz := by
  have h1 : ∀ (c : Pauli2 → F2) b, measErr e c b t = measErr e' c b t := fun c b =>
    funext fun q => by simp only [measErr, t.isLt, dite_true, hm b q]
  have h4 : ∀ (c : Pauli2 → F2) b, startErr e c b (t + 1) = startErr e' c b (t + 1) :=
    fun c b => funext fun q => by
      unfold startErr
      split_ifs with h5
      · exact congrArg c (ho b q)
      · rfl
  have h5 := fun b mx mz => histEst_congr Pp τp Pb τb act decP decB t.isLt (h b) mx mz
  simp only [noisyStep, h1, h4, h5]

end Noisy

/-- **The adaptive computation with a given noise**, which depends only on earlier outcomes, for a
choice of the gates by the earlier outcomes, and a readout. -/
noncomputable def AdaptiveRun.ofNoise (C : CSSCode Q) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2} (he : IsCausal e) {V : Type}
    (U : Record β Q Cp Cb act D → ∀ t,
      Matrix ({b // act t b} × Q → F2) ({b // act t b} × Q → F2) ℂ)
    (hU : ∀ r t, ∀ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace,
      U r t *ᵥ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace)
    (hc : ∀ (t : Fin D) r r', (∀ i < t, r i = r' i) → (r t).1 = (r' t).1 → U r t = U r' t)
    (read : Record β Q Cp Cb act D → (β × Q → F2) → V)
    (hread : ∀ r y, ∀ c ∈ (blockCSS β C).C_X, read r (y + c) = read r y) :
    AdaptiveRun Pp τp Pb τb C decP decB act e V where
  steps r t := noisyStep Pp τp Pb τb decP decB act (e r) t (U r t) (recX r t) (recZ r t)
  F r t := (noisyFaults Pp τp Pb τb (roundOnly (e r) t)).val.1 t
  G r t := (noisyFaults Pp τp Pb τb (roundOnly (e r) t)).val.2 t
  read := read
  follows r := follows_noisyStep decP decB act (e r) (U r) (recX r) (recZ r)
  code := hU
  supp _ _ := faultSupports_one
  round r t := roundFaults_noisyFaults Pp τp Pb τb (e r) t
  logical := hread
  bell r t := ⟨dite_eq_left t.isLt, dite_eq_left t.isLt⟩
  round_causal t r r' h := by
    rw [roundOnly_congr fun b l hl => he.round b l r r' fun i hi => h i (hi.trans_eq hl)]
    exact ⟨rfl, rfl⟩
  step_causal t r r' h := by
    have h0 : ∀ i < t, r i = r' i := fun i hi => h i hi.le
    have ht := congrArg (·.1) (h t le_rfl)
    have h2 : recX r t = recX r' t := by simp only [recX, h t le_rfl]
    have h3 : recZ r t = recZ r' t := by simp only [recZ, h t le_rfl]
    rw [hc t r r' h0 ht, h2, h3]
    exact noisyStep_congr Pp τp Pb τb decP decB act
      (fun b => ⟨fun l hl => he.round b l r r' fun i hi => h0 i (hi.trans_le hl),
        fun i q hi => he.out b i q r r' fun j hj => h0 j (lt_of_le_of_lt hj hi)⟩)
      (fun b q => he.meas b t q r r' h0 ht) (fun b q => he.out b t q r r' h) _ _ _
  gate_causal t r r' h h' := by
    refine ⟨hc t r r' h h', rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    have h1 : ∀ (c : Pauli2 → F2) b, measErr (e r) c b t = measErr (e r') c b t := fun c b =>
      funext fun q => by simp only [measErr, t.isLt, dite_true, he.meas b t q r r' h h']
    simp only [noisyStep, h1]

/-- **Adaptive computations exist** for every noise that depends only on earlier outcomes, every
choice of the gates by the earlier outcomes, and every readout. -/
theorem exists_adaptiveRun (C : CSSCode Q) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2} (he : IsCausal e) {V : Type}
    (U : Record β Q Cp Cb act D → ∀ t,
      Matrix ({b // act t b} × Q → F2) ({b // act t b} × Q → F2) ℂ)
    (hU : ∀ r t, ∀ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace,
      U r t *ᵥ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace)
    (hc : ∀ (t : Fin D) r r', (∀ i < t, r i = r' i) → (r t).1 = (r' t).1 → U r t = U r' t)
    (read : Record β Q Cp Cb act D → (β × Q → F2) → V)
    (hread : ∀ r y, ∀ c ∈ (blockCSS β C).C_X, read r (y + c) = read r y) :
    ∃ R : AdaptiveRun Pp τp Pb τb C decP decB act e V,
      (∀ r t, (R.steps r t).U = U r t) ∧ R.read = read :=
  ⟨.ofNoise C decP decB act he U hU hc read hread, fun _ _ => rfl, rfl⟩

/-- The ancilla of an invertible gate is not zero, if the register has a code state. -/
theorem vecState_mul_projector_ne_zero {C : CSSCode Q} {Ψ₀ : (β × Q → F2) → ℂ}
    (hΨ₀ : Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace) (h0 : Ψ₀ ≠ 0) (p : β → Prop)
    [DecidablePred p] {U : Matrix ({b // p b} × Q → F2) ({b // p b} × Q → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    vecState (U * (blockCSS {b // p b} C).toStabCode.projector) ≠ 0 := by
  intro h
  have h1 : U * (blockCSS {b // p b} C).toStabCode.projector = 0 := by
    ext c a
    have h2 := congrFun h fun x => if x.1 = 1 then c x.2 else a x.2
    simpa [vecState] using h2
  have h2 : (blockCSS {b // p b} C).toStabCode.projector = 0 := by
    have h3 := congrArg (star U * ·) h1
    simpa only [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.1 hU, Matrix.one_mul,
      Matrix.mul_zero] using h3
  refine h0 (ext_fiber (blockSplit Q p) fun y => ?_)
  have h3 := projector_mulVec_toMatrix_of_mem (blockCSS {b // p b} C).toStabCode
    ((isPart_blocks C p).fiber_mem hΨ₀ y) (Submodule.zero_mem _)
  rw [ofSymp_zero, map_one, Matrix.one_mulVec, h2, Matrix.zero_mulVec] at h3
  exact h3.symm

/-- If the errors are bad with probability at most `ε` for every law of the adversary, then the
faults for which there are bad errors have probability at most `ε`. -/
theorem sum_exists_bad_le {I E : Type*} [Fintype I] [Fintype E] [Nonempty E] {μ : I → ℝ}
    {bad : I → E → Prop} [∀ Φ, DecidablePred (bad Φ)] [DecidablePred fun Φ => ∃ e, bad Φ e] {ε : ℝ}
    (h : ∀ κ : I → E → ℝ, (∀ Φ e, 0 ≤ κ Φ e) → (∀ Φ, ∑ e, κ Φ e = 1) →
      ∑ Φ, ∑ e, (if bad Φ e then μ Φ * κ Φ e else 0) ≤ ε) :
    ∑ Φ, (if ∃ e, bad Φ e then μ Φ else 0) ≤ ε := by
  classical
  choose f hf using fun Φ => show ∃ e, (∃ e', bad Φ e') → bad Φ e by
    by_cases h : ∃ e', bad Φ e'
    · exact h.imp fun _ h' _ => h'
    · exact ⟨Classical.arbitrary E, fun h' => absurd h' h⟩
  refine le_of_eq_of_le (sum_congr rfl fun Φ _ => ?_) (h (fun Φ e => if e = f Φ then 1 else 0)
    (fun _ _ => by positivity) fun Φ => by simp)
  rw [Fintype.sum_eq_single (f Φ) fun e he => by simp [he]]
  have h1 : (∃ e, bad Φ e) ↔ bad Φ (f Φ) := ⟨hf Φ, fun h => ⟨_, h⟩⟩
  simp [h1]

/-- **The mean outcome law of adaptive computations** is within `2 ε` of the ideal law, in the sum
of the absolute differences, if the output is exact except with probability `ε`. The noise is
`er Φ e` with the probability `μ Φ κ Φ e`, and the computation may be a different one for every
noise. The errors `er Φ e r` can depend on the record `r`. If `Φ` is not `bad`, the output has to be
exact for all of them. -/
theorem AdaptiveRun.sum_abs_mean_law_le {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)}
    {decB : ∀ T, Decoder (spacetime Pb T)} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
    (hτ : IsMeasuringCSS Pp.H Pb.H τp τb) {I E : Type*} [Fintype I] [Fintype E] {O : Type}
    [Fintype O] [DecidableEq O]
    {er : I → E → Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2} {μ : I → ℝ}
    (hμ : ∀ Φ, 0 ≤ μ Φ) (hμ1 : ∑ Φ, μ Φ = 1) {κ : I → E → ℝ} (hκ : ∀ Φ e, 0 ≤ κ Φ e)
    (hκ1 : ∀ Φ, ∑ e, κ Φ e = 1)
    (run : ∀ Φ e, AdaptiveRun Pp τp Pb τb C decP decB act (er Φ e) O)
    (hU : ∀ Φ e r (t : Fin D), ((run Φ e).steps r t).U ∈ Matrix.unitaryGroup _ ℂ)
    {Ψ₀ : (β × Q → F2) → ℂ} (hΨ₀ : Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace)
    (h1 : vecNormSq Ψ₀ = 1) {l : O → ℝ} (hl : ∀ v, 0 ≤ l v) (hl1 : ∑ v, l v = 1)
    (hid : ∀ Φ e, (run Φ e).HasIdealLaw Ψ₀ l) {bad : I → Prop} [DecidablePred bad]
    (hb : ∀ Φ, ¬ bad Φ → ∀ e r, CircuitExactOutput Pp τp Pb τb C decP decB act (er Φ e r)) {ε : ℝ}
    (h : ∑ Φ, (if bad Φ then μ Φ else 0) ≤ ε) :
    ∑ v, |∑ Φ, ∑ e, μ Φ * κ Φ e * (run Φ e).law Ψ₀ v - l v| ≤ 2 * ε := by
  have h0 : Ψ₀ ≠ 0 := fun h0 => by simp [h0, vecNormSq_eq_sum_norm_sq] at h1
  have hanc := fun Φ e r (t : Fin D) =>
    vecState_mul_projector_ne_zero hΨ₀ h0 (act t) (hU Φ e r t)
  have hP1 : ∀ Φ, ∑ v, ∑ e, κ Φ e * (run Φ e).law Ψ₀ v = 1 := fun Φ => by
    rw [sum_comm]
    simp only [← mul_sum, fun e => (run Φ e).sum_law hτ (hanc Φ e) h1, mul_one, hκ1]
  have hg : ∀ Φ, ¬ bad Φ → (fun v => ∑ e, κ Φ e * (run Φ e).law Ψ₀ v) = l := fun Φ hx => by
    funext v
    simp only [fun e => (run Φ e).law_eq hτ (hanc Φ e) (hb Φ hx e) hΨ₀ h1 (hid Φ e) hl1, ← sum_mul,
      hκ1, one_mul]
  have key := sum_abs_mean_sub_le hμ hμ1 (P := fun Φ v => ∑ e, κ Φ e * (run Φ e).law Ψ₀ v)
    (fun Φ v => sum_nonneg fun e _ => mul_nonneg (hκ _ _) ((run Φ e).law_nonneg Ψ₀ v)) hP1 hl hl1
    hg (ε := ε) (by simpa only [not_not] using h)
  simpa only [mul_sum, mul_assoc] using key

open scoped Classical in
/-- **The mean outcome law under an adversary that knows the earlier outcomes.** The faulty
locations are the set `ω Φ` with the probability `μ Φ`, and `adv Φ` is a law on the strategies of
the adversary. If fixed errors on these sets make the output exact except with probability `ε`, for
every law of these errors, then the outcome law is within `2 ε` of the ideal law. -/
theorem AdaptiveRun.sum_abs_mean_strategy_le {C : CSSCode Q}
    {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    {I : Type*} [Fintype I] {O : Type} [Fintype O] [DecidableEq O]
    {ω : I → Finset (RegLoc β Q Cp Cb S D)} {μ : I → ℝ} (hμ : ∀ Φ, 0 ≤ μ Φ) (hμ1 : ∑ Φ, μ Φ = 1)
    {ε : ℝ} (h : ∀ κ : I → (RegLoc β Q Cp Cb S D → Pauli2) → ℝ, (∀ Φ e, 0 ≤ κ Φ e) →
      (∀ Φ, ∑ e, κ Φ e = 1) → ∑ Φ, ∑ e,
        (if ¬ CircuitExactOutput Pp τp Pb τb C decP decB act (regRealize (ω Φ) e)
          then μ Φ * κ Φ e else 0) ≤ ε)
    {adv : I → Strategy β Q Cp Cb act S D → ℝ} (h0 : ∀ Φ e, 0 ≤ adv Φ e)
    (h1 : ∀ Φ, ∑ e, adv Φ e = 1)
    (run : ∀ Φ e, AdaptiveRun Pp τp Pb τb C decP decB act (fun r => regRealize (ω Φ) (e.val r)) O)
    (hU : ∀ Φ e r (t : Fin D), ((run Φ e).steps r t).U ∈ Matrix.unitaryGroup _ ℂ)
    {Ψ₀ : (β × Q → F2) → ℂ} (hΨ₀ : Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace)
    (hn : vecNormSq Ψ₀ = 1) {l : O → ℝ} (hl : ∀ v, 0 ≤ l v) (hl1 : ∑ v, l v = 1)
    (hid : ∀ Φ e, (run Φ e).HasIdealLaw Ψ₀ l) :
    ∑ v, |∑ Φ, ∑ e, μ Φ * adv Φ e * (run Φ e).law Ψ₀ v - l v| ≤ 2 * ε := by
  have : Nonempty (RegLoc β Q Cp Cb S D → Pauli2) := ⟨fun _ => 0⟩
  exact sum_abs_mean_law_le hτ hμ hμ1 h0 h1 run hU hΨ₀ hn hl hl1 hid
    (fun Φ hΦ e r => not_not.1 fun h' => hΦ ⟨e.val r, h'⟩) (sum_exists_bad_le h)

end Exists

end ConstantOverheadProtocol

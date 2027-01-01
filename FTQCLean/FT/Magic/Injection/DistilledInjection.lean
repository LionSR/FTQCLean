/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation.Hilbert
import FTQCLean.FT.Magic.Injection.DecodedQubit

/-!
# Injected magic states in 15-to-1 distillation

Fifteen magic states are injected at the corner with postselection (`Postselected.lean`) and then
distilled with the 15-to-1 protocol of Bravyi and Kitaev (Gottesman, Protocol 13.2, in Hilbert space
in `Codes/Quantum/Distillation/Hilbert.lean`). The Clifford operations of the protocol run on
surface-code patches under circuit-level noise.

Let `δ` be the bound on the error of an injected state given acceptance and `M` the bound on the
logical failure of all blocks of the Clifford part. For every decoded qubit state with the two
proved expectations:

* the probability that the protocol accepts and its output is the wrong state `Z|T⟩` is at most
  `35 δ ^ 3 + M`;
* the protocol accepts with probability at least `1 - 15 δ - M`;
* so the error of an accepted output is at most `(35 δ ^ 3 + M) / (1 - 15 δ - M)`
  (`distilled_injection`).

## What is proved for the circuit and what is a model

* **Proved for the noisy circuit**: `δ` bounds the error of the logical `X` and `Z` expectations
  of an injected state given acceptance, and each block of the Clifford part, which is a memory
  experiment of `S + 1` rounds, fails with probability at most the bound of the threshold theorem
  `eightStep_logicalFail_le`.
* **Model of the inputs**: each decoded qubit is a state `τ` with the two proved expectations, the
  same for all, and the fifteen states are independent.
* **Model of the Clifford part**: it consists of blocks with independent noise. If no block fails,
  its output is that of the ideal protocol. If some block fails, the output is arbitrary
  (`IsNoisyClifford`). The circuits of the logical Clifford gates, for example lattice surgery, are
  not modelled: a logical operation is counted as the memory blocks on which it acts.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT MagicTwirl GateTeleportation
  DistillationHilbert
open scoped ComplexOrder

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-! ### The error of 15-to-1 distillation -/

namespace QRM15

/-- **The accepted error of 15-to-1 distillation is at most `35 ε ^ 3`**, for every `ε ∈ [0, 1]`.
The coefficient is the one of the leading term. -/
theorem logicalZErrProb_le_cube {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    QRM15.logicalZErrProb ε ≤ 35 * ε ^ 3 := by
  rw [logicalZErrProb_eq]
  rcases le_total ε (1 / 8) with h | h
  · rw [Distillation.qrm15_num_eq]
    have key : 32768 * ε ^ 12 - 245760 * ε ^ 11 + 860160 * ε ^ 10 - 1863680 * ε ^ 9 +
        2795520 * ε ^ 8 - 3075072 * ε ^ 7 + 2562560 * ε ^ 6 - 1643520 * ε ^ 5 +
        810240 * ε ^ 4 - 300160 * ε ^ 3 + 79296 * ε ^ 2 - 13440 * ε + 1120 ≤ 1120 := by
      have a1 := mul_nonneg (pow_nonneg h0 11) (by linarith : 0 ≤ 245760 - 32768 * ε)
      have a2 := mul_nonneg (pow_nonneg h0 9) (by linarith : 0 ≤ 1863680 - 860160 * ε)
      have a3 := mul_nonneg (pow_nonneg h0 7) (by linarith : 0 ≤ 3075072 - 2795520 * ε)
      have a4 := mul_nonneg (pow_nonneg h0 5) (by linarith : 0 ≤ 1643520 - 2562560 * ε)
      have a5 := mul_nonneg (pow_nonneg h0 3) (by linarith : 0 ≤ 300160 - 810240 * ε)
      have a6 := mul_nonneg h0 (by linarith : 0 ≤ 13440 - 79296 * ε)
      linarith
    have h3 := mul_le_mul_of_nonneg_left key (pow_nonneg h0 3)
    linarith
  · have hε3 : (1 / 8 : ℝ) ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    set l := 1 - 2 * ε with hl
    rcases le_total 0 l with h2 | h2
    · have hl1 : l ≤ 1 := by linarith
      have a1 : l ^ 8 ≤ l ^ 7 := pow_le_pow_of_le_one h2 hl1 (by norm_num)
      have a2 : 0 ≤ l ^ 15 := pow_nonneg h2 15
      linarith
    · have hε2 : (1 / 2 : ℝ) ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have hl1 : |l| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hp : ∀ n : ℕ, |l ^ n| ≤ 1 := fun n => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hl1
      have a1 := (abs_le.1 (hp 8)).2
      have a2 := (abs_le.1 (hp 7)).1
      have a3 := (abs_le.1 (hp 15)).1
      linarith

/-- 15-to-1 distillation accepts with probability at least `1 - 15 ε`. -/
theorem one_sub_le_acceptProb {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 - 15 * ε ≤ QRM15.acceptProb ε := by
  refine le_trans ?_ (acceptProb_ge h0 h1)
  have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ε) 15
  rw [show 1 + -ε = 1 - ε by ring] at h
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring

/-- The probability of acceptance is at most one. -/
theorem acceptProb_le_one {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : QRM15.acceptProb ε ≤ 1 := by
  rw [acceptProb_eq]
  have h2 : ((1 - 2 * ε) ^ 2) ^ 4 ≤ 1 := pow_le_one₀ (sq_nonneg _) (by nlinarith)
  have h3 : (1 - 2 * ε) ^ 8 = ((1 - 2 * ε) ^ 2) ^ 4 := by ring
  linarith

end QRM15

namespace FowlerCircuit

/-! ### The Clifford gate from `|H⟩` to `|T⟩` -/

/-- The amplitudes of `|H⟩ = cos (π/8) |0⟩ + sin (π/8) |1⟩`. -/
noncomputable def magicKetH : Fin 2 → ℂ :=
  ![((Real.cos (Real.pi / 8) : ℝ) : ℂ), ((Real.sin (Real.pi / 8) : ℝ) : ℂ)]

/-- The Clifford gate `H S†`, as a map to the qubit of `Codes/Quantum/Distillation/Hilbert.lean`. -/
noncomputable def cliffordHT : Matrix F2 (Fin 2) ℂ :=
  Matrix.of fun i j => invSqrt2 * if j = 0 then 1 else if i = 0 then -Complex.I else Complex.I

theorem cliffordHT_unitary : cliffordHTᴴ * cliffordHT = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h2 := invSqrt2_mul_self
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
    rw [Matrix.mul_apply, F2.sum_eq] <;>
    simp only [cliffordHT, Matrix.conjTranspose_apply, Matrix.of_apply, ite_true, one_ne_zero,
      ite_false, star_mul', star_neg, star_one, h01, h10, Matrix.one_apply_eq,
      RCLike.star_def, star_invSqrt2, Complex.conj_I]
  · linear_combination 2 * h2
  · ring
  · ring
  · linear_combination 2 * h2 - 2 * invSqrt2 * invSqrt2 * Complex.I_mul_I

/-- `H S† |H⟩ = |T⟩`. -/
theorem cliffordHT_mulVec : cliffordHT *ᵥ magicKetH = magicStateT := by
  have ht : tPhase = Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8) * Complex.I := by
    rw [tPhase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have ht' : tPhase⁻¹ = Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8) * Complex.I := by
    rw [← star_tPhase, ht, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  funext a
  rw [mulVec, dotProduct, Fin.sum_univ_two]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [magicStateT_zero, ht']
    simp only [cliffordHT, Matrix.of_apply, magicKetH, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, one_ne_zero, ite_false]
    ring
  · rw [magicStateT_one, ht]
    simp only [cliffordHT, Matrix.of_apply, magicKetH, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, one_ne_zero, ite_false]
    ring

/-- The input of the distillation: the decoded qubit after the Clifford gate `H S†`. -/
noncomputable def distillInput (τ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix F2 F2 ℂ :=
  cliffordHT * τ * cliffordHTᴴ

theorem trace_distillInput (τ : Matrix (Fin 2) (Fin 2) ℂ) : (distillInput τ).trace = τ.trace := by
  rw [distillInput, trace_mul_comm, ← Matrix.mul_assoc, cliffordHT_unitary, Matrix.one_mul]

/-- The fidelity with `|T⟩` after the gate is the fidelity with `|H⟩` before it. -/
theorem fidelity_distillInput {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ.PosSemidef) :
    star magicStateT ⬝ᵥ (distillInput τ *ᵥ magicStateT) =
      ((magicProjector * τ).trace.re : ℂ) := by
  have h1 : star magicStateT ⬝ᵥ (distillInput τ *ᵥ magicStateT) =
      star magicKetH ⬝ᵥ (τ *ᵥ magicKetH) := by
    rw [← cliffordHT_mulVec, distillInput, mulVec_mulVec, Matrix.mul_assoc, cliffordHT_unitary,
      Matrix.mul_one, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
      cliffordHT_unitary, Matrix.one_mul]
  have h2 : star magicKetH = magicKetH := by
    funext i
    fin_cases i <;> simp [magicKetH]
  have h3 : (magicProjector * τ).trace = star magicKetH ⬝ᵥ (τ *ᵥ magicKetH) := by
    change (vecMulVec magicKetH magicKetH * τ).trace = _
    rw [vecMulVec_mul, trace_vecMulVec, h2, dotProduct_mulVec, dotProduct_comm]
  rw [h1, h3]
  refine Complex.ext rfl ?_
  simpa using (Complex.nonneg_iff.1 (hτ.dotProduct_mulVec_nonneg magicKetH)).2.symm

/-- **The ideal 15-to-1 protocol** on fifteen copies of the decoded qubit `τ`: the accepted part of
the output, summed over the outcomes of the teleportations. -/
noncomputable def idealDistillation (τ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix F2 F2 ℂ :=
  ∑ b, protocol132Kraus b * Matrix.piKron (fun _ : Q15 => twirlT (distillInput τ)) *
    (protocol132Kraus b)ᴴ

/-- The weight of the wrong state `Z|T⟩` in an output. -/
noncomputable def wrongWeight (ω : Matrix F2 F2 ℂ) : ℝ :=
  (star magicStateTPerp ⬝ᵥ (ω *ᵥ magicStateTPerp)).re

theorem wrongWeight_nonneg {ω : Matrix F2 F2 ℂ} (hω : ω.PosSemidef) : 0 ≤ wrongWeight ω :=
  (Complex.nonneg_iff.1 (hω.dotProduct_mulVec_nonneg _)).1

/-- The trace is the sum of the weights of `|T⟩` and `Z|T⟩`. -/
theorem trace_eq_add_wrongWeight (ω : Matrix F2 F2 ℂ) :
    ω.trace.re = (star magicStateT ⬝ᵥ (ω *ᵥ magicStateT)).re + wrongWeight ω := by
  have h1 : ω.trace = ∑ i, star (tBasis i) ⬝ᵥ (ω *ᵥ tBasis i) := by
    calc ω.trace = (ω * ∑ i, pureProj (tBasis i)).trace := by rw [tBasis_complete, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_sum, trace_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [pureProj, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [h1, Fintype.sum_bool, Complex.add_re, add_comm]
  rfl

theorem wrongWeight_le_trace {ω : Matrix F2 F2 ℂ} (hω : ω.PosSemidef) :
    wrongWeight ω ≤ ω.trace.re := by
  have h2 := (Complex.nonneg_iff.1 (hω.dotProduct_mulVec_nonneg magicStateT)).1
  rw [trace_eq_add_wrongWeight]
  linarith

section Ideal

variable {τ : Matrix (Fin 2) (Fin 2) ℂ} {q : ℝ}

/-- The infidelity of a state is between zero and one. -/
theorem infidelity_mem (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1)
    (hq : (magicProjector * τ).trace.re = 1 - q) : 0 ≤ q ∧ q ≤ 1 := by
  have hρ : (distillInput τ).PosSemidef := hτ.mul_mul_conjTranspose_same _
  have h1 := trace_eq_add_wrongWeight (distillInput τ)
  rw [trace_distillInput, hτ1, fidelity_distillInput hτ, hq, Complex.one_re,
    Complex.ofReal_re] at h1
  have h2 := wrongWeight_nonneg hρ
  have h3 := (Complex.nonneg_iff.1 (hρ.dotProduct_mulVec_nonneg magicStateT)).1
  rw [fidelity_distillInput hτ, hq, Complex.ofReal_re] at h3
  constructor <;> linarith

/-- **The ideal protocol on injected states**: with input infidelity `q` the wrong output has weight
at most `35 q ^ 3`, and the trace, which is the probability of acceptance, is at least
`1 - 15 q`. -/
theorem idealDistillation_bounds (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1)
    (hq : (magicProjector * τ).trace.re = 1 - q) :
    wrongWeight (idealDistillation τ) ≤ 35 * q ^ 3 ∧
      1 - 15 * q ≤ (idealDistillation τ).trace.re ∧ (idealDistillation τ).trace.re ≤ 1 := by
  obtain ⟨hq0, hq1⟩ := infidelity_mem hτ hτ1 hq
  have h1 : (distillInput τ).trace = 1 := (trace_distillInput τ).trans hτ1
  have h2 : star magicStateT ⬝ᵥ (distillInput τ *ᵥ magicStateT) = 1 - q := by
    rw [fidelity_distillInput hτ, hq]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · unfold wrongWeight idealDistillation
    rw [protocol132_output_error h1 h2, Complex.ofReal_re]
    exact QRM15.logicalZErrProb_le_cube hq0 hq1
  · unfold idealDistillation
    rw [trace_protocol132_output h1 h2, Complex.ofReal_re]
    exact ⟨QRM15.one_sub_le_acceptProb hq0 hq1, QRM15.acceptProb_le_one hq0 hq1⟩

theorem posSemidef_idealDistillation (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    (idealDistillation τ).PosSemidef := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, (magicProjector * τ).trace.re = 1 - q := ⟨1 - _, by ring⟩
  obtain ⟨hq0, hq1⟩ := infidelity_mem hτ hτ1 hq
  have h1 : (distillInput τ).trace = 1 := (trace_distillInput τ).trans hτ1
  have h2 : star magicStateT ⬝ᵥ (distillInput τ *ᵥ magicStateT) = 1 - q := by
    rw [fidelity_distillInput hτ, hq]
    push_cast
    rfl
  have h3 := CSSCode.logicalZErrProb_nonneg QRM15 hq0 hq1
  have h4 : QRM15.logicalZErrProb q ≤ QRM15.acceptProb q := by
    have h5 := QRM15.acceptProb_eq q
    have h6 := QRM15.logicalZErrProb_eq q
    have h7 : 0 ≤ 1 + 15 * (1 - 2 * q) ^ 8 + 15 * (1 - 2 * q) ^ 7 + (1 - 2 * q) ^ 15 := by
      have e : 1 + 15 * (1 - 2 * q) ^ 8 + 15 * (1 - 2 * q) ^ 7 + (1 - 2 * q) ^ 15 =
          32 * QRM15.logicalZErrProb (1 - q) := by
        rw [QRM15.logicalZErrProb_eq]
        ring
      rw [e]
      exact mul_nonneg (by norm_num)
        (CSSCode.logicalZErrProb_nonneg QRM15 (by linarith) (by linarith))
    linarith
  unfold idealDistillation
  rw [protocol132_output h1 h2]
  refine PosSemidef.add ((posSemidef_vecMulVec_self_star _).smul ?_)
    ((posSemidef_vecMulVec_self_star _).smul ?_)
  · exact_mod_cast sub_nonneg.2 h4
  · exact_mod_cast h3

end Ideal

/-! ### The noisy Clifford part -/

section Clifford

variable {I : Type} [Fintype I] [DecidableEq I] (β : I → CheckBasis) (n S : ℕ)

/-- The faults in the blocks of the Clifford part: block `i` is a memory experiment in the basis
`β i` with `S + 1` rounds on a patch of distance `n + 1`. -/
abbrev BlockFaults : Type := ∀ i, Finset (circuit (β i) n S).Mech

variable {β n S}

/-- The law of the faults: independent blocks with depolarizing noise of rate `p`. -/
noncomputable def blockWeight (p : ℝ) (E : BlockFaults β n S) : ℝ :=
  ∏ i, (circuit (β i) n S).depolWeight (strength p p) (E i)

/-- Some block has a logical failure. -/
def SomeBlockFails (dec : ∀ i, Decoder (problem (β i) n S)) (E : BlockFaults β n S) : Prop :=
  ∃ i, (problem (β i) n S).L *ᵥ (F2.indicator (E i) +
    (dec i).decode ((problem (β i) n S).H *ᵥ F2.indicator (E i))) ≠ 0

/-- **The model of the noisy Clifford part** of a protocol with the ideal accepted output `ω₀`:
`out E` is the accepted part of the output for the faults `E`. It is `ω₀` if no block fails, and any
positive matrix of trace at most one otherwise. -/
structure IsNoisyClifford (dec : ∀ i, Decoder (problem (β i) n S)) (ω₀ : Matrix F2 F2 ℂ)
    (out : BlockFaults β n S → Matrix F2 F2 ℂ) : Prop where
  /-- The outputs are positive. -/
  posSemidef : ∀ E, (out E).PosSemidef
  /-- The probability of acceptance is at most one. -/
  trace_le : ∀ E, (out E).trace.re ≤ 1
  /-- Without a logical failure the output is ideal. -/
  ideal : ∀ E, ¬ SomeBlockFails dec E → out E = ω₀

/-- The accepted part of the output, averaged over the faults. -/
noncomputable def noisyOutput (p : ℝ) (out : BlockFaults β n S → Matrix F2 F2 ℂ) :
    Matrix F2 F2 ℂ :=
  ∑ E, ((blockWeight p E : ℝ) : ℂ) • out E

omit [DecidableEq I] in
theorem blockWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : BlockFaults β n S) :
    0 ≤ blockWeight p E :=
  prod_nonneg fun i _ => ((circuit (β i) n S).isLocalStochastic_depolWeight
    (strength_nonneg hp hp) fun k => (strength_self p k).le.trans hp1).nonneg _

theorem sum_blockWeight {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ E : BlockFaults β n S, blockWeight p E = 1 := by
  unfold blockWeight
  rw [← Fintype.prod_sum fun i Φ => (circuit (β i) n S).depolWeight (strength p p) Φ]
  exact prod_eq_one fun i _ => ((circuit (β i) n S).isLocalStochastic_depolWeight
    (strength_nonneg hp hp) fun k => (strength_self p k).le.trans hp1).sum_eq_one

open Classical in
/-- **The blocks fail with probability at most the sum of their failure probabilities.** -/
theorem prob_someBlockFails_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (dec : ∀ i, Decoder (problem (β i) n S)) :
    ∑ E with SomeBlockFails dec E, blockWeight p E ≤ ∑ i, logicalFail p p (dec i) := by
  have hw : ∀ i, IsLocalStochastic ((circuit (β i) n S).depolWeight (strength p p))
      ((circuit (β i) n S).faultRate (strength p p)) := fun i =>
    (circuit (β i) n S).isLocalStochastic_depolWeight
      (strength_nonneg hp hp) fun k => (strength_self p k).le.trans hp1
  refine (sum_filter_exists_le univ (fun i (E : BlockFaults β n S) =>
    (problem (β i) n S).L *ᵥ (F2.indicator (E i) +
      (dec i).decode ((problem (β i) n S).H *ᵥ F2.indicator (E i))) ≠ 0) (blockWeight p)
      (blockWeight_nonneg hp hp1) |> fun h => le_trans (le_of_eq ?_) h).trans ?_
  · refine sum_congr (filter_congr fun E _ => ?_) fun _ _ => rfl
    simp [SomeBlockFails]
  have hle : ∀ i, ∑ Φ with (problem (β i) n S).L *ᵥ (F2.indicator Φ +
      (dec i).decode ((problem (β i) n S).H *ᵥ F2.indicator Φ)) ≠ 0,
      (circuit (β i) n S).depolWeight (strength p p) Φ ≤ logicalFail p p (dec i) := fun i =>
    sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => by
      rw [mem_filter] at hΦ ⊢
      exact ⟨hΦ.1, fun hf => hΦ.2 hf.2⟩) fun Φ _ _ => (hw i).nonneg Φ
  refine sum_le_sum fun i _ => (le_of_eq ?_).trans (hle i)
  -- the marginal of the block `i`
  set R : Finset (circuit (β i) n S).Mech → Prop := fun Φ =>
    (problem (β i) n S).L *ᵥ (F2.indicator Φ +
      (dec i).decode ((problem (β i) n S).H *ᵥ F2.indicator Φ)) ≠ 0 with hR
  set g : ∀ j, Finset (circuit (β j) n S).Mech → ℝ := fun j Φ =>
    if ∀ h : j = i, R (h ▸ Φ) then (circuit (β j) n S).depolWeight (strength p p) Φ else 0 with hg
  have h1 : ∀ E : BlockFaults β n S, (if R (E i) then blockWeight p E else 0) = ∏ j, g j (E j) := by
    intro E
    unfold blockWeight
    by_cases h : R (E i)
    · rw [ite_eq_left h]
      refine prod_congr rfl fun j _ => ?_
      rw [hg]
      refine (ite_eq_left ?_).symm
      rintro rfl
      exact h
    · rw [ite_eq_right h]
      refine (prod_eq_zero (mem_univ i) ?_).symm
      rw [hg]
      exact ite_eq_right fun h' => h (h' rfl)
  rw [sum_filter, sum_congr rfl fun E _ => h1 E, ← Fintype.prod_sum g,
    ← mul_prod_erase univ _ (mem_univ i), prod_eq_one fun j hj => ?_, mul_one]
  · rw [sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    rw [hg]
    simp only [forall_const, hR]
  · rw [← (hw j).sum_eq_one]
    refine sum_congr rfl fun Φ _ => ?_
    rw [hg]
    exact ite_eq_left fun h => absurd h (mem_erase.1 hj).1

/-- **A noisy Clifford part adds the probability of a logical failure** to the weight of the wrong
output, and removes at most this probability from the acceptance. -/
theorem noisyOutput_bounds {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {dec : ∀ i, Decoder (problem (β i) n S)} {ω₀ : Matrix F2 F2 ℂ}
    {out : BlockFaults β n S → Matrix F2 F2 ℂ} (h : IsNoisyClifford dec ω₀ out)
    (hω : ω₀.PosSemidef) (hω1 : ω₀.trace.re ≤ 1) :
    wrongWeight (noisyOutput p out) ≤ wrongWeight ω₀ + ∑ i, logicalFail p p (dec i) ∧
      ω₀.trace.re - ∑ i, logicalFail p p (dec i) ≤ (noisyOutput p out).trace.re := by
  classical
  have hw := blockWeight_nonneg (β := β) (n := n) (S := S) hp hp1
  have hsum := sum_blockWeight (β := β) (n := n) (S := S) hp hp1
  have hF := prob_someBlockFails_le hp hp1 dec
  have hwrong : wrongWeight (noisyOutput p out) = ∑ E, blockWeight p E * wrongWeight (out E) := by
    unfold wrongWeight noisyOutput
    rw [sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine sum_congr rfl fun E _ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have htr : (noisyOutput p out).trace.re = ∑ E, blockWeight p E * (out E).trace.re := by
    unfold noisyOutput
    rw [trace_sum, Complex.re_sum]
    refine sum_congr rfl fun E _ => ?_
    rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [sum_filter] at hF
  constructor
  · have h1 : ∀ E, blockWeight p E * wrongWeight (out E) ≤ blockWeight p E * wrongWeight ω₀ +
        if SomeBlockFails dec E then blockWeight p E else 0 := by
      intro E
      have h0 := mul_nonneg (hw E) (wrongWeight_nonneg hω)
      split_ifs with hE
      · have h2 := mul_le_mul_of_nonneg_left
          ((wrongWeight_le_trace (h.posSemidef E)).trans (h.trace_le E)) (hw E)
        linarith
      · rw [h.ideal E hE, add_zero]
    have h2 := sum_le_sum fun E (_ : E ∈ univ) => h1 E
    rw [sum_add_distrib, ← sum_mul, hsum, one_mul] at h2
    rw [hwrong]
    linarith
  · have h1 : ∀ E, blockWeight p E * ω₀.trace.re -
        (if SomeBlockFails dec E then blockWeight p E else 0) ≤
          blockWeight p E * (out E).trace.re := by
      intro E
      split_ifs with hE
      · have h2 := mul_le_mul_of_nonneg_left hω1 (hw E)
        have h3 := mul_nonneg (hw E) (Complex.nonneg_iff.1 (h.posSemidef E).trace_nonneg).1
        linarith
      · rw [h.ideal E hE, sub_zero]
    have h2 := sum_le_sum fun E (_ : E ∈ univ) => h1 E
    rw [sum_sub_distrib, ← sum_mul, hsum, one_mul] at h2
    rw [htr]
    linarith

end Clifford

/-! ### Injection, postselection and distillation -/

/-- **Fifteen injected magic states in 15-to-1 distillation** (circuit-level noise of rate
`p ≤ 1/62720`, see the introduction of this file for the model).

* The state `|H⟩` is injected at the corner of a patch of distance `m + 1 ≥ 4` by `T + 1` rounds of
  the printed circuit. A run is discarded if a check near the corner fires in the first two rounds
  (`r ≥ 3`). The decoded qubit `τ` is any state with the two decoded expectations given acceptance.
  Its error is at most `δ = (6.8 p + 2.1 · 10⁹ p² + 6 (T + 2) d ρ ^ d) / (1 - 231 r (r + 1) p)`,
  with `d = m + 1` and `ρ = √(980 p)`.
* The Clifford part consists of blocks of `S + 1` rounds on patches of distance `n + 1`. The sum of
  their failure probabilities is at most `M = |I| · 5 (S + 2) (n + 1) ρ ^ (n + 1) / (1 - ρ)`.

The accepted output is the wrong state `Z|T⟩` with weight at most `35 δ ^ 3 + M`, and the protocol
accepts with probability at least `1 - 15 δ - M`. So the error of an accepted output is at most
`(35 δ ^ 3 + M) / (1 - 15 δ - M)`. -/
theorem distilled_injection {m T n S r : ℕ} {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720)
    (hm : 3 ≤ m) (hr : 3 ≤ r) (hrp : 231 * (r * (r + 1)) * p < 1)
    {decX : Decoder (injProblem .X m T)} (hdecX : IsInjectionDecoder p decX)
    {decZ : Decoder (injProblem .Z m T)} (hdecZ : IsInjectionDecoder p decZ)
    {ψ : (Qubit m T → F2) → ℂ}
    (hψ : ψ = cornerKet m T (Real.cos (Real.pi / 8) : ℝ) (Real.sin (Real.pi / 8) : ℝ))
    {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1)
    (hX : (FinTwo.pauliX * τ).trace.re = postselectedExpectation p r decX (vecMulVec ψ (star ψ)))
    (hZ : (FinTwo.pauliZ * τ).trace.re = postselectedExpectation p r decZ (vecMulVec ψ (star ψ)))
    {I : Type} [Fintype I] [DecidableEq I] {β : I → CheckBasis} (hn : 1 ≤ n)
    {dec : ∀ i, Decoder (problem (β i) n S)} (hdec : ∀ i, IsMatchingDecoder p p (dec i))
    {out : BlockFaults β n S → Matrix F2 F2 ℂ}
    (hout : IsNoisyClifford dec (idealDistillation τ) out) {δ M : ℝ}
    (hδ : δ = postselectedError m T p / (1 - 231 * (r * (r + 1)) * p))
    (hM : M = Fintype.card I *
      (5 * (S + 2) * (n + 1) * √(p * 980) ^ (n + 1) / (1 - √(p * 980)))) :
    wrongWeight (noisyOutput p out) ≤ 35 * δ ^ 3 + M ∧
      1 - 15 * δ - M ≤ (noisyOutput p out).trace.re ∧
      (15 * δ + M < 1 → wrongWeight (noisyOutput p out) / (noisyOutput p out).trace.re ≤
        (35 * δ ^ 3 + M) / (1 - 15 * δ - M)) := by
  obtain ⟨hF, -, -, -⟩ :=
    postselected_magic_state hp hp0 hm hr hrp hdecX hdecZ hψ hτ hτ1 hX hZ hδ
  obtain ⟨q, hq⟩ : ∃ q : ℝ, (magicProjector * τ).trace.re = 1 - q := ⟨1 - _, by ring⟩
  have hqδ : q ≤ δ := by linarith
  obtain ⟨hq0, -⟩ := infidelity_mem hτ hτ1 hq
  obtain ⟨h1, h2, h3⟩ := idealDistillation_bounds hτ hτ1 hq
  have hblocks : ∑ i, logicalFail p p (dec i) ≤ M := by
    rw [hM, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ =>
      eightStep_logicalFail_le hp (by linarith) hn (hdec i)
  obtain ⟨h4, h5⟩ := noisyOutput_bounds hp.le (by linarith) hout
    (posSemidef_idealDistillation hτ hτ1) h3
  have hcube : q ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ hq0 hqδ 3
  have hwrong : wrongWeight (noisyOutput p out) ≤ 35 * δ ^ 3 + M := by linarith
  have hacc : 1 - 15 * δ - M ≤ (noisyOutput p out).trace.re := by linarith
  refine ⟨hwrong, hacc, fun hlt => ?_⟩
  have hM0 : 0 ≤ M := (sum_nonneg fun i _ => ?_).trans hblocks
  · have hδ0 : 0 ≤ δ := hq0.trans hqδ
    exact div_le_div₀ (by positivity) hwrong (by linarith) hacc
  · have hw := (circuit (β i) n S).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
      fun k => (strength_self p k).le.trans (by linarith)
    exact sum_nonneg fun Φ _ => hw.nonneg Φ

end FowlerCircuit

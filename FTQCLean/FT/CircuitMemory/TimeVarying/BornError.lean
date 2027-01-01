/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.HDual
import FTQCLean.FT.Decoding.DecoderLaw
import FTQCLean.Semantics.CheckRegion

/-!
# The decoded error of an extraction circuit is the failure probability of its decoder

The circuit `circT S` extracts the checks of a time-varying schedule and reads out parities `W o`
of its `Z`-type measurements. On the input, `W o` measures the operator `Z^{z_o}`, where
`z_o = dReg (W o) 0` is its data region at the start. The Hadamard-dual circuit measures `X^{z_o}`.
We treat both circuits together, with the basis `b` of the measured operators.

The inputs are the states of the data that are stabilized by the operators of `B` in the basis `b`,
together with fresh ancillas (`inputCode b B`). The *decoded error* `bornErr` is the total variation
distance between the law of the decoded outcomes of the noisy circuit and the joint Born law of the
operators `z_o` on the input. For every noise,

* it is at most the failure probability of the decoder on the detector error model, on every input
  (`bornErr_le_failProb`);
* it is equal to the failure probability on the input with all data in `|0⟩` (`|+⟩` for `b = X`)
  (`bornErr_basisInput`).

So the best bound for all inputs is the failure probability, and every upper or lower bound for the
circuit is a bound for a classical decoding problem.

The proof: a parity of `Z`-type measurements is a measurement of the back-propagated operator on
the input (`FlatCircuit.sum_cleanDetObsProb_eq`). This operator is of type `b` on the region of the
parity (`Determinism.lean`), which is trivial on the ancillas in the conjugate basis. For a detector
the region lies in `B`, so the noiseless detector is `0`. Then `tvDist_mixedDecodedOutLaw_le` and
`tvDist_mixedDecodedOutLaw_eq` apply.

## Main definitions

* `CSSExtraction.inputCode b B`: the stabilizer code of the inputs.
* `CSSExtraction.basisInput b`: the product input `|0⟩` or `|+⟩`.
* `TVExtraction.bornErr`: the decoded error.
-/

open Finset Matrix FlatCircuit ComposableFT

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ}

/-- The vector of a data operator on the qubits of the extraction circuit: zero on the
ancillas. -/
def dataZ (v : V → F2) : Qb V S T → F2 := Sum.elim v 0

variable [DecidableEq V] [Fintype V]

/-- The stabilizers of the input in the measured basis: the data part lies in `B`, the part on the
ancillas of the conjugate checks vanishes, the part on the other ancillas is free. -/
def inputCZ (B : LinearCode F2 V) : LinearCode F2 (Qb V S T) where
  carrier := {z | (fun q => z (dq q)) ∈ B ∧ ∀ r a, z (xa r a) = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨B.add_mem hx hy, fun r a => by simp [hx' r a, hy' r a]⟩
  zero_mem' := ⟨B.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨B.smul_mem c hx, fun r a => by simp [hx' r a]⟩

omit [DecidableEq V] in
theorem dotProduct_input {B : LinearCode F2 V} {x y : Qb V S T → F2} (hx : x ∈ inputCX ⊥)
    (hy : y ∈ inputCZ B) : x ⬝ᵥ y = 0 := by
  have h0 : ∀ q, x (dq q) = 0 := fun q => congrFun ((Submodule.mem_bot F2).1 hx.1) q
  simp only [dotProduct_qb, h0, hx.2, hy.2, mul_zero, zero_mul, sum_const_zero, add_zero]

/-- The input code as a CSS code. For `b = Z` the data has the `Z`-stabilizers `B`, the ancillas of
the `X`-checks are in `|+⟩` and those of the `Z`-checks in `|0⟩`; for `b = X` the bases are
exchanged. -/
def inputCSS (S : Sched V) (T : ℕ) (b : CheckBasis) (B : LinearCode F2 V) : CSSCode (Qb V S T) :=
  match b with
  | .Z => ⟨inputCX ⊥, inputCZ B, fun _ hx => LinearCode.mem_dual.2 fun _ hy =>
      (dotProduct_comm _ _).trans (dotProduct_input hx hy)⟩
  | .X => ⟨inputCZ B, inputCX ⊥, fun _ hy =>
      LinearCode.mem_dual.2 fun _ hx => dotProduct_input hx hy⟩

/-- **The input code** of a logical experiment in the basis `b`: the data is stabilized by the
operators of `B` in the basis `b`, and the ancillas are fresh. -/
def inputCode (S : Sched V) (T : ℕ) (b : CheckBasis) (B : LinearCode F2 V) : StabCode (Qb V S T) :=
  (inputCSS S T b B).toStabCode

omit [DecidableEq V] in
theorem ofVec_mem_inputCode {b : CheckBasis} {B : LinearCode F2 V} {u : Qb V S T → F2}
    (hu : u ∈ inputCZ B) : b.ofVec u ∈ inputCode S T b B := by
  cases b
  · exact CSSCode.ofX_mem_toStabCode hu
  · exact CSSCode.ofZ_mem_toStabCode hu

/-- **The product input** of the basis `b`: all data qubits in `|0⟩` for `b = Z`, in `|+⟩` for
`b = X`, and the ancillas as in `inputCode`. -/
noncomputable def basisInput (S : Sched V) (T : ℕ) (b : CheckBasis) : (Qb V S T → F2) → ℂ :=
  cssZeroState (inputCSS S T b ⊤)

theorem basisInput_mem_top (b : CheckBasis) :
    basisInput S T b ∈ (inputCode S T b ⊤).codeSpace :=
  StabCode.codeSpace_anti (Gadget.toStabCode_le_steaneZeroCSS _)
    (cssZeroState_mem_zeroCodeSpace _)

omit [DecidableEq V] in
theorem inputCode_mono (b : CheckBasis) {B B' : LinearCode F2 V} (h : B ≤ B') :
    inputCode S T b B ≤ inputCode S T b B' := by
  have h' : inputCZ (S := S) (T := T) B ≤ inputCZ B' := fun _ hx => ⟨h hx.1, hx.2⟩
  intro P hP
  cases b
  · exact ⟨h' hP.1, hP.2⟩
  · exact ⟨hP.1, h' hP.2.1, hP.2.2⟩

/-- The product input is a state of every input code. -/
theorem basisInput_mem (b : CheckBasis) (B : LinearCode F2 V) :
    basisInput S T b ∈ (inputCode S T b B).codeSpace :=
  StabCode.codeSpace_anti (inputCode_mono b le_top) (basisInput_mem_top b)

theorem basisInput_norm (b : CheckBasis) :
    star (basisInput S T b) ⬝ᵥ basisInput S T b = 1 :=
  cssZeroState_norm _

/-- **The joint Born law of the data operators** `z o` in the basis `b` on the input `ψ`. -/
noncomputable def dataLaw {O : Type} [Fintype O] [DecidableEq O] (b : CheckBasis) (z : O → V → F2)
    (ψ : (Qb V S T → F2) → ℂ) : (O → F2) → ℝ :=
  bornLaw (fun s => b.ofVec (dataZ (∑ o, s o • z o))) ψ

/-- On the product input all data operators have the value `0`. -/
theorem dataLaw_basisInput {O : Type} [Fintype O] [DecidableEq O] (b : CheckBasis)
    (z : O → V → F2) : dataLaw b z (basisInput S T b) = pointDistOn 0 := by
  funext o
  have hfix : ∀ s : O → F2, Pauli.toMatrix (b.ofVec (dataZ (∑ o, s o • z o))) *ᵥ
      basisInput S T b = basisInput S T b := fun s =>
    basisInput_mem_top b _ (ofVec_mem_inputCode ⟨Submodule.mem_top, fun _ _ => rfl⟩)
  simp only [dataLaw, bornLaw, hfix, basisInput_norm, mul_one]
  rw [F2.sum_neg_one_pow_dotProduct]
  by_cases ho : o = 0
  · simp [ho, pointDistOn]
  · simp [pointDistOn, ho]

end CSSExtraction

namespace TVExtraction

open CSSExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

/-! ### Back-propagation -/

omit [Fintype V] in
theorem isCnotInstr_slotInstr (σ : Slot V S.sh T) : (slotInstr σ).IsCnotInstr := by
  rcases σ with ⟨r, (⟨a, k⟩ | ⟨b, k⟩ | a | b)⟩ | q
  · simp only [slotInstr]; split <;> trivial
  · simp only [slotInstr]; split <;> trivial
  · trivial
  · trivial
  · trivial

/-- Every instruction of the circuit is a `CNOT`, an identity or a measurement. -/
theorem isCnotInstr_circT : ∀ instr ∈ circT S, instr.IsCnotInstr := by
  intro instr h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  obtain ⟨σ, -, hσ⟩ := exists_code_eq i hi
  rw [hσ]
  exact isCnotInstr_slotInstr σ

/-- Every instruction of the dual circuit is a `CNOT`, an identity or a measurement. -/
theorem isCnotInstr_circHT : ∀ instr ∈ circHT S, instr.IsCnotInstr := by
  intro instr h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  have hci := isCnotInstr_circT i hi
  rcases i with g | P
  · cases g with
    | CNOT a b h => trivial
    | pauli P =>
      change P = 1 at hci
      subst hci
      rfl
    | H _ => exact hci.elim
    | S _ => exact hci.elim
    | CZ _ _ _ => exact hci.elim
  · trivial

/-- **A `Z`-supported mask back-propagates to the `Z`-type operator on its region**, with trivial
phase. -/
theorem backPropPauli_circT {w : Fin (circT S).numMeas → F2} (hw : ZSupp w) :
    backPropPauli (circT S) w = Pauli.ofZ (region w 0) := by
  obtain ⟨v, hv⟩ := backPropPauli_eq_ofZ (circT S) w isCnotInstr_circT fun m hm => by
    by_cases h : ∃ ℓ, m = mIdx ℓ
    · obtain ⟨ℓ, rfl⟩ := h
      exact ⟨_, by rw [measPauli_mIdx]; rfl⟩
    · push Not at h
      exact absurd (hw m h) hm
  have hs := toSymp_backPropPauli (circT S) w
  rw [← backPropSympAt_zero, backPropSympAt_eq_region hw (0 : Fin ((circT S).length + 1)), hv]
    at hs
  have hz := congrArg Symp.z hs
  simp only [GenPauli.toSymp_ofZ, Symp.z_mk, Fin.val_zero] at hz
  rw [hv, hz]

/-- **A `Z`-supported mask back-propagates through the dual circuit to the `X`-type operator on
its region**, with trivial phase. -/
theorem backPropPauli_circHT {w : Fin (circT S).numMeas → F2} (hw : ZSupp w) :
    backPropPauli (circHT S) (fun m => w (hMeas (circT S) m)) = Pauli.ofX (region w 0) := by
  obtain ⟨v, hv⟩ := backPropPauli_eq_ofX (circHT S) _ isCnotInstr_circHT fun m hm => by
    by_cases h : ∃ ℓ, hMeas (circT S) m = mIdx ℓ
    · obtain ⟨ℓ, hℓ⟩ := h
      exact ⟨_, by rw [measPauli_hc, hℓ, measPauli_mIdx]; rfl⟩
    · push Not at h
      exact absurd (hw _ h) hm
  have hs := toSymp_backPropPauli (circHT S) (fun m => w (hMeas (circT S) m))
  rw [backPropSymp_hc _ isZInstr_circT, ← backPropSympAt_zero,
    backPropSympAt_eq_region hw (0 : Fin ((circT S).length + 1)), hv] at hs
  have hx := congrArg Symp.x hs
  simp only [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.x_mk, Symp.x_hswap, Symp.z_mk,
    Fin.val_zero] at hx
  rw [hv, hx]

/-! ### The noiseless circuit -/

variable {O : Type} [Fintype O] [DecidableEq O]
variable {E : Finset (Fin (T + 2) × Fin S.sh.nZ)} {W : O → Fin (circT S).numMeas → F2}

/-- **The noiseless circuit.** Let `c` be a circuit in which the detectors and the observables
back-propagate to the operators in the basis `b` on their regions. If the detectors are
deterministic, they are `0` on every input of `inputCode b B`, and the law of the observables is the
Born law of the data operators on their regions. -/
theorem clean_of_backProp (b : CheckBasis) {B : LinearCode F2 V}
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (hW : ∀ o, DetCond ⊥ (W o)) {c : FlatCircuit (Qb V S.sh T)} (hc : MeasHermitian c)
    (δ : DetectorData c (Fin (T + 2) × Fin S.sh.nZ) O)
    (hD : ∀ d, IsCommutingCheck c (δ.det.row d) ∧
      backPropPauli c (δ.det.row d) = b.ofVec (region (detRowE E d : _ → F2) 0))
    (hO : ∀ s : O → F2, IsCommutingCheck c (s ᵥ* δ.obs) ∧
      backPropPauli c (s ᵥ* δ.obs) = b.ofVec (region (∑ o, s o • W o) 0))
    {ψ : (Qb V S.sh T → F2) → ℂ} (hψ : ψ ∈ (inputCode S.sh T b B).codeSpace) :
    (∀ d o, d ≠ 0 → cleanDetObsProb c δ (vecMulVec ψ (star ψ)) (d, o) = 0) ∧
      cleanObsLaw c δ (vecMulVec ψ (star ψ)) = dataLaw b (fun o => dReg (W o) 0) ψ := by
  constructor
  · refine fun d o hd => cleanDetObsProb_eq_zero_of_mem c hc δ (fun k => (hD k).1)
      (fun k => ?_) hψ d o hd
    rw [(hD k).2]
    refine ofVec_mem_inputCode ?_
    have h : DetCond B.dual (detRowE E k : Fin (circT S).numMeas → F2) := by
      unfold detRowE
      split_ifs with hk
      · exact ⟨zSupp_zero, by rw [dReg_zero]; exact Submodule.zero_mem _,
          fun r a => by rw [dReg_zero]; exact dotProduct_zero _⟩
      · exact hdet k hk
    exact ⟨by simpa only [region_zero_dq, LinearCode.dual_dual] using h.2.1,
      fun r a => (region_zero_xa _ r a).trans (h.2.2 r a)⟩
  · funext o
    rw [cleanObsLaw, sum_cleanDetObsProb_eq c hc δ fun s => (hO s).1]
    unfold dataLaw bornLaw
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    set w : Fin (circT S).numMeas → F2 := ∑ o, s o • W o with hw
    have hX : ∀ r a, S.hX r a ⬝ᵥ dReg w r.val = 0 := fun r a => by
      simp only [hw, dReg_sum, dReg_smul, dotProduct_sum, dotProduct_smul, (hW _).2.2, smul_zero,
        Finset.sum_const_zero]
    have hu : region w 0 + dataZ (dReg w 0) ∈ inputCZ (S := S.sh) (T := T) B := by
      refine ⟨?_, fun r a => ?_⟩
      · have e : (fun q => (region w 0 + dataZ (dReg w 0) : Qb V S.sh T → F2) (dq q)) = 0 := by
          funext q
          simpa only [Pi.add_apply, region_zero_dq, dataZ, Sum.elim_inl] using
            congrFun (F2.vec_add_self (dReg w 0)) q
        rw [e]
        exact B.zero_mem
      · change region w 0 (xa r a) + 0 = 0
        rw [region_zero_xa, hX, add_zero]
    have hsplit : region w 0 = dataZ (dReg w 0) + (region w 0 + dataZ (dReg w 0)) := by
      rw [add_comm (region w 0), ← add_assoc, F2.vec_add_self, zero_add]
    have hreg : dReg w 0 = ∑ o, s o • dReg (W o) 0 := by simp only [hw, dReg_sum, dReg_smul]
    rw [(hO s).2, hsplit, CheckBasis.ofVec_add, map_mul, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_comm _ (star ψ), ← Matrix.mulVec_mulVec,
      hψ _ (ofVec_mem_inputCode hu), hreg]

omit [DecidableEq O] in
theorem vecMul_obs_detectorsTM (s : O → F2) :
    s ᵥ* (detectorsTM S E W).obs = ∑ i, s i • W i := by
  funext m
  simp [Matrix.vecMul, dotProduct, detectorsTM, Finset.sum_apply]

omit [DecidableEq O] in
theorem zSupp_sum_smul (hW : ∀ o, DetCond ⊥ (W o)) (s : O → F2) : ZSupp (∑ i, s i • W i) :=
  ZSupp.sum _ fun i _ => (hW i).1.smul (s i)

/-- The noiseless circuit `circT S` (`clean_of_backProp` with `b = Z`). -/
theorem clean_circT {B : LinearCode F2 V}
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (hW : ∀ o, DetCond ⊥ (W o)) {ψ : (Qb V S.sh T → F2) → ℂ}
    (hψ : ψ ∈ (inputCode S.sh T .Z B).codeSpace) :
    (∀ d o, d ≠ 0 → cleanDetObsProb (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) (d, o) =
        0) ∧
      cleanObsLaw (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) =
        dataLaw .Z (fun o => dReg (W o) 0) ψ :=
  clean_of_backProp .Z hdet hW measHermitian_circT (detectorsTM S E W)
    (fun d => show IsCommutingCheck _ (detRowE E d) ∧ backPropPauli _ (detRowE E d) = _ from
      ⟨isCommutingCheck_of_zSupp (zSupp_detRowE E d), backPropPauli_circT (zSupp_detRowE E d)⟩)
    (fun s => by
      rw [vecMul_obs_detectorsTM]
      exact ⟨isCommutingCheck_of_zSupp (zSupp_sum_smul hW s),
        backPropPauli_circT (zSupp_sum_smul hW s)⟩) hψ

/-- The noiseless dual circuit (`clean_of_backProp` with `b = X`). -/
theorem clean_circHT {B : LinearCode F2 V}
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (hW : ∀ o, DetCond ⊥ (W o)) {ψ : (Qb V S.sh T → F2) → ℂ}
    (hψ : ψ ∈ (inputCode S.sh T .X B).codeSpace) :
    (∀ d o, d ≠ 0 → cleanDetObsProb (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) (d, o) =
        0) ∧
      cleanObsLaw (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) =
        dataLaw .X (fun o => dReg (W o) 0) ψ :=
  clean_of_backProp .X hdet hW measHermitian_circHT (detectorsHTM S E W)
    (fun d => show IsCommutingCheck _ (fun m => detRowE E d (hMeas (circT S) m)) ∧
        backPropPauli _ (fun m => detRowE E d (hMeas (circT S) m)) = _ from
      ⟨(isCommutingCheck_hc _ isZInstr_circT _).2 (isCommutingCheck_of_zSupp (zSupp_detRowE E d)),
        backPropPauli_circHT (zSupp_detRowE E d)⟩)
    (fun s => by
      have h : s ᵥ* (detectorsHTM S E W).obs =
          fun m => (∑ i, s i • W i) (hMeas (circT S) m) := by
        funext m
        simp [Matrix.vecMul, dotProduct, hDet, detectorsTM, Finset.sum_apply]
      rw [h]
      exact ⟨(isCommutingCheck_hc _ isZInstr_circT _).2
        (isCommutingCheck_of_zSupp (zSupp_sum_smul hW s)),
        backPropPauli_circHT (zSupp_sum_smul hW s)⟩) hψ

/-! ### The decoded error -/

variable (S) in
/-- **The decoded error** of a logical experiment in the basis `b`: the total variation distance
between the decoded outcomes of the observables `W` in the noisy circuit with input `ψ` and the
Born law, on `ψ`, of the operators in the basis `b` on the data regions of the `W o`. The detectors
are the comparisons outside `E`, `wt` is the distribution of the fault path, and an abort of the
decoder counts as an error. For `b = Z` the circuit is `circT S`, for `b = X` its Hadamard dual,
which has the same detector error model. -/
noncomputable def bornErr (b : CheckBasis) (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (dec : Decoder (memDemTM S E W))
    (ψ : (Qb V S.sh T → F2) → ℂ) (wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ) : ℝ :=
  match b with
  | .Z => tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec 0
      (vecMulVec ψ (star ψ)) wt) (liftIdeal (dataLaw .Z (fun o => dReg (W o) 0) ψ))
  | .X => tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S)
      ⟨dec.decode⟩ 0 (vecMulVec ψ (star ψ)) wt)
      (liftIdeal (dataLaw .X (fun o => dReg (W o) 0) ψ))

omit [DecidableEq O] in
theorem failProb_circHT (dec : Decoder (memDemTM S E W))
    (wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ) :
    Decoder.failProb (P := dem (circHT S) (detectorsHTM S E W) (faultModelHT S)) ⟨dec.decode⟩ wt =
      dec.failProb wt := by
  have h : ∀ P : DistProblem _ _ _, P = memDemTM S E W →
      Decoder.failProb (P := P) ⟨dec.decode⟩ wt = dec.failProb wt := by rintro _ rfl; rfl
  exact h _ (dem_circHT E W)

variable (b : CheckBasis) {B : LinearCode F2 V}
  (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
  (hW : ∀ o, DetCond ⊥ (W o)) (dec : Decoder (memDemTM S E W))
  {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} (hw0 : ∀ F, 0 ≤ wt F) (hw1 : ∑ F, wt F = 1)
include hdet hW hw0 hw1

/-- **The decoded error is at most the failure probability of the decoder**, on every input state of
`inputCode b B`, if the detectors are deterministic on these inputs. -/
theorem bornErr_le_failProb {ψ : (Qb V S.sh T → F2) → ℂ}
    (hψ : ψ ∈ (inputCode S.sh T b B).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    bornErr S b E W dec ψ wt ≤ dec.failProb wt := by
  cases b
  · obtain ⟨hz, hlaw⟩ := clean_circHT hdet hW hψ
    rw [bornErr, ← hlaw, ← failProb_circHT]
    exact tvDist_mixedDecodedOutLaw_le _ _ _ _ hz
      (isProbDist_cleanObsLaw _ measHermitian_circHT _ hnorm) hw0 hw1
  · obtain ⟨hz, hlaw⟩ := clean_circT hdet hW hψ
    rw [bornErr, ← hlaw]
    exact tvDist_mixedDecodedOutLaw_le _ _ _ _ hz
      (isProbDist_cleanObsLaw _ measHermitian_circT _ hnorm) hw0 hw1

/-- **On the product input the decoded error is the failure probability of the decoder**, for every
decoder and every noise. -/
theorem bornErr_basisInput :
    bornErr S b E W dec (basisInput S.sh T b) wt = dec.failProb wt := by
  have hψ := basisInput_mem (S := S.sh) (T := T) b B
  cases b
  · obtain ⟨hz, hlaw⟩ := clean_circHT hdet hW hψ
    rw [dataLaw_basisInput] at hlaw
    rw [bornErr, dataLaw_basisInput, liftIdeal_pointDistOn, ← failProb_circHT]
    exact tvDist_mixedDecodedOutLaw_eq _ _ _ _ hz hlaw hw0 hw1
  · obtain ⟨hz, hlaw⟩ := clean_circT hdet hW hψ
    rw [dataLaw_basisInput] at hlaw
    rw [bornErr, dataLaw_basisInput, liftIdeal_pointDistOn]
    exact tvDist_mixedDecodedOutLaw_eq _ _ _ _ hz hlaw hw0 hw1

end TVExtraction

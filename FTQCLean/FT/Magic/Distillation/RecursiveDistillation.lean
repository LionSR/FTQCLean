/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Distillation.BravyiKitaevThresholds
import FTQCLean.Codes.Quantum.Distillation.Hilbert

/-!
# Recursive distillation as one protocol on `ρ^{⊗ k^r}`

Bravyi–Kitaev (quant-ph/0403025v2, §IV for the `T`-type five-to-one protocol, §VI for the
`H`-type fifteen-to-one protocol) iterate a distillation round: round `r + 1` is run on `k`
outputs of round `r`, so `r` rounds consume `k^r` copies of `ρ`. This file composes the rounds
into one post-selected map on the register of `k^r` qubits and computes its output on the input
`ρ^{⊗ k^r}`.

* `RecursiveDistillation.tensorMap L ν`: the tensor power `L^{⊗ν}` of a linear map `L` of
  matrices, `L^{⊗ν}(⊗_i σ_i) = ⊗_i L(σ_i)` (`tensorMap_piKron`).
* `RecursiveDistillation.protocol Φ r`: the composition of `r` levels of a round
  `Φ : M_{2^k} → M_2` on `k` qubits indexed by `ν`, a linear map on the register `Reg ν r` of
  `k^r` qubits, nested as `k` blocks of `k^{r-1}` qubits;
  `protocol Φ (r + 1) = Φ ∘ protocol(Φ, r)^{⊗k}`.
* `RecursiveDistillation.protocol_inputPow`: on `ρ^{⊗ k^r}` the output is `a_r` times the
  normalized output `normIter Φ ρ r` of the round-by-round recursion, with
  `a_{r+1} = a_r^k · tr Φ(normIter_r^{⊗k})`; `trace_protocol_inputPow`: `a_r` is the acceptance
  probability.
* `T`-type: `RecursiveDistillation.roundT z` is the five-to-one round of
  `FaceDistillation.protocol135Output`; `bk_theorem1_protocol`: for
  `F_T(ρ)² > (1 + √(3/7))/2` the composed protocol on `ρ^{⊗5^r}` accepts with positive probability
  and its normalized output tends to `|T₀⟩⟨T₀|`.
* `H`-type: `RecursiveDistillation.roundH` is the fifteen-to-one round of
  `DistillationHilbert.protocol132Kraus`; `bk_theorem2_protocol`: below the threshold
  `bk15Threshold` the composed protocol on `ρ^{⊗15^r}` accepts with positive probability and its
  normalized output tends to the magic state.

**Scope restriction (universality):** the conclusion is the distillation statement (positive
acceptance, convergence of the normalized output to the magic state). The source's conclusion
"universal quantum computation" additionally needs the distilled states to be consumed by gate
teleportation and the density of the Clifford group with the `π/8` gate
(`cliffordT_dense_specialUnitaryGroup`), with the error of the approximate magic states carried
through; that combination is not stated (`docs/paper-gaps/bk05_thresholds_assembly.tex`).
-/

open Matrix Filter Topology

namespace RecursiveDistillation

/-! ### Tensor powers of linear maps of matrices -/

private theorem piKron_pi_smul {ν A B : Type*} [Fintype ν] (c : ν → ℂ)
    (M : ν → Matrix A B ℂ) :
    piKron (fun i ↦ c i • M i) = (∏ i, c i) • piKron M := by
  ext x y
  simp [piKron_apply, Finset.prod_mul_distrib]

section TensorMap

variable {A B : Type*} [Fintype A] [DecidableEq A]
variable (L : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (ν : Type*) [Fintype ν] [DecidableEq ν]

/-- The tensor power `L^{⊗ν}` of a linear map of matrices: on matrix units
`⊗_i |a_i⟩⟨b_i|` it is `⊗_i L(|a_i⟩⟨b_i|)`. -/
noncomputable def tensorMap : Matrix (ν → A) (ν → A) ℂ →ₗ[ℂ] Matrix (ν → B) (ν → B) ℂ where
  toFun σ := ∑ z : ν → A × A, σ (fun i ↦ (z i).1) (fun i ↦ (z i).2) •
    piKron fun i ↦ L (single (z i).1 (z i).2 1)
  map_add' σ τ := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c σ := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private theorem sum_piKron_local {ν A B : Type*} [Fintype ν] [DecidableEq ν]
    {J : Type*} [Fintype J] (M : ν → J → Matrix A B ℂ) :
    ∑ z : ν → J, piKron (fun i ↦ M i (z i)) = piKron (fun i ↦ ∑ j : J, M i j) := by
  ext x y
  simp only [Matrix.sum_apply, piKron_apply, Fintype.prod_sum]

/-- `L^{⊗ν}(⊗_i σ_i) = ⊗_i L(σ_i)`. -/
theorem tensorMap_piKron (σ : ν → Matrix A A ℂ) :
    tensorMap L ν (piKron σ) = piKron fun i ↦ L (σ i) := by
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, piKron_apply]
  have hterm : ∀ z : ν → A × A,
      (∏ i, σ i (z i).1 (z i).2) • piKron (fun i ↦ L (single (z i).1 (z i).2 1)) =
        piKron (fun i ↦ σ i (z i).1 (z i).2 • L (single (z i).1 (z i).2 1)) :=
    fun z => (piKron_pi_smul (fun i => σ i (z i).1 (z i).2) _).symm
  simp_rw [hterm]
  rw [sum_piKron_local (fun i (c : A × A) ↦ σ i c.1 c.2 • L (single c.1 c.2 1))]
  congr 1
  funext i
  simp_rw [← LinearMap.map_smul, ← map_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [matrix_eq_sum_single (σ i)]
  simp [Matrix.smul_single]

end TensorMap

/-! ### The register of `k^r` qubits and the composed protocol -/

/-- The register of `k^r` qubits (`k` the number of elements of `ν`), nested as `k` blocks
of `k^{r-1}` qubits. -/
def Reg (ν : Type) : ℕ → Type
  | 0 => F2
  | r + 1 => ν → Reg ν r

variable {ν : Type} [Fintype ν] [DecidableEq ν]

instance instFintypeReg : (r : ℕ) → Fintype (Reg ν r)
  | 0 => inferInstanceAs (Fintype F2)
  | r + 1 => letI : Fintype (Reg ν r) := instFintypeReg r; inferInstanceAs (Fintype (ν → Reg ν r))

instance instDecidableEqReg : (r : ℕ) → DecidableEq (Reg ν r)
  | 0 => inferInstanceAs (DecidableEq F2)
  | r + 1 =>
    letI : DecidableEq (Reg ν r) := instDecidableEqReg r
    inferInstanceAs (DecidableEq (ν → Reg ν r))

variable (Φ : Matrix (ν → F2) (ν → F2) ℂ →ₗ[ℂ] Matrix F2 F2 ℂ)

/-- The protocol of `r` levels of the round `Φ`: level `r + 1` applies `Φ` to the outputs of `k`
copies of the protocol of level `r`, each on its own block of `k^r` qubits. -/
noncomputable def protocol : (r : ℕ) → Matrix (Reg ν r) (Reg ν r) ℂ →ₗ[ℂ] Matrix F2 F2 ℂ
  | 0 => LinearMap.id
  | r + 1 => Φ ∘ₗ tensorMap (protocol r) ν

/-- The input `ρ^{⊗ k^r}` on the register `Reg ν r`. -/
noncomputable def inputPow (ρ : Matrix F2 F2 ℂ) : (r : ℕ) → Matrix (Reg ν r) (Reg ν r) ℂ
  | 0 => ρ
  | r + 1 => piKron fun _ : ν ↦ inputPow ρ r

/-- The round-by-round recursion: round `r + 1` is run on `k` independent copies of the
normalized output of round `r`. -/
noncomputable def normIter (ρ : Matrix F2 F2 ℂ) : ℕ → Matrix F2 F2 ℂ
  | 0 => ρ
  | r + 1 => (Φ (piKron fun _ : ν ↦ normIter ρ r)).trace⁻¹ •
      Φ (piKron fun _ : ν ↦ normIter ρ r)

/-- The acceptance probability of `r` levels: `a_0 = 1`,
`a_{r+1} = a_r^k · tr Φ(normIter_r^{⊗k})`, with `k` the number of elements of `ν`. -/
noncomputable def accIter (ρ : Matrix F2 F2 ℂ) : ℕ → ℂ
  | 0 => 1
  | r + 1 => accIter ρ r ^ Fintype.card ν * (Φ (piKron fun _ : ν ↦ normIter Φ ρ r)).trace

/-- **The composed protocol on `ρ^{⊗ k^r}`.** If every round of the recursion is accepted with
nonzero probability, the output of `r` levels on `ρ^{⊗ k^r}` is `a_r` times the normalized
output of the round-by-round recursion. -/
theorem protocol_inputPow (ρ : Matrix F2 F2 ℂ)
    (h : ∀ r, (Φ (piKron fun _ : ν ↦ normIter Φ ρ r)).trace ≠ 0) (r : ℕ) :
    protocol Φ r (inputPow ρ r) = accIter Φ ρ r • normIter Φ ρ r := by
  induction r with
  | zero =>
    change ρ = (1 : ℂ) • ρ
    rw [one_smul]
  | succ r ih =>
    change Φ (tensorMap (protocol Φ r) ν (piKron fun _ : ν ↦ inputPow ρ r)) = _
    rw [tensorMap_piKron, ih, piKron_pi_smul, Finset.prod_const, Finset.card_univ,
      LinearMap.map_smul]
    simp only [accIter, normIter, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ (h r), mul_one]

/-- The acceptance probability of the composed protocol is `a_r` when `tr ρ = 1`. -/
theorem trace_protocol_inputPow (ρ : Matrix F2 F2 ℂ) (hρ : ρ.trace = 1)
    (h : ∀ r, (Φ (piKron fun _ : ν ↦ normIter Φ ρ r)).trace ≠ 0) (r : ℕ) :
    (protocol Φ r (inputPow ρ r)).trace = accIter Φ ρ r := by
  rw [protocol_inputPow Φ ρ h, Matrix.trace_smul, smul_eq_mul]
  cases r with
  | zero => simp [normIter, hρ]
  | succ r => rw [normIter, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (h r), mul_one]

/-! ### Twirls as linear maps -/

/-- Twirling `ρ ↦ (1/m) ∑_{j < m} U^j ρ U^{j†}` as a linear map. -/
noncomputable def powAvgLin {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (m : ℕ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := MagicTwirl.powAvg U m
  map_add' σ τ := by
    simp only [MagicTwirl.powAvg, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
      smul_add]
  map_smul' c σ := by
    simp only [MagicTwirl.powAvg, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
      RingHom.id_apply, smul_comm c]

/-! ### Theorem 1: the `T`-type five-to-one protocol -/

section TType

open FaceDistillation MagicTwirl FiveQubit513 BravyiKitaevThresholds

/-- One round of the five-to-one protocol (Bravyi–Kitaev §IV, Gottesman Protocol 13.5) as a
linear map of five-qubit matrices: twirl each qubit by `R`, project onto the five-qubit code,
decode with the encoder of `z`, and correct. -/
noncomputable def roundT (z : cyclicTransversalFrame.ZeroState) :
    Matrix (Fin 5 → F2) (Fin 5 → F2) ℂ →ₗ[ℂ] Matrix F2 F2 ℂ where
  toFun σ := corrYH * toQubit ((cyclicTransversalFrame.encoderMatrix z)ᴴ *
    (cyclic.projector * tensorMap (powAvgLin rGate 3) (Fin 5) σ * cyclic.projector) *
      cyclicTransversalFrame.encoderMatrix z) * corrYHᴴ
  map_add' σ τ := by
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, toQubit, Matrix.submatrix_add,
      Pi.add_apply]
  map_smul' c σ := by
    simp only [LinearMap.map_smul, Matrix.mul_smul, Matrix.smul_mul, toQubit,
      Matrix.submatrix_smul, RingHom.id_apply, Pi.smul_apply]

theorem roundT_apply (z : cyclicTransversalFrame.ZeroState)
    (σ : Matrix (Fin 5 → F2) (Fin 5 → F2) ℂ) :
    roundT z σ = corrYH * toQubit ((cyclicTransversalFrame.encoderMatrix z)ᴴ *
      (cyclic.projector * tensorMap (powAvgLin rGate 3) (Fin 5) σ * cyclic.projector) *
        cyclicTransversalFrame.encoderMatrix z) * corrYHᴴ :=
  rfl

theorem roundT_piKron (z : cyclicTransversalFrame.ZeroState) (ρ : Matrix F2 F2 ℂ) :
    roundT z (piKron fun _ : Fin 5 ↦ ρ) = protocol135Output z ρ := by
  rw [roundT_apply, tensorMap_piKron]
  rfl

theorem normIter_roundT (z : cyclicTransversalFrame.ZeroState) (ρ : Matrix F2 F2 ℂ) (r : ℕ) :
    normIter (roundT z) ρ r = roundIter z ρ r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [normIter, ih, roundT_piKron]; rfl

/-- **Bravyi–Kitaev Theorem 1, as one protocol on `ρ^{⊗5^r}`.** Let `ρ` be a one-qubit state
of trace `1` with `F_T(ρ)² = ⟨T₀|ρ|T₀⟩ = 1 - ε > (1 + √(3/7))/2`. The protocol of `r` levels of
the five-to-one round, run on `ρ^{⊗5^r}`, accepts with a positive probability `a_r`, and its
normalized accepted output tends to `|T₀⟩⟨T₀|` as `r → ∞`; in particular for every `δ > 0` some
`N = 5^r` copies of `ρ` give, with positive probability, a state within `δ` of `|T₀⟩⟨T₀|`. -/
theorem bk_theorem1_protocol (z : cyclicTransversalFrame.ZeroState) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε) (h0 : 0 ≤ ε)
    (hF : (1 + Real.sqrt (3 / 7)) / 2 < 1 - ε) :
    (∀ r, ∃ a : ℝ, 0 < a ∧ (protocol (roundT z) r (inputPow ρ r)).trace = a) ∧
      Tendsto (fun r ↦ (protocol (roundT z) r (inputPow ρ r)).trace⁻¹ •
        protocol (roundT z) r (inputPow ρ r)) atTop (𝓝 projRPlus) := by
  have hacc : ∀ r, (roundT z (piKron fun _ : Fin 5 ↦ normIter (roundT z) ρ r)).trace =
      acc5 (err5^[r] ε) := fun r ↦ by
    rw [normIter_roundT, roundT_piKron]
    exact (trace_protocol135Output_roundIter_pos z hρ hε r).1
  have h : ∀ r, (roundT z (piKron fun _ : Fin 5 ↦ normIter (roundT z) ρ r)).trace ≠ 0 :=
    fun r ↦ by rw [hacc]; exact_mod_cast (acc5_pos _).ne'
  have hpos : ∀ r, ∃ a : ℝ, 0 < a ∧ accIter (roundT z) ρ r = a := by
    intro r
    induction r with
    | zero => exact ⟨1, one_pos, by simp [accIter]⟩
    | succ r ih =>
      obtain ⟨a, ha, he⟩ := ih
      have hr := acc5_pos (err5^[r] ε)
      refine ⟨a ^ Fintype.card (Fin 5) * acc5 (err5^[r] ε), by positivity, ?_⟩
      rw [accIter, he, hacc]
      push_cast
      rfl
  refine ⟨fun r ↦ ?_, ?_⟩
  · obtain ⟨a, ha, he⟩ := hpos r
    exact ⟨a, ha, by rw [trace_protocol_inputPow _ ρ hρ h, he]⟩
  · refine (tendsto_roundIter z hρ hε h0 hF).congr fun r ↦ ?_
    obtain ⟨a, ha, he⟩ := hpos r
    rw [trace_protocol_inputPow _ ρ hρ h, protocol_inputPow _ ρ h, he, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast ha.ne'), one_smul, normIter_roundT]

end TType

/-! ### Theorem 2: the `H`-type fifteen-to-one protocol -/

section HType

open MagicTwirl GateTeleportation DistillationHilbert QRM15 Distillation BravyiKitaevThresholds

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- One round of the fifteen-to-one protocol (Bravyi–Kitaev §VI, Gottesman Protocol 13.2) as a
linear map of fifteen-qubit matrices: twirl each qubit by `X R_{π/4}†`, run the circuit of
Protocol 13.2, keep the accepted branches and sum over the teleportation outcomes. -/
noncomputable def roundH : Matrix (Q15 → F2) (Q15 → F2) ℂ →ₗ[ℂ] Matrix F2 F2 ℂ where
  toFun σ := ∑ b, protocol132Kraus b * tensorMap (powAvgLin uT 2) Q15 σ * (protocol132Kraus b)ᴴ
  map_add' σ τ := by
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c σ := by
    simp only [LinearMap.map_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
      RingHom.id_apply]

theorem roundH_piKron (ρ : Matrix F2 F2 ℂ) :
    roundH (piKron fun _ : Q15 ↦ ρ) =
      ∑ b, protocol132Kraus b * piKron (fun _ : Q15 ↦ twirlT ρ) * (protocol132Kraus b)ᴴ := by
  change ∑ b, protocol132Kraus b * tensorMap (powAvgLin uT 2) Q15 (piKron fun _ ↦ ρ) *
    (protocol132Kraus b)ᴴ = _
  rw [tensorMap_piKron]
  rfl

/-- The state `(1 - e) |T⟩⟨T| + e Z|T⟩⟨T|Z`. -/
noncomputable def mixT (e : ℝ) : Matrix F2 F2 ℂ :=
  ((1 - e : ℝ) : ℂ) • pureProj magicStateT + (e : ℂ) • pureProj magicStateTPerp

theorem trace_mixT (e : ℝ) : (mixT e).trace = 1 := by
  rw [mixT, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_ketBra_magicStateT,
    trace_ketBra_magicStateTPerp]
  push_cast
  ring

theorem fidelity_mixT (e : ℝ) :
    star magicStateT ⬝ᵥ (mixT e *ᵥ magicStateT) = 1 - e := by
  have h00 : star magicStateT ⬝ᵥ magicStateT = 1 := tBasis_orthonormal false false
  have h10 : star magicStateTPerp ⬝ᵥ magicStateT = 0 := tBasis_orthonormal true false
  rw [mixT, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, pureProj_mulVec,
    pureProj_mulVec, h00, h10, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, h00]
  simp

theorem acceptProb_pos (ε : ℝ) : 0 < QRM15.acceptProb ε := by
  rw [acceptProb_eq]
  positivity

/-- One normalized round of the fifteen-to-one protocol sends a state of fidelity `1 - ε` with
`|T⟩` to `mixT (distill15Step ε)`. -/
theorem roundH_normalized {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    (roundH (piKron fun _ : Q15 ↦ ρ)).trace = QRM15.acceptProb ε ∧
      (roundH (piKron fun _ : Q15 ↦ ρ)).trace⁻¹ • roundH (piKron fun _ : Q15 ↦ ρ) =
        mixT (distill15Step ε) := by
  rw [roundH_piKron, trace_protocol132_output hρ hε, protocol132_output hρ hε]
  refine ⟨rfl, ?_⟩
  have hA : (QRM15.acceptProb ε : ℂ) ≠ 0 := by exact_mod_cast (acceptProb_pos ε).ne'
  rw [mixT, distill15Step, smul_add, smul_smul, smul_smul]
  congr 2
  · push_cast
    field_simp
  · push_cast
    field_simp

private theorem normIter_roundH {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) (r : ℕ) :
    (normIter roundH ρ r).trace = 1 ∧
      star magicStateT ⬝ᵥ (normIter roundH ρ r *ᵥ magicStateT) = 1 - distill15Err ε r ∧
      (roundH (piKron fun _ : Q15 ↦ normIter roundH ρ r)).trace =
        QRM15.acceptProb (distill15Err ε r) ∧
      normIter roundH ρ (r + 1) = mixT (distill15Err ε (r + 1)) := by
  induction r with
  | zero =>
    have h := roundH_normalized hρ hε
    exact ⟨hρ, hε, h.1, h.2⟩
  | succ r ih =>
    obtain ⟨-, -, -, h4⟩ := ih
    have h1 : (normIter roundH ρ (r + 1)).trace = 1 := by rw [h4, trace_mixT]
    have h2 : star magicStateT ⬝ᵥ (normIter roundH ρ (r + 1) *ᵥ magicStateT) =
        1 - distill15Err ε (r + 1) := by rw [h4, fidelity_mixT]
    have h := roundH_normalized h1 h2
    exact ⟨h1, h2, h.1, h.2⟩

/-- **Bravyi–Kitaev Theorem 2, as one protocol on `ρ^{⊗15^r}`.** Let `ρ` be a one-qubit state of
trace `1` with fidelity `⟨T|ρ|T⟩ = 1 - ε` with the magic state `|T⟩ = R_{π/8}|+⟩` (a state of
`H` type), and `0 ≤ ε < ε_H`, the threshold `bk15Threshold` (so `F_H(ρ) > √(1 - ε_H) ≈ 0.927`,
`sqrt_one_sub_bk15Threshold_mem`). The protocol of `r` levels of the fifteen-to-one round, run on
`ρ^{⊗15^r}`, accepts with a positive probability, and its normalized accepted output tends to
`|T⟩⟨T|` as `r → ∞`. -/
theorem bk_theorem2_protocol {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) (h0 : 0 ≤ ε)
    (hth : ε < bk15Threshold) :
    (∀ r, ∃ a : ℝ, 0 < a ∧ (protocol roundH r (inputPow ρ r)).trace = a) ∧
      Tendsto (fun r ↦ (protocol roundH r (inputPow ρ r)).trace⁻¹ •
        protocol roundH r (inputPow ρ r)) atTop (𝓝 (pureProj magicStateT)) := by
  have hacc := fun r ↦ (normIter_roundH hρ hε r).2.2.1
  have h : ∀ r, (roundH (piKron fun _ : Q15 ↦ normIter roundH ρ r)).trace ≠ 0 :=
    fun r ↦ by rw [hacc]; exact_mod_cast (acceptProb_pos _).ne'
  have hpos : ∀ r, ∃ a : ℝ, 0 < a ∧ accIter roundH ρ r = a := by
    intro r
    induction r with
    | zero => exact ⟨1, one_pos, by simp [accIter]⟩
    | succ r ih =>
      obtain ⟨a, ha, he⟩ := ih
      have hr := acceptProb_pos (distill15Err ε r)
      refine ⟨a ^ Fintype.card Q15 * QRM15.acceptProb (distill15Err ε r), by positivity, ?_⟩
      rw [accIter, he, hacc]
      push_cast
      rfl
  refine ⟨fun r ↦ ?_, ?_⟩
  · obtain ⟨a, ha, he⟩ := hpos r
    exact ⟨a, ha, by rw [trace_protocol_inputPow _ ρ hρ h, he]⟩
  · have he := tendsto_distill15Err h0 hth
    have he' : Tendsto (fun r ↦ (distill15Err ε (r + 1) : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp (he.comp (tendsto_add_atTop_nat 1))
      rw [Complex.ofReal_zero] at this
      exact this
    have hlim : Tendsto (fun r ↦ mixT (distill15Err ε (r + 1))) atTop
        (𝓝 (pureProj magicStateT)) := by
      have := (((tendsto_const_nhds (x := (1 : ℂ))).sub he').smul_const
        (pureProj magicStateT)).add (he'.smul_const (pureProj magicStateTPerp))
      simpa [mixT] using this
    refine (tendsto_add_atTop_iff_nat 1).1 (hlim.congr fun r ↦ ?_)
    obtain ⟨a, ha, he⟩ := hpos (r + 1)
    rw [trace_protocol_inputPow _ ρ hρ h, protocol_inputPow _ ρ h, he, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast ha.ne'), one_smul, (normIter_roundH hρ hε r).2.2.2]

end HType

end RecursiveDistillation

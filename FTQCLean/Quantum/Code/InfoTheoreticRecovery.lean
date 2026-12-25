/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.RegularizedConverse
import QICLean.Entropy.MutualInformation.PurificationSplitting

/-!
# The information-theoretic condition for approximate quantum error correction

Gottesman's Section 9.3 characterizes correctable codes information-theoretically: a code
protects quantum information against a channel exactly when the environment learns nothing about
the reference system. This file proves the approximate version, in both directions, for every
channel `K` from an `M`-dimensional system `Fin M` to an output `B` (for a code, `K` is the
encoder followed by the noise).

Feed half of the maximally entangled state `Φ_M` of the system and a reference `R` into `K` and
purify: the vector `Ω((r, e), b) = ∑_x K_e(b, x) Φ(x, r)` (`purifiedOutput`) on the reference, the
environment `E` (the Kraus index of `K`) and the output `B` is a purification of the output state
`ρ_{BR} = (K ⊗ id_R)(Φ_M)`. Let `ω_{RE}` be its reduced state on the reference and the environment
(`refEnvState`), and `I(R : E)` its mutual information.

* **The entropy identity** (`refMutualInfo_refEnvState`): `I(R : E) = log M - I(R⟩B)`, where
  `I(R⟩B) = -S(R | B)` is the coherent information of `ρ_{BR}`. The reference marginal of `ω` is
  maximally mixed, and the complementary marginals of the pure state `Ω` have equal entropies
  (`traceEntropy_ptrR_vecMulVec`): `S(RE) = S(B)` and `S(E) = S(RB)`.
* **Necessity** (`refMutualInfo_refEnvState_le`, Schumacher–Westmoreland). If some recovery
  channel `D : B → Fin M` reaches entanglement fidelity `F = ⟨Φ_M| (D ⊗ id)(ρ_{BR}) |Φ_M⟩`, then
  the reference is nearly decoupled from the environment:
  `I(R : E) ≤ 2 (log M + 1) √(1 - F) + 2 (1 - F)^{1/4}`.
  The proof is data processing for `S(R | B)` under `D` and the Alicki–Fannes–Winter continuity
  bound for the conditional entropy (Fuchs–van de Graaf gives trace distance `≤ √(1 - F)`).
* **Sufficiency** (`exists_recovery_of_refMutualInfo_le`, Schumacher–Westmoreland; the
  decoupling form of Bény–Oreshkov). If `I(R : E) ≤ δ`, there is a recovery channel `D` with
  `F ≥ 1 - δ`. The proof is Uhlmann's theorem: the purification `Ω` of `ω_{RE}` and the
  purification `Φ_M ⊗ s'` of the product state `ω_R ⊗ ω_E` (with `s'` purifying `ω_E`) are within
  `√(2 (1 - e^{-D(ω_{RE} ‖ ω_R ⊗ ω_E)/2})) ≤ √δ` after an isometry `V` on `B` (QICLean's
  `Matrix.exists_isIsometry_norm_sub_padPurification_le`, with `D(ω ‖ ω_R ⊗ ω_E) = I(R : E)`).
  The recovery keeps the `R'`-part of the output of `V` and discards the rest
  (`recoveryOfIsometry`); its fidelity is at least the squared overlap of `(1 ⊗ V) Ω` with
  `Φ_M ⊗ s'` (`sum_normSq_phiCoeff_le`, `overlap_eq_sum_normSq`, Cauchy–Schwarz), which is at
  least `(1 - δ/2)²`.
* **Codes** (`exists_capacityCode_of_refMutualInfo_le`, `CapacityCode.refMutualInfo_le`): with
  `K = N^{⊗n} ∘ E` for an encoder `E`, the two directions say when `E` completes to a capacity
  code of high entanglement fidelity; `I(R : E) = 0` exactly when some decoder is perfect
  (`refMutualInfo_refEnvState_eq_zero_iff`).

Together: a channel is approximately correctable exactly when the environment is approximately
decoupled from the reference, with `I(R : E)` and `1 - F` controlling each other
(`1 - F ≤ I(R : E)` and `I(R : E) = O(√(1 - F) log M)`). This is the information-theoretic
counterpart of the approximate Knill–Laflamme conditions of
`FTQCLean.Quantum.Code.ApproximateQEC`, and the approximate version of the exact criterion
`I(R : E) = 0` (Gottesman, Section 9.3).

Sources: B. Schumacher, M. D. Westmoreland, *Approximate quantum error correction*, Quantum Inf.
Process. 1 (2002) 5; C. Bény, O. Oreshkov, *General conditions for approximate quantum error
correction and near-optimal recovery channels*, Phys. Rev. Lett. 104 (2010) 120501; A. Uhlmann,
*The "transition probability" in the state space of a ∗-algebra*, Rep. Math. Phys. 9 (1976) 273;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 9.3.

## Main definitions

* `purifiedOutput K`: the purification `Ω` of `(K ⊗ id)(Φ_M)` with environment `K.Index`.
* `refEnvState K`: the state `ω_{RE}` of the reference and the environment.
* `recoveryOfIsometry V`: the recovery channel defined by an isometry out of `B`.

## Main statements

* `traceEntropy_ptrR_vecMulVec`: complementary marginals of a pure state have equal entropies.
* `blockExt_maxEntState_apply_eq`: `ρ_{BR}` in terms of `Ω`.
* `refMutualInfo_refEnvState`: **`I(R : E) = log M - I(R⟩B)`**.
* `refCondEntropy_le_of_overlap`: continuity of `S(R | B)` near `Φ_M`, with the trace distance.
* `refMutualInfo_refEnvState_le`: **necessity**.
* `exists_recovery_of_refMutualInfo_le`: **sufficiency**.
* `refMutualInfo_refEnvState_eq_zero_iff`: the exact criterion.
* `CapacityCode.fidelity_eq_maxEntangledOverlap`, `exists_capacityCode_of_refMutualInfo_le`,
  `CapacityCode.refMutualInfo_le`: the statements for capacity codes.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
open ConditionalMovement.QuantumSSA (traceEntropy ptrR ptrL reindexHom)
open IndependentNoise (blockExt blk)

namespace Capacity

/-! ### Pure states -/

section Pure

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- **Complementary marginals of a pure state have equal entropies**: for a vector `v` on
`P × Q`, `S(tr_Q |v⟩⟨v|) = S(tr_P |v⟩⟨v|)`. -/
theorem traceEntropy_ptrR_vecMulVec (v : P × Q → ℂ) :
    traceEntropy (ptrR (vecMulVec v (star v))) = traceEntropy (ptrL (vecMulVec v (star v))) := by
  set G : Matrix P Q ℂ := Matrix.of fun p q ↦ v (p, q)
  have h1 : ptrR (vecMulVec v (star v)) = G * Gᴴ := by
    ext p p'
    simp [ptrR, vecMulVec_apply, Matrix.mul_apply, G]
  have h2 : ptrL (vecMulVec v (star v)) = (Gᴴ * G).transpose := by
    ext q q'
    simp only [ptrL, vecMulVec_apply, Pi.star_apply, transpose_apply, Matrix.mul_apply,
      conjTranspose_apply, of_apply, G]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [h1, h2, ConditionalMovement.QuantumSSA.traceEntropy_transpose
    (isHermitian_conjTranspose_mul_self G), ConditionalMovement.QuantumSSA.traceEntropy_gram]

omit [DecidableEq P] [DecidableEq Q] in
/-- **The mutual information of a state is nonnegative** (subadditivity). -/
theorem refMutualInfo_nonneg [DecidableEq P] [DecidableEq Q] {X : Matrix (P × Q) (P × Q) ℂ}
    (hX : X.PosSemidef) (hX1 : X.trace = 1) : 0 ≤ refMutualInfo X := by
  obtain ⟨⟨a, b⟩⟩ := Entropy.Matrix.PosSemidef.nonempty_of_trace_eq_one hX1
  have : Nonempty P := ⟨a⟩
  have : Nonempty Q := ⟨b⟩
  have h := ConditionalMovement.QuantumSSA.entropy_subadditive hX
  rw [hX1, Complex.one_re, Real.negMulLog_one, add_zero] at h
  rw [refMutualInfo]
  linarith

end Pure

/-! ### The purified output and the reference–environment state -/

section Purified

variable {M : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- The purification `Ω((r, e), b) = ∑_x K_e(b, x) Φ(x, r)` of the output of `K ⊗ id_R` on the
maximally entangled state: reference `r`, environment (Kraus index) `e`, output `b`. -/
noncomputable def purifiedOutput (K : KrausFamily (Fin M) B) : (Fin M × K.Index) × B → ℂ :=
  fun p ↦ ∑ x, K.op p.1.2 p.2 x * IndependentNoise.maxEntVec (Fin M) (x, p.1.1)

/-- The state `ω_{RE}` of the reference and the environment. -/
noncomputable def refEnvState (K : KrausFamily (Fin M) B) :
    Matrix (Fin M × K.Index) (Fin M × K.Index) ℂ :=
  ptrR (vecMulVec (purifiedOutput K) (star (purifiedOutput K)))

theorem maxEntState_eq_vecMulVec (k : Type) [Fintype k] [DecidableEq k] (p q : k × k) :
    maxEntState k p q = IndependentNoise.maxEntVec k p * star (IndependentNoise.maxEntVec k q) := by
  simp [maxEntState, maxEntCol, Matrix.mul_apply, conjTranspose_apply]

omit [Fintype B] [DecidableEq B] in
/-- **`Ω` purifies the output**: `ρ_{BR}((b, r), (b', r')) = ∑_e Ω((r, e), b) Ω((r', e), b')^*`. -/
theorem blockExt_maxEntState_apply_eq (K : KrausFamily (Fin M) B) (b b' : B) (r r' : Fin M) :
    blockExt K.map (Fin M) (maxEntState (Fin M)) (b, r) (b', r') =
      ∑ e, purifiedOutput K ((r, e), b) * star (purifiedOutput K ((r', e), b')) := by
  rw [blockExt_map_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [purifiedOutput, star_sum, Finset.sum_mul_sum, maxEntState_eq_vecMulVec, star_mul']
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  ring

/-- The output state `ρ_{BR} = (K ⊗ id_R)(Φ_M)`. -/
noncomputable def outState (K : KrausFamily (Fin M) B) : Matrix (B × Fin M) (B × Fin M) ℂ :=
  blockExt K.map (Fin M) (maxEntState (Fin M))

/-- The reference marginal of the maximally entangled state. -/
theorem ptrL_maxEntState [NeZero M] :
    ptrL (maxEntState (Fin M)) = ((Fintype.card (Fin M) : ℕ) : ℝ)⁻¹ •
      (1 : Matrix (Fin M) (Fin M) ℂ) := by
  have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩
  ext r r'
  change ∑ x, maxEntState (Fin M) (x, r) (x, r') = _
  simp only [maxEntState_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  by_cases h : r = r'
  · subst h
    simp [Finset.sum_ite_eq']
  · simp only [h, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl h

/-- **The entropy identity**: `I(R : E)_ω = log M + S(R | B)_ρ = log M - I(R⟩B)`. -/
theorem refMutualInfo_refEnvState [NeZero M] {K : KrausFamily (Fin M) B} [DecidableEq K.Index]
    (hK : K.IsTP) :
    refMutualInfo (refEnvState K) = Real.log M + refCondEntropy (outState K) := by
  set Ω := purifiedOutput K
  -- `S(RE) = S(B)`
  have hRE : traceEntropy (refEnvState K) = traceEntropy (ptrR (outState K)) := by
    rw [refEnvState, traceEntropy_ptrR_vecMulVec]
    congr 1
    ext b b'
    change ∑ z : Fin M × K.Index, Ω (z, b) * star (Ω (z, b')) =
      ∑ r, outState K (b, r) (b', r)
    simp only [outState, blockExt_maxEntState_apply_eq, Fintype.sum_prod_type]
    rfl
  -- `S(E) = S(BR)`
  set v₂ : K.Index × (B × Fin M) → ℂ := fun p ↦ Ω ((p.2.2, p.1), p.2.1)
  have hE : traceEntropy (ptrL (refEnvState K)) = traceEntropy (outState K) := by
    have h1 : ptrL (refEnvState K) = ptrR (vecMulVec v₂ (star v₂)) := by
      ext e e'
      change ∑ r, ∑ b, Ω ((r, e), b) * star (Ω ((r, e'), b)) =
        ∑ z : B × Fin M, Ω ((z.2, e), z.1) * star (Ω ((z.2, e'), z.1))
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h2 : ptrL (vecMulVec v₂ (star v₂)) = outState K := by
      ext ⟨b, r⟩ ⟨b', r'⟩
      rw [outState, blockExt_maxEntState_apply_eq]
      rfl
    rw [h1, traceEntropy_ptrR_vecMulVec, h2]
  -- `S(R) = log M`
  have hR : ptrR (refEnvState K) = ((Fintype.card (Fin M) : ℕ) : ℝ)⁻¹ •
      (1 : Matrix (Fin M) (Fin M) ℂ) := by
    have h1 : ptrR (refEnvState K) = ptrL (outState K) := by
      ext r r'
      change ∑ e, ∑ b, Ω ((r, e), b) * star (Ω ((r', e), b)) = ∑ b, outState K (b, r) (b, r')
      simp only [outState, blockExt_maxEntState_apply_eq]
      exact Finset.sum_comm
    rw [h1, outState, ptrL_blockExt_of_isTP hK, ptrL_maxEntState]
  have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩
  have hSR : traceEntropy (ptrR (refEnvState K)) = Real.log M := by
    rw [hR, traceEntropy_maxMixed, Fintype.card_fin]
  rw [refMutualInfo, hSR, hE, hRE, refCondEntropy]
  ring

end Purified

/-! ### Necessity: a good recovery decouples the environment -/

section Necessity

/-- **Continuity of `S(R | B)` near the maximally entangled state, with the trace distance**:
for a state `σ` with overlap `F` with `Φ_M` there is `0 ≤ T ≤ √(1 - F)`, `T ≤ 1`, with
`S(R | B)_σ ≤ -log M + 2 T log M + η(T) - η(1 + T)`. -/
theorem refCondEntropy_le_of_overlap {M : ℕ} [NeZero M]
    {σ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ √(1 - maxEntangledOverlap M σ) ∧ T ≤ 1 ∧
      refCondEntropy σ ≤ -Real.log M + 2 * T * Real.log M + Real.negMulLog T -
        Real.negMulLog (1 + T) := by
  set Φ := maxEntState (Fin M) with hΦdef
  have hΦ : Φ.PosSemidef := maxEntState_posSemidef _
  have htrΦ : Φ.trace = 1 := trace_maxEntState_fin M
  set F := maxEntangledOverlap M σ
  have hF0 : 0 ≤ F := maxEntangledOverlap_nonneg_of_posSemidef hσ
  have hcont := ConditionalMovement.QuantumSSA.conditional_continuity
    (ConditionalMovement.QuantumSSA.reindexHom_posSemidef (Equiv.prodComm (Fin M) (Fin M)) hσ)
    (ConditionalMovement.QuantumSSA.reindexHom_posSemidef (Equiv.prodComm (Fin M) (Fin M)) hΦ)
    (by rw [ConditionalMovement.QuantumSSA.reindexHom_trace, hσ1, Complex.one_re])
    (by rw [ConditionalMovement.QuantumSSA.reindexHom_trace, htrΦ, Complex.one_re])
  rw [← refCondEntropy_eq_conditionalEntropy hσ.isHermitian,
    ← refCondEntropy_eq_conditionalEntropy hΦ.isHermitian,
    show refCondEntropy Φ = -Real.log M by rw [hΦdef, refCondEntropy_maxEntState, Fintype.card_fin],
    Fintype.card_fin] at hcont
  set T := ConditionalMovement.QuantumSSA.traceDistance
    (reindexHom (Equiv.prodComm (Fin M) (Fin M)) σ)
    (reindexHom (Equiv.prodComm (Fin M) (Fin M)) Φ) with hTdef
  have hT : T ≤ √(1 - F) := by
    have h1 : T = rectangularTraceNorm (σ - Φ) / 2 := by
      rw [hTdef, ConditionalMovement.QuantumSSA.traceDistance, ← map_sub,
        ← rectangularTraceNorm_eq_re_trace_abs]
      change rectangularTraceNorm (reindex _ _ (σ - Φ)) / 2 = _
      rw [rectangularTraceNorm_reindex]
    have h2 := rectangularTraceNorm_sub_omegaProj_le_two_sqrt
      (Nat.pos_of_ne_zero (NeZero.ne M)) hσ hσ1
    rw [← maxEntState_fin_eq_omegaProj, ← hΦdef] at h2
    linarith
  have hT0 : 0 ≤ T := ConditionalMovement.QuantumSSA.traceDistance_nonneg _ _
  have hT1 : T ≤ 1 := hT.trans (Real.sqrt_le_one.2 (by linarith))
  refine ⟨T, hT0, hT, hT1, ?_⟩
  have habs := (abs_le.1 hcont).2
  linarith

/-- The correction term of the Alicki–Fannes–Winter bound vanishes like `√T`:
`η(T) - η(1 + T) ≤ 2 √T + 2 T` for `0 ≤ T ≤ 1`. -/
theorem negMulLog_sub_negMulLog_one_add_le_sqrt {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ 1) :
    Real.negMulLog T - Real.negMulLog (1 + T) ≤ 2 * √T + 2 * T := by
  have hA : Real.negMulLog T ≤ 2 * √T := by
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.negMulLog_zero, Real.sqrt_zero, mul_zero]
    · set u := √T with hu
      have hu0 : 0 < u := Real.sqrt_pos.2 h
      have hu1 : u ≤ 1 := Real.sqrt_le_one.2 h1
      have hTu : T = u ^ 2 := (Real.sq_sqrt h0).symm
      have hl : 1 - u⁻¹ ≤ Real.log u := Real.one_sub_inv_le_log_of_pos hu0
      have hlog : Real.log T = 2 * Real.log u := by
        rw [hTu, Real.log_pow]
        norm_num
      have h3 : -u * Real.log u ≤ 1 := by
        have : -u * Real.log u ≤ -u * (1 - u⁻¹) := by nlinarith
        have h4 : -u * (1 - u⁻¹) = 1 - u := by field_simp; ring
        linarith
      rw [Real.negMulLog, hlog, hTu]
      nlinarith
  have hB : -Real.negMulLog (1 + T) ≤ 2 * T := by
    have hl : Real.log (1 + T) ≤ 1 + T - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hl0 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
    rw [Real.negMulLog]
    nlinarith
  linarith

variable {M : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- **Necessity of decoupling** (Schumacher–Westmoreland): if a recovery channel `D` reaches
entanglement fidelity `F` on `(K ⊗ id_R)(Φ_M)`, then the mutual information between the
reference and the environment is small:
`I(R : E) ≤ 2 (log M + 1) √(1 - F) + 2 (1 - F)^{1/4}`. -/
theorem refMutualInfo_refEnvState_le [NeZero M] {K : KrausFamily (Fin M) B}
    [DecidableEq K.Index] (hK : K.IsTP) {D : KrausFamily B (Fin M)} (hD : D.IsTP) :
    refMutualInfo (refEnvState K) ≤
      2 * (Real.log M + 1) * √(1 - maxEntangledOverlap M (blockExt D.map (Fin M) (outState K))) +
        2 * √(√(1 - maxEntangledOverlap M (blockExt D.map (Fin M) (outState K)))) := by
  have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩
  have : Nonempty B := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := trace_blockExt_of_isTP hK (maxEntState (Fin M))
    rw [trace_maxEntState_fin] at h1
    simp [Matrix.trace] at h1
  have hρ' := blockExt_state hK (maxEntState_posSemidef (Fin M)) (trace_maxEntState_fin M)
  have hρ : (outState K).PosSemidef := hρ'.1
  have hρ1 : (outState K).trace = 1 := hρ'.2
  obtain ⟨hσ, hσ1⟩ := blockExt_state hD hρ hρ1
  set F := maxEntangledOverlap M (blockExt D.map (Fin M) (outState K))
  have hdp : refCondEntropy (outState K) ≤ refCondEntropy (blockExt D.map (Fin M) (outState K)) :=
    refCondEntropy_le_blockExt hD hρ
  obtain ⟨T, hT0, hT, hT1, hcont⟩ := refCondEntropy_le_of_overlap hσ hσ1
  have hη := negMulLog_sub_negMulLog_one_add_le_sqrt hT0 hT1
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have h2T : 2 * T * Real.log M ≤ 2 * √(1 - F) * Real.log M := by gcongr
  have hsT : √T ≤ √(√(1 - F)) := Real.sqrt_le_sqrt hT
  rw [refMutualInfo_refEnvState hK]
  nlinarith

end Necessity

/-! ### Sufficiency: decoupling gives a good recovery -/

section Sufficiency

variable {M : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- The recovery channel defined by an isometry `V` from the output `B` into
`(Fin M × E) ⊕ J`: keep the `Fin M` part of the `Fin M × E` component and discard `E`; the
component `J` is sent to the basis state `0`. -/
noncomputable def recoveryOfIsometry [NeZero M] {E J : Type} [Fintype E] [Fintype J]
    (V : Matrix ((Fin M × E) ⊕ J) B ℂ) : KrausFamily B (Fin M) :=
  ⟨E ⊕ J, fun k ↦ Sum.elim (fun e ↦ Matrix.of fun t b ↦ V (Sum.inl (t, e)) b)
    (fun j ↦ Matrix.of fun t b ↦ if t = 0 then V (Sum.inr j) b else 0) k⟩

omit [Fintype B] in
theorem isTP_recoveryOfIsometry [NeZero M] {E J : Type} [Fintype E] [Fintype J]
    {V : Matrix ((Fin M × E) ⊕ J) B ℂ} (hV : Vᴴ * V = 1) :
    (recoveryOfIsometry V).IsTP := by
  change ∑ k : E ⊕ J, ((recoveryOfIsometry V).op k)ᴴ * (recoveryOfIsometry V).op k = 1
  rw [← hV]
  ext b b'
  simp only [Matrix.sum_apply, Fintype.sum_sum_type, Matrix.mul_apply, conjTranspose_apply,
    Fintype.sum_prod_type]
  simp only [recoveryOfIsometry, Sum.elim_inl, Sum.elim_inr, of_apply, apply_ite star,
    star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.sum_comm]

/-- **The overlap with `Φ_M` of a Gram sum**: if `σ(p, q) = ∑_k w_k(p) w_k(q)^*`, then
`⟨Φ_M| σ |Φ_M⟩ = ∑_k |⟨Φ_M | w_k⟩|²`. -/
theorem overlap_eq_sum_normSq [NeZero M] {ι : Type} [Fintype ι] {w : ι → Fin M × Fin M → ℂ}
    {σ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    (hσ : ∀ p q, σ p q = ∑ k, w k p * star (w k q)) :
    maxEntangledOverlap M σ =
      ∑ k, Complex.normSq (∑ p, star (IndependentNoise.maxEntVec (Fin M) p) * w k p) := by
  rw [maxEntangledOverlap_def, ← maxEntState_fin_eq_omegaProj]
  have : (maxEntState (Fin M) * σ).trace =
      ((∑ k, Complex.normSq (∑ p, star (IndependentNoise.maxEntVec (Fin M) p) * w k p) : ℝ) :
      ℂ) := by
    push_cast
    simp only [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, star_sum, star_mul',
      star_star, Finset.sum_mul_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, maxEntState_eq_vecMulVec, hσ,
      Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [this, Complex.ofReal_re]

/-- The coefficient `∑_{r,t} Φ(t, r)^* x((r, e), (t, e'))` of a vector `x` along `Φ_M`. -/
noncomputable def phiCoeff {E E' : Type} (x : (Fin M × E) × (Fin M × E') → ℂ) (e : E) (e' : E') :
    ℂ :=
  ∑ r, ∑ t, star (IndependentNoise.maxEntVec (Fin M) (t, r)) * x ((r, e), (t, e'))

omit [DecidableEq B] in
/-- **The fidelity of the recovery is at least the weight of the `Φ_M` components** of the
recovered purification `x = (1 ⊗ V) Ω`: `F ≥ ∑_{e, e'} |⟨Φ_M| x(·, e, ·, e')⟩|²`. -/
theorem sum_normSq_phiCoeff_le [NeZero M] {E J : Type} [Fintype E] [Fintype J]
    (K : KrausFamily (Fin M) B) (V : Matrix ((Fin M × E) ⊕ J) B ℂ) :
    ∑ e, ∑ e' : E, Complex.normSq (phiCoeff (fun p : (Fin M × K.Index) × (Fin M × E) ↦
        ∑ b, V (Sum.inl p.2) b * purifiedOutput K (p.1, b)) e e') ≤
      maxEntangledOverlap M (blockExt (recoveryOfIsometry V).map (Fin M) (outState K)) := by
  set D := recoveryOfIsometry V
  -- the decoded state through the vectors `w (k, e) (t, r) = ∑_b D_k(t, b) Ω((r, e), b)`
  set w : (E ⊕ J) × K.Index → Fin M × Fin M → ℂ := fun ke p ↦
    ∑ b, D.op ke.1 p.1 b * purifiedOutput K ((p.2, ke.2), b)
  have hσ : ∀ p q : Fin M × Fin M, blockExt D.map (Fin M) (outState K) p q =
      ∑ ke, w ke p * star (w ke q) := by
    rintro ⟨t, r⟩ ⟨t', r'⟩
    rw [blockExt_map_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [outState, blockExt_maxEntState_apply_eq, w, star_sum, star_mul',
      Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    ring
  rw [overlap_eq_sum_normSq hσ, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hk : ∀ e', ∀ e : K.Index,
      (∑ p, star (IndependentNoise.maxEntVec (Fin M) p) * w (Sum.inl e', e) p) =
        phiCoeff (fun p : (Fin M × K.Index) × (Fin M × E) ↦
          ∑ b, V (Sum.inl p.2) b * purifiedOutput K (p.1, b)) e e' := by
    intro e' e
    simp only [phiCoeff, w, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rfl
  simp only [hk]
  have hJ : 0 ≤ ∑ j : J, ∑ e, Complex.normSq
      (∑ p, star (IndependentNoise.maxEntVec (Fin M) p) * w (Sum.inr j, e) p) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [Finset.sum_comm (s := (univ : Finset K.Index))]
  linarith

omit [DecidableEq B] in
/-- The reference marginal of `ω_{RE}` is maximally mixed. -/
theorem ptrR_refEnvState [NeZero M] {K : KrausFamily (Fin M) B} (hK : K.IsTP) :
    ptrR (refEnvState K) = ((Fintype.card (Fin M) : ℕ) : ℝ)⁻¹ •
      (1 : Matrix (Fin M) (Fin M) ℂ) := by
  have h1 : ptrR (refEnvState K) = ptrL (outState K) := by
    ext r r'
    change ∑ e, ∑ b, purifiedOutput K ((r, e), b) * star (purifiedOutput K ((r', e), b)) =
      ∑ b, outState K (b, r) (b, r')
    simp only [outState, blockExt_maxEntState_apply_eq]
    exact Finset.sum_comm
  rw [h1, outState, ptrL_blockExt_of_isTP hK, ptrL_maxEntState]

omit [DecidableEq B] in
/-- `Ω` is a unit vector. -/
theorem star_purifiedOutput_dotProduct [NeZero M] {K : KrausFamily (Fin M) B} (hK : K.IsTP) :
    star (purifiedOutput K) ⬝ᵥ purifiedOutput K = 1 := by
  have h1 : star (purifiedOutput K) ⬝ᵥ purifiedOutput K = (ptrR (refEnvState K)).trace := by
    rw [trace_ptrR]
    exact (trace_partialTraceRight_vecMulVec _).symm
  rw [h1, ptrR_refEnvState hK, trace_smul, trace_one, Fintype.card_fin]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [Complex.real_smul]
  push_cast
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M))

/-- The entries of `(1 ⊗ V) Ω`. -/
theorem one_kronecker_mulVec_apply {A S R : Type} [Fintype A] [DecidableEq A] [Fintype R]
    (V : Matrix S R ℂ) (ψ : A × R → ℂ) (a : A) (j : S) :
    (((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ ψ) (a, j) = ∑ b, V j b * ψ (a, b) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
  simp

/-- **Sufficiency of decoupling** (Schumacher–Westmoreland; Bény–Oreshkov): if the mutual
information between the reference and the environment is at most `δ`, some recovery channel
`D : B → Fin M` reaches entanglement fidelity at least `1 - δ` on `(K ⊗ id_R)(Φ_M)`. The recovery
is built from Uhlmann's isometry between the purification `Ω` of `ω_{RE}` and the purification
`Φ_M ⊗ s'` of `ω_R ⊗ ω_E`. -/
theorem exists_recovery_of_refMutualInfo_le [NeZero M] {K : KrausFamily (Fin M) B}
    [DecidableEq K.Index] (hK : K.IsTP) {δ : ℝ} (hδ : refMutualInfo (refEnvState K) ≤ δ) :
    ∃ D : KrausFamily B (Fin M), D.IsTP ∧
      1 - δ ≤ maxEntangledOverlap M (blockExt D.map (Fin M) (outState K)) := by
  set Ω := purifiedOutput K with hΩdef
  set ρ := refEnvState K with hρdef
  have hρpsd : ρ.PosSemidef := ConditionalMovement.QuantumSSA.ptrR_posSemidef
    (posSemidef_vecMulVec_self_star _)
  have hΩ1 : star Ω ⬝ᵥ Ω = 1 := star_purifiedOutput_dotProduct hK
  have hρ1 : ρ.trace = 1 := by
    change (partialTraceRight (vecMulVec Ω (star Ω))).trace = 1
    rw [trace_partialTraceRight_vecMulVec, hΩ1]
  set ρE := partialTraceLeft ρ
  have hρE : ρE.PosSemidef := hρpsd.partialTraceLeft
  -- the target purification `Φ_M ⊗ s'` of `ω_R ⊗ ω_E`
  set φM : Fin M × Fin M → ℂ := fun p ↦ IndependentNoise.maxEntVec (Fin M) (p.2, p.1)
  set s' := canonicalPurification ρE
  set φ := tensorPurification φM s'
  have hφM : partialTraceRight (vecMulVec φM (star φM)) = partialTraceRight ρ := by
    change _ = ptrR ρ
    rw [hρdef, ptrR_refEnvState hK]
    have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩
    ext r r'
    simp only [partialTraceRight_apply, vecMulVec_apply, Pi.star_apply, φM, maxEntVec_mul_star,
      Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, Fintype.card_fin]
    by_cases h : r = r'
    · subst h
      simp [Finset.sum_ite_eq']
    · simp only [h, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact absurd rfl h
  have hφ : partialTraceRight (vecMulVec φ (star φ)) =
      partialTraceRight ρ ⊗ₖ partialTraceLeft ρ := by
    rw [partialTraceRight_vecMulVec_tensorPurification, hφM,
      partialTraceRight_vecMulVec_canonicalPurification hρE]
  have hφ1 : star φ ⬝ᵥ φ = 1 := by
    rw [← trace_partialTraceRight_vecMulVec, hφ, trace_kronecker, trace_partialTraceRight,
      trace_partialTraceLeft, hρ1, one_mul]
  obtain ⟨V, hV, hnorm⟩ := exists_isIsometry_norm_sub_padPurification_le (ρ := ρ)
    (ψ := Ω) rfl hφ hΩ1 hφ1 hρpsd.productMarginals_kernel_le
  -- the relative entropy is the mutual information
  have hD : quantumRelativeEntropy ρ (partialTraceRight ρ ⊗ₖ partialTraceLeft ρ) =
      refMutualInfo ρ := by
    rw [quantumRelativeEntropy_product_marginals hρpsd, refMutualInfo,
      ← traceEntropy_eq_vonNeumannEntropy (hρpsd.partialTraceRight).isHermitian,
      ← traceEntropy_eq_vonNeumannEntropy (hρpsd.partialTraceLeft).isHermitian,
      ← traceEntropy_eq_vonNeumannEntropy hρpsd.isHermitian]
    rfl
  have hδ0 : 0 ≤ δ := (refMutualInfo_nonneg hρpsd hρ1).trans hδ
  set x := ((1 : Matrix (Fin M × K.Index) (Fin M × K.Index) ℂ) ⊗ₖ V) *ᵥ Ω
  set y : (Fin M × K.Index) × ((Fin M × K.Index) ⊕ ((Fin M × K.Index) ⊕ B)) → ℂ :=
    padPurification φ
  have hxy : ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℂ _)‖ ≤ √δ := by
    refine hnorm.trans ((Real.sqrt_two_mul_one_sub_exp_neg_half_le_sqrt _).trans ?_)
    rw [hD]
    exact Real.sqrt_le_sqrt hδ
  -- the overlap `⟨y, x⟩`
  have hx1 : star x ⬝ᵥ x = 1 := by
    rw [star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq_one
      (IsIsometry.kronecker (1 : Matrix (Fin M × K.Index) (Fin M × K.Index) ℂ) V
        (by simp [IsIsometry]) hV), hΩ1]
  have hy1 : star y ⬝ᵥ y = 1 := by
    rw [← trace_partialTraceRight_vecMulVec, partialTraceRight_vecMulVec_padPurification,
      trace_partialTraceRight_vecMulVec, hφ1]
  have hre : 1 - δ / 2 ≤ (star y ⬝ᵥ x).re := by
    have h1 := norm_toLp_sq (x - y)
    have h2 : ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℂ _)‖ ^ 2 ≤ δ :=
      calc _ ≤ (√δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
        _ = δ := Real.sq_sqrt hδ0
    have h3 : star (x - y) ⬝ᵥ (x - y) =
        star x ⬝ᵥ x + star y ⬝ᵥ y - star x ⬝ᵥ y - star y ⬝ᵥ x := by
      simp only [star_sub, sub_dotProduct, dotProduct_sub]
      ring
    have h4 : (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h3, hx1, hy1] at h1
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, h4] at h1
    linarith
  -- the recovery and its fidelity
  refine ⟨recoveryOfIsometry V, isTP_recoveryOfIsometry hV, ?_⟩
  have hF := sum_normSq_phiCoeff_le K V
  set x' : (Fin M × K.Index) × (Fin M × K.Index) → ℂ := fun p ↦
    ∑ b, V (Sum.inl p.2) b * purifiedOutput K (p.1, b)
  have hyx : star y ⬝ᵥ x = ∑ p : K.Index × K.Index, star (s' p) * phiCoeff x' p.1 p.2 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Pi.star_apply]
    simp only [y, padPurification, Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul,
      Finset.sum_const_zero, add_zero, x, one_kronecker_mulVec_apply, phiCoeff, x', φ,
      tensorPurification, star_mul', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [φM]
    ring
  -- Cauchy–Schwarz against the unit vector `s'`
  have hs'1 : ∑ p, Complex.normSq (star (s' p)) = 1 := by
    have h := trace_partialTraceRight_vecMulVec s'
    rw [partialTraceRight_vecMulVec_canonicalPurification hρE, trace_partialTraceLeft, hρ1] at h
    have h2 := congrArg Complex.re h
    rw [Complex.one_re] at h2
    rw [h2]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.star_def, Complex.normSq_conj, Complex.normSq_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hCS := normSq_sum_mul_le (fun p : K.Index × K.Index ↦ star (s' p))
    (fun p ↦ phiCoeff x' p.1 p.2)
  rw [← hyx, hs'1, one_mul, Fintype.sum_prod_type] at hCS
  have hre2 : (star y ⬝ᵥ x).re ^ 2 ≤ Complex.normSq (star y ⬝ᵥ x) := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (star y ⬝ᵥ x).im]
  have hF0 : 0 ≤ Complex.normSq (star y ⬝ᵥ x) := Complex.normSq_nonneg _
  rcases le_or_gt 0 (1 - δ / 2) with h | h
  · have : (1 - δ / 2) ^ 2 ≤ (star y ⬝ᵥ x).re ^ 2 := pow_le_pow_left₀ h hre 2
    nlinarith
  · linarith

/-- **The exact criterion** (Gottesman, Section 9.3): the encoded information can be recovered
perfectly, `F = 1` for some recovery channel, exactly when the reference and the environment are
uncorrelated, `I(R : E) = 0`. -/
theorem refMutualInfo_refEnvState_eq_zero_iff [NeZero M] {K : KrausFamily (Fin M) B}
    [DecidableEq K.Index] (hK : K.IsTP) :
    refMutualInfo (refEnvState K) = 0 ↔ ∃ D : KrausFamily B (Fin M), D.IsTP ∧
      maxEntangledOverlap M (blockExt D.map (Fin M) (outState K)) = 1 := by
  have hρ' := blockExt_state hK (maxEntState_posSemidef (Fin M)) (trace_maxEntState_fin M)
  have hρ : (outState K).PosSemidef := hρ'.1
  have hρ1 : (outState K).trace = 1 := hρ'.2
  constructor
  · intro h0
    obtain ⟨D, hD, hF⟩ := exists_recovery_of_refMutualInfo_le hK h0.le
    obtain ⟨hσ, hσ1⟩ := blockExt_state hD hρ hρ1
    have hle := maxEntangledOverlap_le_trace_re_of_posSemidef hσ
    rw [hσ1, Complex.one_re] at hle
    exact ⟨D, hD, le_antisymm hle (by linarith)⟩
  · rintro ⟨D, hD, hF⟩
    have h := refMutualInfo_refEnvState_le hK hD
    rw [hF, sub_self, Real.sqrt_zero, Real.sqrt_zero] at h
    have hρE : (refEnvState K).PosSemidef := ConditionalMovement.QuantumSSA.ptrR_posSemidef
      (posSemidef_vecMulVec_self_star _)
    have h1 : (refEnvState K).trace = 1 := by
      rw [← trace_ptrR, ptrR_refEnvState hK, trace_smul, trace_one, Fintype.card_fin,
        Complex.real_smul]
      push_cast
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M))
    have h0 := refMutualInfo_nonneg hρE h1
    linarith

end Sufficiency

/-! ### Codes -/

section Codes

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq α] in
/-- The entanglement fidelity of a capacity code is the overlap of the decoded state with
`Φ_M`, the decoder being applied to `((N^{⊗n} ∘ E) ⊗ id_R)(Φ_M)`. -/
theorem CapacityCode.fidelity_eq_maxEntangledOverlap {N : KrausFamily α β} {n M : ℕ} [NeZero M]
    (C : CapacityCode N n M) :
    C.fidelity = maxEntangledOverlap M (blockExt C.dec.map (Fin M)
      (outState ((N.tensorPow n).comp C.enc))) := by
  have hσch : blockExt C.dec.map (Fin M) (outState ((N.tensorPow n).comp C.enc)) =
      blockExt C.channel (Fin M) (maxEntState (Fin M)) := by
    have hcomp : ((N.tensorPow n).comp C.enc).map = (N.tensorPow n).map ∘ₗ C.enc.map :=
      LinearMap.ext fun ρ ↦ KrausFamily.map_comp _ _ ρ
    rw [outState, hcomp, CapacityCode.channel, IndependentNoise.blockExt_comp,
      IndependentNoise.blockExt_comp, IndependentNoise.blockExt_comp]
  rw [hσch, maxEntangledOverlap_def, ← maxEntState_fin_eq_omegaProj, Matrix.trace_mul_comm,
    trace_blockExt_maxEntState_mul, CapacityCode.fidelity, entFidelity, Fintype.card_fin]
  rw [show ((M : ℂ))⁻¹ ^ 2 = (((M : ℝ) ^ 2)⁻¹ : ℝ) by push_cast; ring, Complex.re_ofReal_mul,
    inv_mul_eq_div]

/-- **Decoupling gives a good code**: if the encoder `E` of `n` uses of `N` leaves the
reference and the environment of `N^{⊗n} ∘ E` with mutual information at most `δ`, some decoder
completes `E` to a capacity code of entanglement fidelity at least `1 - δ`. -/
theorem exists_capacityCode_of_refMutualInfo_le {N : KrausFamily α β} (hN : N.IsTP) {n M : ℕ}
    [NeZero M] {enc : KrausFamily (Fin M) (Fin n → α)} (henc : enc.IsTP)
    [DecidableEq ((N.tensorPow n).comp enc).Index] {δ : ℝ}
    (h : refMutualInfo (refEnvState ((N.tensorPow n).comp enc)) ≤ δ) :
    ∃ C : CapacityCode N n M, C.enc = enc ∧ 1 - δ ≤ C.fidelity := by
  obtain ⟨D, hD, hF⟩ := exists_recovery_of_refMutualInfo_le
    ((KrausFamily.isTP_tensorPow hN n).comp henc) h
  refine ⟨⟨enc, D, henc, hD⟩, rfl, ?_⟩
  rw [CapacityCode.fidelity_eq_maxEntangledOverlap]
  exact hF

/-- **A good code decouples**: for every capacity code of fidelity `F`, the reference and the
environment of `N^{⊗n} ∘ E` have `I(R : E) ≤ 2 (log M + 1) √(1 - F) + 2 (1 - F)^{1/4}`. -/
theorem CapacityCode.refMutualInfo_le {N : KrausFamily α β} (hN : N.IsTP) {n M : ℕ} [NeZero M]
    (C : CapacityCode N n M) [DecidableEq ((N.tensorPow n).comp C.enc).Index] :
    refMutualInfo (refEnvState ((N.tensorPow n).comp C.enc)) ≤
      2 * (Real.log M + 1) * √(1 - C.fidelity) + 2 * √(√(1 - C.fidelity)) := by
  rw [C.fidelity_eq_maxEntangledOverlap]
  exact refMutualInfo_refEnvState_le ((KrausFamily.isTP_tensorPow hN n).comp C.isTP_enc)
    C.isTP_dec

end Codes

end Capacity

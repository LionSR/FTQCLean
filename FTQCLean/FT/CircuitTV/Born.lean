/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Random
import FTQCLean.FT.SharpExponent
import FTQCLean.Semantics.ParityLaw

/-!
# The time-varying extraction circuits measure the right logical operators

A `Z`-supported mask `w` of the time-varying extraction circuit back-propagates to the `Z`-type
operator on its step-`0` region, with trivial phase (`backPropPauli_circT`). On an input state of
`stateCodeB A B` whose `X`-checks are orthogonal to the data region of `w` in every round, its
expectation is that of the data operator `Z^{dReg w 0}`: the `Z`-check ancillas are in `|0⟩`
(`trace_ofZ_region`). So the noiseless joint law of `Z`-supported observables `W` is the Born
law of the commuting data operators `Z^{dReg (W o) 0}` on the input (`sum_cleanDetObsProb_circT`).

Combined with the threshold bound for random observables: **below threshold, the decoded noisy
law of the observables is the Born law of the logical operators they measure, up to the cluster
bound, on every input state** (`tvR_born_tv_le`).

## Main results

* `TVExtraction.backPropPauli_circT`, `TVExtraction.trace_ofZ_region`.
* `TVExtraction.sum_cleanDetObsProb_circT`: the noiseless law is the Born law.
* `TVExtraction.exists_reference_tvR_le`, `TVExtraction.exists_reference_tvR_le_ceil`: the reference
  syndrome with the cluster bounds, from which the two-sided bounds of this directory follow.
* `TVExtraction.tvR_born_tv_le`: **the decoded noisy law is the Born law up to the cluster
  bound**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ}

/-- The vector of a data operator on the qubits of the extraction circuit: zero on the
ancillas. -/
def dataZ (v : V → F2) : Qb V S T → F2 := Sum.elim v 0

theorem dataZ_sum {ι : Type*} (s : Finset ι) (c : ι → F2) (v : ι → V → F2) :
    (dataZ (S := S) (T := T) (∑ i ∈ s, c i • v i)) = ∑ i ∈ s, c i • dataZ (v i) := by
  funext j
  rcases j with q | j
  · simp [dataZ, Finset.sum_apply]
  · simp [dataZ, Finset.sum_apply]

end CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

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

/-- **The expectation of a back-propagated region on an input state** is that of its data
part: the `Z`-check ancillas are in `|0⟩`, and the region vanishes on the `X`-check ancillas. -/
theorem trace_ofZ_region (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    {ψ : (Qb V S.sh T → F2) → ℂ} (hψ : ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace)
    {w : Fin (circT S).numMeas → F2} (hX : ∀ r a, S.hX r a ⬝ᵥ dReg w r.val = 0) :
    (Pauli.toMatrix (Pauli.ofZ (region w 0)) * vecMulVec ψ (star ψ)).trace =
      star ψ ⬝ᵥ (Pauli.toMatrix (Pauli.ofZ (dataZ (dReg w 0))) *ᵥ ψ) := by
  set u : Qb V S.sh T → F2 := region w 0 + dataZ (dReg w 0) with hu_def
  have hu : u ∈ inputCZ (S := S.sh) (T := T) B := by
    refine ⟨?_, fun r a => ?_⟩
    · have e : (fun q => u (dq q)) = 0 := by
        funext q
        simp only [hu_def, Pi.add_apply, region_zero_dq, dataZ, Sum.elim_inl, Pi.zero_apply]
        exact congrFun (F2.vec_add_self (dReg w 0)) q
      rw [e]
      exact B.zero_mem
    · change region w 0 (xa r a) + 0 = 0
      rw [region_zero_xa, hX, add_zero]
  have hsplit : region w 0 = dataZ (dReg w 0) + u := by
    rw [hu_def, add_comm (region w 0), ← add_assoc, F2.vec_add_self, zero_add]
  have hfix : Pauli.toMatrix (Pauli.ofZ u) *ᵥ ψ = ψ := hψ _ (CSSCode.ofZ_mem_toStabCode hu)
  rw [hsplit, GenPauli.ofZ_add, map_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm, ← Matrix.mulVec_mulVec, hfix]

variable {O : Type} [Fintype O] [DecidableEq O]

omit [DecidableEq O] in
theorem vecMul_obs_detectorsTM (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (s : O → F2) :
    s ᵥ* (detectorsTM S E W).obs = ∑ i, s i • W i := by
  funext m
  simp [Matrix.vecMul, dotProduct, detectorsTM, Finset.sum_apply]

/-- **The noiseless law of `Z`-supported observables is the Born law** of the commuting data
operators `Z^{dReg (W o) 0}` on the input, for every input state of `stateCodeB A B` on which
the `X`-checks are orthogonal to the data regions of the observables. -/
theorem sum_cleanDetObsProb_circT (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    {ψ : (Qb V S.sh T → F2) → ℂ} (hψ : ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (hWz : ∀ o, ZSupp (W o)) (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) (o : O → F2) :
    ∑ d, cleanDetObsProb (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) (d, o) =
      zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ o := by
  have hz : ∀ s : O → F2, ZSupp (∑ i, s i • W i) := fun s =>
    ZSupp.sum _ fun i _ => (hWz i).smul (s i)
  have hX : ∀ (s : O → F2) r a, S.hX r a ⬝ᵥ dReg (∑ i, s i • W i) r.val = 0 := by
    intro s r a
    simp only [dReg_sum, dReg_smul, dotProduct_sum, dotProduct_smul, hWX, smul_zero,
      Finset.sum_const_zero]
  rw [sum_cleanDetObsProb_eq (circT S) measHermitian_circT _
    (fun s => by rw [vecMul_obs_detectorsTM]; exact isCommutingCheck_of_zSupp (hz s))]
  unfold zBornLaw
  congr 2
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [vecMul_obs_detectorsTM, backPropPauli_circT (hz s), trace_ofZ_region A B hAB hψ (hX s),
    dReg_sum]
  simp only [dReg_smul, dataZ_sum]

/-- **The noiseless law of the observables is their Born law**, when only the detector record `d₀`
has positive probability. -/
theorem cleanObsLaw_circT (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    {ψ : (Qb V S.sh T → F2) → ℂ} (hψ : ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (hWz : ∀ o, ZSupp (W o)) (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    {d₀ : Fin (T + 2) × Fin S.sh.nZ → F2}
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec ψ (star ψ)) (d, o) = 0) :
    cleanObsLaw (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
  funext o
  rw [← sum_cleanDetObsProb_circT A B hAB hψ E W hWz hWX o, cleanObsLaw,
    Finset.sum_eq_single d₀ (fun d _ hd => hz d o hd) (fun h => absurd (mem_univ _) h)]

/-- **The reference syndrome**: with the detectors outside `E` deterministic on the input code,
there is one detector record `d₀` that is certain on every input state of `stateCodeB A B`. -/
theorem exists_reference_circT (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2, ∀ {ψ : (Qb V S.sh T → F2) → ℂ},
      ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace →
      ∀ d o, d ≠ d₀ →
        cleanDetObsProb (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) (d, o) = 0 :=
  FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circT S) measHermitian_circT (detectorsTM S E W) (stateCodeB (S := S.sh) (T := T) A B hAB)
    (detectorsTM_isDeterministic_B A B hAB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))

/-- **The cluster bound with its reference syndrome**, for the circuit: one record `d₀` is certain
on every input state of `stateCodeB A B`, and below threshold the decoded noisy law with reference
`d₀` is the Born law of the observables up to the cluster bound. -/
theorem exists_reference_tvR_le (A B : LinearCode F2 V) (hAB : B ≤ A.dual) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (memDemTM S E W)} (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace → ∀ d o, d ≠ d₀ →
          cleanDetObsProb (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) (d, o) = 0) ∧
      ∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ D /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, hz⟩ := exists_reference_circT A B hAB E hdet W
  refine ⟨d₀, hz, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_⟩
  rw [← cleanObsLaw_circT A B hAB hψ E W hWz hWX (hz hψ)]
  exact qicCircuit_decoded_tv_le_random_of_ldpc (circT S) (detectorsTM S E W) (faultModelT S)
    hdec (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hdist hD1 _ d₀
    (hz hψ) (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ (hz hψ)) hw hp0 hp

/-- **The cluster bound with the sharp exponent `⌈D/2⌉` and its reference syndrome**, for the
circuit. -/
theorem exists_reference_tvR_le_ceil (A B : LinearCode F2 V) (hAB : B ≤ A.dual) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (memDemTM S E W)} (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace → ∀ d o, d ≠ d₀ →
          cleanDetObsProb (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) (d, o) = 0) ∧
      ∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ D * p ^ ((D + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, hz⟩ := exists_reference_circT A B hAB E hdet W
  refine ⟨d₀, hz, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_⟩
  rw [← cleanObsLaw_circT A B hAB hψ E W hWz hWX (hz hψ)]
  exact qicCircuit_decoded_tv_le_random_ceil (circT S) (detectorsTM S E W) (faultModelT S)
    hdec (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hdist hD1 _ d₀
    (hz hψ) (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ (hz hψ)) hw hp0 hp

/-- **Below threshold, the decoded noisy law of the observables is the Born law of the logical
operators they measure**, up to the cluster bound, on every input state of `stateCodeB A B`: the
detectors outside `E` are deterministic on the input, the observables are `Z`-supported and their
data regions are orthogonal to the `X`-checks. -/
theorem tvR_born_tv_le (A B : LinearCode F2 V) (hAB : B ≤ A.dual) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (memDemTM S E W)} (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      ∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ D /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) :=
  let ⟨d₀, _, h⟩ :=
    exists_reference_tvR_le A B hAB hsub E hconst hdet W hWz hWX hX hZ hD1 hdist hdec
  ⟨d₀, h⟩

end TVExtraction

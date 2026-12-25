/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Born
import FTQCLean.FT.CircuitTV.RandomH

/-!
# The Hadamard-dual circuits measure the right logical `X` operators

The Hadamard dual of `FT/CircuitTV/Born.lean`: in the dual circuit `circHT S`, a `Z`-supported
mask of the original circuit back-propagates to the `X`-type operator on its region
(`backPropPauli_circHT`). So the noiseless law of the observables of the dual circuit is the Born
law of the commuting data operators `X^{dReg (W o) 0}` on every input state of `stateHCodeB A B`
(`sum_cleanDetObsProb_circHT`), and below threshold the decoded noisy law matches it up to the
cluster bound (`tvRH_born_tv_le`).
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction Symp

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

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
  simp only [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.x_mk, x_hswap, Symp.z_mk,
    Fin.val_zero] at hx
  rw [hv, hx]

/-- **The expectation of a dual back-propagated region on an input state** is that of its data
part. -/
theorem trace_ofX_region (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    {ψ : (Qb V S.sh T → F2) → ℂ} (hψ : ψ ∈ (stateHCodeB (S := S.sh) (T := T) A B hAB).codeSpace)
    {w : Fin (circT S).numMeas → F2} (hX : ∀ r a, S.hX r a ⬝ᵥ dReg w r.val = 0) :
    (Pauli.toMatrix (Pauli.ofX (region w 0)) * vecMulVec ψ (star ψ)).trace =
      star ψ ⬝ᵥ (Pauli.toMatrix (Pauli.ofX (dataZ (dReg w 0))) *ᵥ ψ) := by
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
  have hfix : Pauli.toMatrix (Pauli.ofX u) *ᵥ ψ = ψ := hψ _ (CSSCode.ofX_mem_toStabCode hu)
  rw [hsplit, GenPauli.ofX_add, map_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm, ← Matrix.mulVec_mulVec, hfix]

variable {O : Type} [Fintype O] [DecidableEq O]

omit [DecidableEq O] in
theorem vecMul_obs_detectorsHTM (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (s : O → F2) :
    s ᵥ* (detectorsHTM S E W).obs = fun m => (∑ i, s i • W i) (hMeas (circT S) m) := by
  funext m
  simp [Matrix.vecMul, dotProduct, hDet, detectorsTM, Finset.sum_apply]

/-- **The noiseless law of the observables of the dual circuit is the Born law** of the
commuting data operators `X^{dReg (W o) 0}` on the input. -/
theorem sum_cleanDetObsProb_circHT (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    {ψ : (Qb V S.sh T → F2) → ℂ} (hψ : ψ ∈ (stateHCodeB (S := S.sh) (T := T) A B hAB).codeSpace)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (hWz : ∀ o, ZSupp (W o)) (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) (o : O → F2) :
    ∑ d, cleanDetObsProb (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) (d, o) =
      xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ o := by
  have hz : ∀ s : O → F2, ZSupp (∑ i, s i • W i) := fun s =>
    ZSupp.sum _ fun i _ => (hWz i).smul (s i)
  have hX : ∀ (s : O → F2) r a, S.hX r a ⬝ᵥ dReg (∑ i, s i • W i) r.val = 0 := by
    intro s r a
    simp only [dReg_sum, dReg_smul, dotProduct_sum, dotProduct_smul, hWX, smul_zero,
      Finset.sum_const_zero]
  rw [sum_cleanDetObsProb_eq (circHT S) measHermitian_circHT _
    (fun s => by
      rw [vecMul_obs_detectorsHTM]
      exact (isCommutingCheck_hc _ isZInstr_circT _).2 (isCommutingCheck_of_zSupp (hz s)))]
  unfold xBornLaw
  congr 2
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [vecMul_obs_detectorsHTM, backPropPauli_circHT (hz s), trace_ofX_region A B hAB hψ (hX s),
    dReg_sum]
  simp only [dReg_smul, dataZ_sum]

/-- **The noiseless law of the observables is their Born law**, when only the detector record `d₀`
has positive probability. -/
theorem cleanObsLaw_circHT (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    {ψ : (Qb V S.sh T → F2) → ℂ} (hψ : ψ ∈ (stateHCodeB (S := S.sh) (T := T) A B hAB).codeSpace)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (hWz : ∀ o, ZSupp (W o)) (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    {d₀ : Fin (T + 2) × Fin S.sh.nZ → F2}
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec ψ (star ψ)) (d, o) = 0) :
    cleanObsLaw (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
  funext o
  rw [← sum_cleanDetObsProb_circHT A B hAB hψ E W hWz hWX o, cleanObsLaw,
    Finset.sum_eq_single d₀ (fun d _ hd => hz d o hd) (fun h => absurd (mem_univ _) h)]

/-- **The reference syndrome**: with the detectors outside `E` deterministic on the input code,
there is one detector record `d₀` that is certain on every input state of `stateHCodeB A B`. -/
theorem exists_reference_circHT (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2, ∀ {ψ : (Qb V S.sh T → F2) → ℂ},
      ψ ∈ (stateHCodeB (S := S.sh) (T := T) A B hAB).codeSpace →
      ∀ d o, d ≠ d₀ →
        cleanDetObsProb (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) (d, o) = 0 :=
  FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circHT S) measHermitian_circHT (detectorsHTM S E W)
    (stateHCodeB (S := S.sh) (T := T) A B hAB)
    (fun k => (deterministicCheck_hc _ isZInstr_circT (mem_stateHCodeB_hat A B hAB) _).2
      (detectorsTM_isDeterministic_B A B hAB E W hdet k))
    (fun k => (isCommutingCheck_hc _ isZInstr_circT _).2
      (isCommutingCheck_of_zSupp (zSupp_detRowE E k)))

/-- **The cluster bound with its reference syndrome**, for the dual circuit: one record `d₀` is
certain on every input state of `stateHCodeB A B`, and below threshold the decoded noisy law with
reference `d₀` is the Born law of the observables up to the cluster bound. -/
theorem exists_reference_tvRH_le (A B : LinearCode F2 V) (hAB : B ≤ A.dual) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))}
    (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := S.sh) (T := T) A B hAB).codeSpace → ∀ d o, d ≠ d₀ →
          cleanDetObsProb (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) (d, o) = 0) ∧
      ∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := S.sh) (T := T) A B hAB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ D /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) := by
  have hdem := dem_circHT (S := S) E W
  obtain ⟨d₀, hz⟩ := exists_reference_circHT A B hAB E hdet W
  refine ⟨d₀, hz, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_⟩
  rw [← cleanObsLaw_circHT A B hAB hψ E W hWz hWX (hz hψ)]
  refine qicCircuit_decoded_tv_le_random_of_ldpc (circHT S) (detectorsHTM S E W)
    (faultModelHT S) hdec ?_ (one_le_memDelta _ _ _) ?_ hD1 _ d₀
    (hz hψ) (isProbDist_cleanObsLaw (circHT S) measHermitian_circHT _ hnorm d₀ (hz hψ)) hw hp0 hp
  · rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ
  · rw [hdem]; exact hdist

/-- **The cluster bound with the sharp exponent `⌈D/2⌉` and its reference syndrome**, for the
dual circuit. -/
theorem exists_reference_tvRH_le_ceil (A B : LinearCode F2 V) (hAB : B ≤ A.dual) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))}
    (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := S.sh) (T := T) A B hAB).codeSpace → ∀ d o, d ≠ d₀ →
          cleanDetObsProb (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) (d, o) = 0) ∧
      ∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := S.sh) (T := T) A B hAB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ D * p ^ ((D + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) := by
  have hdem := dem_circHT (S := S) E W
  obtain ⟨d₀, hz⟩ := exists_reference_circHT A B hAB E hdet W
  refine ⟨d₀, hz, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_⟩
  rw [← cleanObsLaw_circHT A B hAB hψ E W hWz hWX (hz hψ)]
  refine qicCircuit_decoded_tv_le_random_ceil (circHT S) (detectorsHTM S E W)
    (faultModelHT S) hdec ?_ (one_le_memDelta _ _ _) ?_ hD1 _ d₀
    (hz hψ) (isProbDist_cleanObsLaw (circHT S) measHermitian_circHT _ hnorm d₀ (hz hψ)) hw hp0 hp
  · rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ
  · rw [hdem]; exact hdist

/-- **Below threshold, the decoded noisy law of the observables of the dual circuit is the Born
law of the logical `X` operators they measure**, up to the cluster bound, on every input state of
`stateHCodeB A B`. -/
theorem tvRH_born_tv_le (A B : LinearCode F2 V) (hAB : B ≤ A.dual) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))}
    (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      ∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := S.sh) (T := T) A B hAB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ D /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) :=
  let ⟨d₀, _, h⟩ :=
    exists_reference_tvRH_le A B hAB hsub E hconst hdet W hWz hWX hX hZ hD1 hdist hdec
  ⟨d₀, h⟩

end TVExtraction

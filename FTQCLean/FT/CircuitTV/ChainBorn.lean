/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Born
import FTQCLean.FT.CircuitTV.Chain

/-!
# Lattice surgery on a chain measures the logical operators with the Born law

The logical outcomes of the chain surgery of `FT/CircuitTV/Chain.lean` measure, on the input,
the data operators `chainLog d k`: for the seam between the patches `j` and `j + 1`, the product
`Z_j ⊗ Z_{j+1}` of the logical `Z` of patch `j` (its last row) and of patch `j + 1` (its first
row); for patch `j`, its logical `Z` (its first row). These operators commute, and below threshold
the decoded noisy joint law of the outcomes is their joint Born law on the input state, up to the
cluster bound, uniformly over all input states of the patches. The seam qubits may start in any
state.

The case `k = 1` is the measurement of `Z ⊗ Z` on two patches by lattice surgery, and `k = 0` is the
memory of one patch.

## Main results

* `TVChain.dReg_chainW_zero`: the observables measure `chainLog d k`.
* `TVChain.chainR_born_tv_le`: the decoded law is the Born law up to the cluster bound.
* `TVChain.chainR_born_threshold`, `TVChain.chainR_born_threshold_depol`: **the threshold theorem
  for multi-patch lattice surgery as a logical measurement**: for every input state of the
  patches, the decoded outcomes have the Born law of `Z_j ⊗ Z_{j+1}` and `Z_j` up to `ε`.
* `TVChain.memoryR_born_threshold`: the single-patch case, surface-code memory.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut

namespace TVChain

variable {d k T : ℕ} {m0 m1 : ℕ → ℕ}

/-! ### The patch input -/

/-- The `Z`-stabilizers of the patches: the span of the checks off the seams. -/
def patchZ (d k : ℕ) : LinearCode F2 (RQ (chainR d k) d) :=
  Submodule.span F2 ((fun b => (rectSched (chainR d k) d).hZ b) '' {b | b ∉ chainRnd d k})

theorem patchZ_le_dual_bot (d k : ℕ) : patchZ d k ≤ (⊥ : LinearCode F2 (RQ (chainR d k) d)).dual :=
  fun _ _ => LinearCode.mem_dual.2 fun y hy => by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

/-- The input code of the patches: the data in any state on which the `Z`-checks of the patches
are `+1` (every logical state of the patches, any state of the seams), the `X`-check ancillas in
`|+⟩` and the `Z`-check ancillas in `|0⟩`. -/
def patchCode (d k T : ℕ) :
    StabCode (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T) :=
  stateCodeB (S := rectSched (chainR d k) d) (T := T) ⊥ (patchZ d k) (patchZ_le_dual_bot d k)

/-! ### The measured operators -/

/-- The logical operators measured by the chain surgery: for seam `j + 1`, the product of the
last row of patch `j` and the first row of patch `j + 1` (the logical `Z_j ⊗ Z_{j+1}`); for patch
`j`, its first row (its logical `Z_j`). -/
def chainLog (d k : ℕ) : Fin k ⊕ Fin (k + 1) → RQ (chainR d k) d → F2
  | .inl j => zrow (chainR d k) d (sRow d (j.val + 1) - 1) +
      zrow (chainR d k) d (sRow d (j.val + 1) + 1)
  | .inr j => zrow (chainR d k) d (j.val * (d + 1))

/-- The checks of a seam in the first round of its merge multiply to `Z_j ⊗ Z_{j+1}`. -/
theorem zU_seam (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M) (j : Fin k) :
    zU (S := chainSched d k T m0 m1)
      ⟨m0 (j.val + 1), by have := hM (j.val + 1) (by omega) (by omega); omega⟩
      (seamBand d k (j.val + 1)) = chainLog d k (.inl j) := by
  have h := hM (j.val + 1) (by omega) (by omega)
  have hsd := le_sRow (d := d) (j := j.val + 1) (by omega)
  have hsk := sRow_lt (d := d) (k := k) (j := j.val + 1) (by omega) (by omega)
  exact zU_band (fun x h1 h2 => chain_on (by omega) ⟨le_rfl, h.1⟩ (by omega) (by omega))
    (by omega) (by change _ < k * (d + 1) + d; omega)

/-- **The observables of the chain measure `chainLog d k`.** -/
theorem dReg_chainW_zero (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M)
    (o : Fin k ⊕ Fin (k + 1)) :
    dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) 0 = chainLog d k o := by
  rcases o with j | j
  · rw [chainW_inl hM, dReg_rMask, ite_eq_left (Nat.zero_le _), zU_seam hd hM]
  · exact dReg_obsRow _ _

theorem mem_dual_bot_chain (v : RQ (chainR d k) d → F2) :
    v ∈ (⊥ : LinearCode F2 (RQ (chainR d k) d)).dual :=
  LinearCode.mem_dual.2 fun y hy => by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

/-- The observables of the chain are deterministic on every input, with no assumption on the data
code. -/
theorem chainW_detCond_bot (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M)
    (o : Fin k ⊕ Fin (k + 1)) :
    DetCond (S := chainSched d k T m0 m1) ⊥ (chainW d k T m0 m1 o) := by
  refine ⟨?_, mem_dual_bot_chain _, fun r a => ?_⟩
  · rcases o with j | j
    exacts [zSupp_rMask _ _, zSupp_obsRow _]
  · rcases o with j | j
    · rw [chainW_inl hM, dReg_rMask]
      split_ifs
      · rw [zU_seam hd hM, chainLog, dotProduct_add, cut_hX_dot_zrow, cut_hX_dot_zrow, add_zero]
      · exact dotProduct_zero _
    · rw [chainW, dReg_obsRow]
      exact cut_hX_dot_zrow r a _

/-- The data operators of the observables of the chain are those of `chainLog d k`. -/
theorem dataZ_dReg_chainW (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M) :
    (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
      (dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) 0)) =
      fun o => dataZ (chainLog d k o) :=
  funext fun o => by rw [dReg_chainW_zero hd hM]

/-- The kept comparisons of the chain are deterministic on the inputs of the patches. -/
theorem chainE_detCond : ∀ c ∉ chainE d k T m0 m1, DetCond (S := chainSched d k T m0 m1)
    (patchZ d k).dual (detRow c) :=
  cut_detCond (patchZ d k).dual fun b hb _ => by
    rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩

/-- **The decoded law of the chain surgery is the Born law of `chainLog d k`** up to the cluster
bound with distance `min(d, M)`, on every input state of `stateCodeB A B` whose data
`Z`-stabilizers `B` contain the checks off the seams. -/
theorem chainR_born_tv_le (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (hM : Windows k T m0 m1 M) (A B : LinearCode F2 (RQ (chainR d k) d)) (hAB : B ≤ A.dual)
    (hZB : ∀ b ∉ chainRnd d k, (rectSched (chainR d k) d).hZ b ∈ B)
    {dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
      (chainW d k T m0 m1))} (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := rectSched (chainR d k) d) (T := T) A B hAB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1)) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w)
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hW := chainW_detCond_bot hd hM
  have e := dataZ_dReg_chainW hd hM
  obtain ⟨d₀, h⟩ := tvR_born_tv_le A B hAB cut_isSub (chainE d k T m0 m1) cut_constAt
    (cut_detCond B.dual fun b hb _ => by rw [LinearCode.dual_dual]; exact hZB b hb) _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1)
    (distGE_chainJoint hd hM) hdec
  refine ⟨d₀, fun {ψ} hψ hnorm {w p} hw hp0 hp => ?_⟩
  have h' := h hψ hnorm hw hp0 hp
  rwa [e] at h'

/-- **The threshold theorem for multi-patch lattice surgery as a logical measurement.** For every
number `k + 1` of patches, every physical error rate `p` below the threshold `(2 e Δ)⁻²` and every
`ε > 0`, there is a distance beyond which the simultaneous `Z`-merge of a chain of `k + 1`
distance-`d` rotated surface-code patches (`d` rounds on the separate patches, `d + 1` merged
rounds, `d` rounds after the split; decoded by minimum weight) outputs, on every input state of
the patches, the outcomes of `Z_j ⊗ Z_{j+1}` and `Z_j` with their joint Born law on that state up
to total-variation error `ε`, under every local stochastic circuit noise of strength `p`. -/
theorem chainR_born_threshold (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
        ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
          ψ ∈ (patchCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
              (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ},
            IsLocalStochastic w (fun _ => p) →
            tvDist (mixedDecodedOutLaw
                (circT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (detectorsTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (faultModelT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (memDemTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d))).minWeightDecoder d₀
                (Matrix.vecMulVec ψ (star ψ)) w)
              (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d)
                (T := 3 * d) (chainLog d k o)) ψ)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 420 * ((k : ℝ) + 1))
    (by positivity) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, h⟩ := chainR_born_tv_le d k (3 * d) (fun _ => d) (fun _ => 2 * d) (d + 1) hd1
    (by omega) (windows_ghz d k) ⊥ (patchZ d k) (patchZ_le_dual_bot d k)
    (fun b hb => Submodule.subset_span ⟨b, hb, rfl⟩)
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  refine ⟨d₀, fun {_} hψ hnorm {_} hw => ?_⟩
  have h' := h hψ hnorm hw hp0 hp
  rw [show min d (d + 1) = d by omega] at h'
  exact h'.trans (hN _ (card_mech_chain_le d k))

/-- **The threshold theorem for multi-patch lattice surgery as a logical measurement, under
circuit-level depolarizing noise.** -/
theorem chainR_born_threshold_depol (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
        ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
          ψ ∈ (patchCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
            tvDist (mixedDecodedOutLaw
                (circT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (detectorsTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (faultModelT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (memDemTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d))).minWeightDecoder d₀
                (Matrix.vecMulVec ψ (star ψ))
                (depolWeight (rectSched (chainR d k) d) (3 * d) p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d)
                (T := 3 * d) (chainLog d k o)) ψ)) ≤ ε := by
  obtain ⟨D, hD⟩ := chainR_born_threshold k hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, h⟩ := hD d hd
    ⟨d₀, fun hψ hnorm => h hψ hnorm (isLocalStochastic_depolWeight hp0
      (hp.le.trans RotatedMemory.threshold_le_one))⟩⟩


/-- **The threshold theorem for surface-code memory as a logical measurement.** The chain with a
single patch (`k = 0`) is the memory experiment of one distance-`d` rotated surface-code patch for
`3d + 1` rounds followed by a transversal readout: below threshold, for large distance its decoded
logical outcome has the Born law of the logical `Z` (`chainLog d 0 (.inr 0)`, the first data row)
on every input state of the patch, up to total-variation error `ε`. -/
theorem memoryR_born_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
        ∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) (3 * d) → F2) → ℂ},
          ψ ∈ (patchCode d 0 (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          ∀ {w : Finset (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
              (rectSched (chainR d 0) d).nZ 4 (3 * d)) → ℝ},
            IsLocalStochastic w (fun _ => p) →
            tvDist (mixedDecodedOutLaw
                (circT (chainSched d 0 (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (detectorsTM (chainSched d 0 (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d 0 (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d 0 (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (faultModelT (chainSched d 0 (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (memDemTM (chainSched d 0 (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d 0 (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d 0 (3 * d) (fun _ => d) (fun _ => 2 * d))).minWeightDecoder d₀
                (Matrix.vecMulVec ψ (star ψ)) w)
              (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d)
                (T := 3 * d) (chainLog d 0 o)) ψ)) ≤ ε :=
  chainR_born_threshold 0 hp0 hp hε

end TVChain

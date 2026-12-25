/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Multi
import FTQCLean.FT.CircuitTV.Surgery

/-!
# The joint logical law of lattice surgery

The merge-and-split circuit of `FT/CircuitTV/Surgery.lean` with three observables: the in-flight
outcome of the `Z ⊗ Z` measurement (the seam checks of the first merged round), and the final
logical readouts `Z_A` (data row `0`) and `Z_B` (data row `2d`) of the two patches after the split.
Below threshold, the decoded triple of logical outcomes has the ideal joint law up to the cluster
bound with distance `min(d, m1 - m0 + 1)`: lattice surgery measures `Z ⊗ Z` and leaves the logical
`Z`-observables of the patches intact.

The final readouts are certified by readout cuts (`TVExtraction.distGE_memDemT_readout`): the
rows `0, …, d - 1` for `Z_A` and `2d, …, d + 1` for `Z_B`, built from patch checks only, which
are compared in every round.

## Main results

* `TVSurgery.surgeryJoint_decoded_tv_le`: the threshold bound for the joint law.
* `TVSurgery.surgeryJoint_threshold`: the threshold theorem from the seam input.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect CircuitSurgery

namespace TVSurgery

variable {d m0 m1 T : ℕ}

/-- The three logical observables: the in-flight `Z ⊗ Z` outcome of round `τ` and the final
readouts of `Z_A` and `Z_B`. -/
noncomputable def surgW (d m0 m1 T : ℕ) (τ : Fin (T + 1)) :
    Fin 3 → Fin (circT (surgSched d m0 m1 T)).numMeas → F2 :=
  ![rMask τ (mergeB d), TVExtraction.obsRow (zrow (2 * d + 1) d 0),
    TVExtraction.obsRow (zrow (2 * d + 1) d (2 * d))]

theorem dist_mono {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
    {P : DistProblem Con Obs ι} {D D' : ℕ} (h : P.DistGE D) (hD : D' ≤ D) : P.DistGE D' :=
  fun f hf => hD.trans (h f hf)

/-- The last-round check vectors with nonzero coefficients are the layout's. -/
theorem lam_smul_hZ_last {lam : Fin (rectSched (2 * d + 1) d).nZ → F2}
    (hlam : ∀ b ∈ mergeB d, lam b = 0) (b : Fin (rectSched (2 * d + 1) d).nZ) :
    lam b • (surgSched d m0 m1 T).hZ (Fin.last T) b = lam b • (rectSched (2 * d + 1) d).hZ b := by
  by_cases hb : b ∈ mergeB d
  · rw [hlam b hb, zero_smul, zero_smul]
  · rw [surg_hZ, ite_eq_left (Or.inr hb)]

/-- **The final readout of `Z_A` has distance `d`.** -/
theorem distGE_surg_zA (hd : 1 ≤ d) (w : Fin (circT (surgSched d m0 m1 T)).numMeas → F2)
    (hw : w = TVExtraction.obsRow (zrow (2 * d + 1) d 0)) :
    (memDemT (surgSched d m0 m1 T) (surgE d m0 m1 T) w).DistGE d := by
  subst hw
  have hlamB : ∀ i : Fin d, ∀ b ∈ mergeB d, lamR (2 * d + 1) d i.val b = 0 := by
    intro i b hb
    have := i.isLt
    simp only [mergeB, mem_filter, mem_univ, true_and] at hb
    simp only [lamR]
    exact ite_eq_right fun h => by omega
  refine distGE_memDemT_readout (S := surgSched d m0 m1 T) (surgE d m0 m1 T) _
    (fun i => zrow (2 * d + 1) d i.val) (fun i => lamR (2 * d + 1) d i.val)
    (fun i => ?_) (fun i c hc => ?_) (fun q i j hi hj => ?_)
    (fun r a k u v i j hi hj => ?_) (fun i r a => surg_hX_dot_zrow r a _)
  · have := i.isLt
    rw [zrow_eq i.val (by omega)]
    congr 1
    exact Finset.sum_congr rfl fun b _ => (lam_smul_hZ_last (hlamB i) b).symm
  · simp only [surgE, mem_filter, mem_univ, true_and] at hc
    exact hlamB i c.2 hc.1
  · simp only [zrow] at hi hj
    split_ifs at hi hj with h1 h2
    · exact Fin.ext (h1.symm.trans h2)
    all_goals exact absurd rfl ‹_›
  · exact Fin.ext ((surg_hook_row r a k u v _ hi).trans (surg_hook_row r a k u v _ hj).symm)

/-- **The final readout of `Z_B` has distance `d`.** -/
theorem distGE_surg_zB (hd : 1 ≤ d) (w : Fin (circT (surgSched d m0 m1 T)).numMeas → F2)
    (hw : w = TVExtraction.obsRow (zrow (2 * d + 1) d (2 * d))) :
    (memDemT (surgSched d m0 m1 T) (surgE d m0 m1 T) w).DistGE d := by
  subst hw
  let lam : Fin d → Fin (rectSched (2 * d + 1) d).nZ → F2 := fun i b =>
    lamR (2 * d + 1) d (2 * d - i.val) b + lamR (2 * d + 1) d (2 * d) b
  have hlamB : ∀ i : Fin d, ∀ b ∈ mergeB d, lam i b = 0 := by
    intro i b hb
    have := i.isLt
    simp only [mergeB, mem_filter, mem_univ, true_and] at hb
    simp only [lam, lamR]
    split_ifs <;> first | omega | rfl
  refine distGE_memDemT_readout (S := surgSched d m0 m1 T) (surgE d m0 m1 T) _
    (fun i => zrow (2 * d + 1) d (2 * d - i.val)) lam
    (fun i => ?_) (fun i c hc => ?_) (fun q i j hi hj => ?_)
    (fun r a k u v i j hi hj => ?_) (fun i r a => surg_hX_dot_zrow r a _)
  · have := i.isLt
    have key := zrow_add_zrow (R := 2 * d + 1) (C := d) (2 * d - i.val) (2 * d) (by omega)
      (by omega)
    have e : zrow (2 * d + 1) d (2 * d - i.val) =
        zrow (2 * d + 1) d (2 * d) + ∑ b, lam i b • (rectSched (2 * d + 1) d).hZ b := by
      rw [← key, add_left_comm, F2.vec_add_self, add_zero]
    rw [e]
    congr 1
    exact Finset.sum_congr rfl fun b _ => (lam_smul_hZ_last (hlamB i) b).symm
  · simp only [surgE, mem_filter, mem_univ, true_and] at hc
    exact hlamB i c.2 hc.1
  · have := i.isLt
    have := j.isLt
    simp only [zrow] at hi hj
    split_ifs at hi hj with h1 h2
    · exact Fin.ext (by omega)
    all_goals exact absurd rfl ‹_›
  · have := i.isLt
    have := j.isLt
    have h1 := surg_hook_row r a k u v _ hi
    have h2 := surg_hook_row r a k u v _ hj
    exact Fin.ext (by omega)

/-- **The distance of the joint law** is `min(d, m1 - m0 + 1)`. -/
theorem distGE_surgJoint (hd : 1 ≤ d) (h01 : m0 ≤ m1) (h1T : m1 ≤ T) :
    (memDemTM (surgSched d m0 m1 T) (surgE d m0 m1 T)
      (surgW d m0 m1 T ⟨m0, by omega⟩)).DistGE (min d (m1 - m0 + 1)) := by
  refine distGE_memDemTM _ _ fun o => ?_
  fin_cases o
  · exact distGE_surg hd h01 h1T
  · exact dist_mono (distGE_surg_zA hd _ rfl) (min_le_left _ _)
  · exact dist_mono (distGE_surg_zB hd _ rfl) (min_le_left _ _)

theorem surgW_detCond (hd : 1 ≤ d) (h01 : m0 ≤ m1) (h1T : m1 ≤ T)
    (A : LinearCode F2 (RQ (2 * d + 1) d)) (hzLA : zZZ d ∈ A.dual)
    (hzA : zrow (2 * d + 1) d 0 ∈ A.dual) (hzB : zrow (2 * d + 1) d (2 * d) ∈ A.dual)
    (o : Fin 3) : DetCond (S := surgSched d m0 m1 T) A (surgW d m0 m1 T ⟨m0, by omega⟩ o) := by
  fin_cases o
  · exact surg_detCond_obs hd h01 h1T A hzLA
  · exact detCond_obsRow A _ hzA fun r a => surg_hX_dot_zrow r a _
  · exact detCond_obsRow A _ hzB fun r a => surg_hX_dot_zrow r a _

/-- **The threshold bound for the joint logical law of lattice surgery.** The decoded triple
(in-flight `Z ⊗ Z` outcome, final `Z_A`, final `Z_B`) has the ideal law up to the cluster bound
with distance `min(d, m1 - m0 + 1)`, from every input on which the patch checks, `Z ⊗ Z`, `Z_A`
and `Z_B` are deterministic. -/
theorem surgeryJoint_decoded_tv_le (d m0 m1 T : ℕ) (hd : 1 ≤ d) (h01 : m0 ≤ m1) (h1T : m1 ≤ T)
    (A : LinearCode F2 (RQ (2 * d + 1) d))
    (hZA : ∀ b ∉ mergeB d, (rectSched (2 * d + 1) d).hZ b ∈ A.dual) (hzLA : zZZ d ∈ A.dual)
    (hzA : zrow (2 * d + 1) d 0 ∈ A.dual) (hzB : zrow (2 * d + 1) d (2 * d) ∈ A.dual)
    {dec : Decoder (memDemTM (surgSched d m0 m1 T) (surgE d m0 m1 T)
      (surgW d m0 m1 T ⟨m0, by omega⟩))} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Fin 3 → F2),
      ∀ {ψ : (Qb (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d) T → F2) → ℂ},
        ψ ∈ (stateCode (S := rectSched (2 * d + 1) d) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
            (rectSched (2 * d + 1) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (surgSched d m0 m1 T))
              (detectorsTM (surgSched d m0 m1 T) (surgE d m0 m1 T)
                (surgW d m0 m1 T ⟨m0, by omega⟩))
              (faultModelT (surgSched d m0 m1 T)) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
                (rectSched (2 * d + 1) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d (m1 - m0 + 1) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  tvM_decoded_tv_le A surg_isSub (surgE d m0 m1 T) surg_constAt (surg_detCond A hZA) _
    (surgW_detCond hd h01 h1T A hzLA hzA hzB) card_sX_le card_sZ_le (by omega)
    (distGE_surgJoint hd h01 h1T) hdec

/-- The joint law from the seam input, decoded by minimum weight. -/
theorem surgeryJoint_seam_minWeight_tv_le (d m0 m1 T : ℕ) (hd : 1 ≤ d) (h01 : m0 ≤ m1)
    (h1T : m1 ≤ T) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Fin 3 → F2),
      ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
          (rectSched (2 * d + 1) d).nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circT (surgSched d m0 m1 T))
            (detectorsTM (surgSched d m0 m1 T) (surgE d m0 m1 T)
              (surgW d m0 m1 T ⟨m0, by omega⟩))
            (faultModelT (surgSched d m0 m1 T))
            (memDemTM (surgSched d m0 m1 T) (surgE d m0 m1 T)
              (surgW d m0 m1 T ⟨m0, by omega⟩)).minWeightDecoder d₀
            (Matrix.vecMulVec (seamState d T) (star (seamState d T))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
              (rectSched (2 * d + 1) d).nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d (m1 - m0 + 1) /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hrow : ∀ i : ℕ, i ≠ d → zrow (2 * d + 1) d i ∈ (seamCode d).dual := fun i hi =>
    mem_dual_seamCode fun q hq => by simp only [zrow]; exact ite_eq_right fun h => by omega
  obtain ⟨d₀, o₀, h⟩ := surgeryJoint_decoded_tv_le d m0 m1 T hd h01 h1T (seamCode d)
    (fun b hb => mem_dual_seamCode (hZ_seam hb)) (mem_dual_seamCode (zZZ_seam hd))
    (hrow 0 (by omega)) (hrow (2 * d) (by omega))
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  exact ⟨d₀, o₀, fun hw hp hpt =>
    h (cssZeroState_mem_zeroCodeSpace _) (cssZeroState_norm _) hw hp hpt⟩

/-- **The threshold theorem for the joint logical law of lattice surgery.** Below threshold, for
large `d`, `d` rounds on the separate patches, `d + 1` merged rounds and `d` rounds after the
split (from the seam input, decoded by minimum weight) produce the in-flight `Z ⊗ Z` outcome and
the final `Z_A`, `Z_B` with the ideal joint law up to total-variation error `ε`. -/
theorem surgeryJoint_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (3 * d + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Fin 3 → F2),
        ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
            (rectSched (2 * d + 1) d).nZ 4 (3 * d)) → ℝ},
          IsLocalStochastic w (fun _ => p) →
          statDist (mixedDecodedOutLaw (circT (surgSched d d (2 * d) (3 * d)))
              (detectorsTM (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                (surgW d d (2 * d) (3 * d) ⟨d, by omega⟩))
              (faultModelT (surgSched d d (2 * d) (3 * d)))
              (memDemTM (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                (surgW d d (2 * d) (3 * d) ⟨d, by omega⟩)).minWeightDecoder d₀
              (Matrix.vecMulVec (seamState d (3 * d)) (star (seamState d (3 * d)))) w)
              (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 840) (by norm_num) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := surgeryJoint_seam_minWeight_tv_le d d (2 * d) (3 * d) hd1 (by omega)
    (by omega)
  refine ⟨d₀, o₀, fun hw => ?_⟩
  have h' := h hw hp0 hp
  rw [show min d (2 * d - d + 1) = d by omega] at h'
  exact h'.trans (hN _ (card_mech_surgTV_le d))

end TVSurgery

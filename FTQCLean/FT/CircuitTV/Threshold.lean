/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Degree
import FTQCLean.FT.CircuitTV.Distance
import FTQCLean.FT.ThresholdTheorem

/-!
# Circuit-level threshold for time-varying syndrome extraction

The threshold engine (`qicCircuit_decoded_tv_le_of_isStateDeterministic`) applied to a
time-varying sub-schedule: deterministic kept comparisons and observables (`DetCond`), locality of
the kept comparisons (`ConstAt`), slot degrees of the layout and a circuit-level distance `D` give
the decoded logical outcome up to the cluster bound with degree `memDelta W cX cZ` and distance
`D`, from every code state of `stateCode A`.

## Main results

* `TVExtraction.detCond_rMask`: determinism of a round cut.
* `TVExtraction.distGE_memDemTM`: the distance with several observables is the least distance of the
  single observables.
* `TVExtraction.tvM_decoded_tv_le`: the threshold bound for the joint law of several observables.
-/

open Matrix FlatCircuit ComposableFT CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

theorem dReg_rMask (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ)) (r : ℕ) :
    dReg (rMask τ U) r = if r ≤ τ.val then zU τ U else 0 := by
  rw [rMask, dReg_sum]
  simp only [dReg_mZ]
  split_ifs <;> simp [zU]

/-- **A round cut is deterministic** if its data parity is a `Z`-stabilizer of the input and
commutes with the `X`-checks of the rounds up to the cut. -/
theorem detCond_rMask (A : LinearCode F2 V) (τ : Fin (T + 1)) (U : Finset (Fin S.sh.nZ))
    (hA : zU τ U ∈ A.dual) (hX : ∀ r a, r ≤ τ → S.hX r a ⬝ᵥ zU τ U = 0) :
    DetCond A (rMask τ U) := by
  refine ⟨zSupp_rMask τ U, ?_, fun r a => ?_⟩
  · rw [dReg_rMask, ite_eq_left (Nat.zero_le _)]; exact hA
  · rw [dReg_rMask]
    split_ifs with h
    · exact hX r a h
    · exact dotProduct_zero _

variable {O : Type} [Fintype O]

/-- **The distance with several observables** is at least `D` if it is for each observable. -/
theorem distGE_memDemTM (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) {D : ℕ} (h : ∀ o, (memDemT S E (W o)).DistGE D) :
    (memDemTM S E W).DistGE D := by
  intro f ⟨hH, hL⟩
  obtain ⟨o, ho⟩ : ∃ o, ((memDemTM S E W).L *ᵥ f) o ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hL (funext h')
  refine h o f ⟨hH, fun h0 => ho ?_⟩
  exact congrFun h0 ()

/-- **Circuit-level threshold for time-varying syndrome extraction**, for the joint law of
several observables. -/
theorem tvM_decoded_tv_le [DecidableEq O] (A : LinearCode F2 V) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond A (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hW : ∀ o, DetCond A (W o)) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (memDemTM S E W)} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2) (o₀ : O → F2),
      ∀ {ψ : (Qb V S.sh T → F2) → ℂ}, ψ ∈ (stateCode (S := S.sh) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) wt) (liftIdeal (delta o₀)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ D /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) :=
  qicCircuit_decoded_tv_le_of_isStateDeterministic (circT S) measHermitian_circT
    (detectorsTM S E W) (faultModelT S) (stateCode (S := S.sh) (T := T) A)
    (detectorsTM_isStateDeterministic A E W hdet hW)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
    (fun o => isCommutingCheck_of_zSupp (hW o).1) hdec
    (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hdist hD1

end TVExtraction

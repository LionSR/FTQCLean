/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Degree
import FTQCLean.FT.CircuitTV.Distance
import FTQCLean.FT.CircuitMemory.Threshold

/-!
# Circuit-level threshold for time-varying syndrome extraction

The threshold engine (`qicCircuit_decoded_tv_le_of_isStateDeterministic`) applied to a
time-varying sub-schedule: deterministic kept comparisons and observable (`DetCond`), locality of
the kept comparisons (`ConstAt`), slot degrees of the layout and a circuit-level distance `D` give
the decoded logical outcome up to the cluster bound with degree `memDelta W cX cZ` and distance
`D`, from every code state of `stateCode A`.

## Main results

* `TVExtraction.detCond_rMask`: determinism of a round cut.
* `TVExtraction.tv_decoded_tv_le`: the threshold bound.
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

/-- **Circuit-level threshold for time-varying syndrome extraction.** -/
theorem tv_decoded_tv_le (A : LinearCode F2 V) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond A (detRow d : Fin (circT S).numMeas → F2))
    (w : Fin (circT S).numMeas → F2) (hw : DetCond A w) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemT S E w).DistGE D)
    {dec : Decoder (memDemT S E w)} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2) (o₀ : Unit → F2),
      ∀ {ψ : (Qb V S.sh T → F2) → ℂ}, ψ ∈ (stateCode (S := S.sh) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT S) (detectorsT S E w) (faultModelT S) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) wt) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ D /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) :=
  qicCircuit_decoded_tv_le_of_isStateDeterministic (circT S) measHermitian_circT
    (detectorsT S E w) (faultModelT S) (stateCode (S := S.sh) (T := T) A)
    (detectorsT_isStateDeterministic A E w hdet hw)
    (isCommutingCheck_detT E w) (isCommutingCheck_obsT E hw.1) hdec
    (degree_memDemT_le hsub E hconst w hX hZ) (one_le_memDelta _ _ _) hdist hD1

end TVExtraction

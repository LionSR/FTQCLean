/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Multi
import FTQCLean.FT.ThresholdRandom

/-!
# Circuit-level thresholds for arbitrary logical inputs

The input `stateCode A` of the time-varying extraction circuits is a single stabilizer state. This
file replaces it with the stabilizer code `stateCodeB A B` (data with `X`-stabilizers `A` and
`Z`-stabilizers `B ≤ A^⊥`, `X`-ancillas in `|+⟩`, `Z`-ancillas in `|0⟩`), whose code space holds
many logical states. Only the detectors have to be deterministic on it: the logical outcomes may
be random. The threshold bound then compares the decoded noisy law of the logical outcomes with
their noiseless law (`ComposableFT.qicCircuit_decoded_tv_le_random`).

## Main results

* `TVExtraction.deterministicCheck_of_dReg_B`: the determinism criterion for `stateCodeB`.
* `TVExtraction.tvR_decoded_tv_le`: **the threshold bound for the joint law of several observables
  on every input state of `stateCodeB A B`**, with no condition on the observables.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-- The `Z`-stabilizer space of the input with data `Z`-stabilizers `B`: the data part lies in
`B`, the `X`-check ancilla part vanishes, the `Z`-check ancilla part is free. -/
def inputCZ (B : LinearCode F2 V) : LinearCode F2 (Qb V S T) where
  carrier := {z | (fun q => z (dq q)) ∈ B ∧ ∀ r a, z (xa r a) = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨B.add_mem hx hy, fun r a => by simp [hx' r a, hy' r a]⟩
  zero_mem' := ⟨B.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨B.smul_mem c hx, fun r a => by simp [hx' r a]⟩

/-- The input code with data `X`-stabilizers `A` and data `Z`-stabilizers `B ≤ A^⊥`. -/
def inputCSSB (A B : LinearCode F2 V) (hAB : B ≤ A.dual) : CSSCode (Qb V S T) where
  C_X := inputCX A
  C_Z := inputCZ B
  orth := fun x hx => LinearCode.mem_dual.2 fun y hy => by
    obtain ⟨hxA, hxz⟩ := hx
    obtain ⟨hyB, hyx⟩ := hy
    rw [dotProduct_qb]
    simp only [hxz, hyx, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have h := LinearCode.mem_dual.1 (hAB hyB) _ hxA
    rw [dotProduct] at h
    rw [← h]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- **The input code** of a logical experiment: the data in the code space of the stabilizer code
with `X`-stabilizers `A` and `Z`-stabilizers `B`, every `X`-check ancilla in `|+⟩` and every
`Z`-check ancilla in `|0⟩`. -/
def stateCodeB (A B : LinearCode F2 V) (hAB : B ≤ A.dual) : StabCode (Qb V S T) :=
  (inputCSSB (S := S) (T := T) A B hAB).toStabCode

end CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

/-- **The determinism criterion for `stateCodeB`**: a `Z`-supported mask is deterministic on
`stateCodeB A B` if its step-`0` data region lies in `B` and the `X`-checks of every round are
orthogonal to the data region of that round. -/
theorem deterministicCheck_of_dReg_B (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    {w : Fin (circT S).numMeas → F2} (hw : ZSupp w) (h0 : dReg w 0 ∈ B)
    (hX : ∀ r a, S.hX r a ⬝ᵥ dReg w r.val = 0) :
    DeterministicCheck (circT S) (stateCodeB (S := S.sh) (T := T) A B hAB) w := by
  rw [DeterministicCheck, ← backPropSympAt_zero, backPropSympAt_eq_region hw, stateCodeB,
    CSSCode.mem_hat_toStabCode]
  refine ⟨by simp [GenPauli.toSymp_ofZ], ?_⟩
  simp only [GenPauli.toSymp_ofZ, Symp.z_mk]
  refine ⟨?_, fun r a => ?_⟩
  · have e : (fun q => region w 0 (dq q)) = dReg w 0 := funext fun q => region_zero_dq w q
    exact e ▸ h0
  · change region w 0 (xa r a) = 0
    rw [region_zero_xa, hX]

/-- The determinism condition `DetCond` for the dual of `B` asks the step-`0` data region to lie
in `B`. -/
theorem DetCond.mem_B {B : LinearCode F2 V} {w : Fin (circT S).numMeas → F2}
    (h : DetCond B.dual w) : dReg w 0 ∈ B := by
  have h2 := h.2.1
  rwa [LinearCode.dual_dual] at h2

theorem detCond_dual_of_mem {B : LinearCode F2 V} {w : Fin (circT S).numMeas → F2}
    (hw : ZSupp w) (h0 : dReg w 0 ∈ B) (hX : ∀ r a, S.hX r a ⬝ᵥ dReg w r.val = 0) :
    DetCond B.dual w :=
  ⟨hw, by rwa [LinearCode.dual_dual], hX⟩

variable {O : Type} [Fintype O]

theorem detectorsTM_isDeterministic_B (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2)) :
    (detectorsTM S E W).IsDeterministic (stateCodeB (S := S.sh) (T := T) A B hAB) := by
  intro d
  change DeterministicCheck (circT S) _ (detRowE E d)
  unfold detRowE
  split_ifs with hd
  · exact deterministicCheck_of_dReg_B A B hAB zSupp_zero (by rw [dReg_zero]; exact B.zero_mem)
      (fun r a => by rw [dReg_zero]; exact dotProduct_zero _)
  · obtain ⟨h1, h2, h3⟩ := hdet d hd
    exact deterministicCheck_of_dReg_B A B hAB h1 (DetCond.mem_B ⟨h1, h2, h3⟩) h3

/-- **Circuit-level threshold for the joint law of several observables, on every logical input.**
The detectors outside `E` are deterministic on `stateCodeB A B`; the observables are any
masks of measurements. For every input state of `stateCodeB A B` the decoded noisy law of the
observables is close to their noiseless law. -/
theorem tvR_decoded_tv_le [DecidableEq O] (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) {cX cZ : ℕ}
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
          statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) wt)
            (liftIdeal (cleanObsLaw (circT S) (detectorsTM S E W)
              (Matrix.vecMulVec ψ (star ψ)) d₀)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ D /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) :=
  qicCircuit_decoded_tv_le_random (circT S) measHermitian_circT (detectorsTM S E W)
    (faultModelT S) (stateCodeB (S := S.sh) (T := T) A B hAB)
    (detectorsTM_isDeterministic_B A B hAB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d)) hdec
    (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hdist hD1

end TVExtraction

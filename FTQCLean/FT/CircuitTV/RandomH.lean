/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.HDual
import FTQCLean.FT.CircuitTV.Random

/-!
# Circuit-level thresholds for the Hadamard-dual circuits on arbitrary logical inputs

The Hadamard dual of `stateCodeB A B` is `stateHCodeB A B`: data with `X`-stabilizers `B` and
`Z`-stabilizers `A`, ancillas of the `hZ`-checks in `|+⟩` and of the `hX`-checks in `|0⟩`. The
dual time-varying circuit started in any of its states reproduces the noiseless law of any
observables up to the cluster bound, with only the detectors deterministic.

## Main results

* `CSSExtraction.mem_stateHCodeB_hat`: `stateHCodeB` is the Hadamard dual of `stateCodeB`.
* `TVExtraction.tvRH_decoded_tv_le`: **the threshold bound for the dual circuit on every input
  state of `stateHCodeB A B`**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction Symp

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-- The Hadamard dual of `inputCSSB A B`: `X`- and `Z`-stabilizers swapped. -/
def inputHCSSB (A B : LinearCode F2 V) (hAB : B ≤ A.dual) : CSSCode (Qb V S T) where
  C_X := inputCZ B
  C_Z := inputCX A
  orth := (inputCSSB (S := S) (T := T) A B hAB).C_Z_le_C_X_dual

/-- **The dual input code**: the data in the code space of the stabilizer code with
`X`-stabilizers `B` and `Z`-stabilizers `A`, every ancilla of an `hZ`-check in `|+⟩` and every
ancilla of an `hX`-check in `|0⟩`. -/
def stateHCodeB (A B : LinearCode F2 V) (hAB : B ≤ A.dual) : StabCode (Qb V S T) :=
  (inputHCSSB (S := S) (T := T) A B hAB).toStabCode

omit [DecidableEq V] in
theorem mem_stateHCodeB_hat (A B : LinearCode F2 V) (hAB : B ≤ A.dual) (v : Symp (Qb V S T) F2) :
    v ∈ (stateHCodeB (S := S) (T := T) A B hAB).hat ↔
      hswap v ∈ (stateCodeB (S := S) (T := T) A B hAB).hat := by
  rw [stateHCodeB, stateCodeB, CSSCode.mem_hat_toStabCode, CSSCode.mem_hat_toStabCode, x_hswap,
    z_hswap]
  exact and_comm

end CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O]

/-- **Circuit-level threshold for the Hadamard-dual circuit on every logical input.** Under the
hypotheses of `tvR_decoded_tv_le`, for every input state of `stateHCodeB A B` the decoded noisy
law of the observables of the dual circuit is close to their noiseless law. -/
theorem tvRH_decoded_tv_le [DecidableEq O] (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) {cX cZ : ℕ}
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
          statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) wt)
            (liftIdeal (cleanObsLaw (circHT S) (detectorsHTM S E W)
              (Matrix.vecMulVec ψ (star ψ)) d₀)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ D /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) := by
  have hdem := dem_circHT (S := S) E W
  refine qicCircuit_decoded_tv_le_random (circHT S) measHermitian_circHT (detectorsHTM S E W)
    (faultModelHT S) (stateHCodeB (S := S.sh) (T := T) A B hAB)
    (fun k => (deterministicCheck_hc _ isZInstr_circT (mem_stateHCodeB_hat A B hAB) _).2
      (detectorsTM_isDeterministic_B A B hAB E W hdet k))
    (fun k => (isCommutingCheck_hc _ isZInstr_circT _).2
      (isCommutingCheck_of_zSupp (zSupp_detRowE E k)))
    hdec ?_ (one_le_memDelta _ _ _) ?_ hD1
  · rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ
  · rw [hdem]; exact hdist

end TVExtraction

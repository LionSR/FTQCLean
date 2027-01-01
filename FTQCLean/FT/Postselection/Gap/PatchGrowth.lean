/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.Gap.MagicState

/-!
# Growing an injected state and accepting it by the gap

A state is injected into a rectangular patch of the surface code with `m + 1` rows and `k + 1`
columns, and the patch is grown in one direction to the distance `d = m + 1`: the new data qubits
are prepared in `|0⟩` (basis `b = Z`) or `|+⟩` (`b = X`), and the checks of the large patch are
measured by Fowler's circuit for `T + 1` rounds with depolarizing noise of rate `p < 1/980` on every
operation. The first round is the growth step. A run is rejected if the gap is at most
`g d log (1 / (980 p))`, and then the logical operator of the basis `b` is measured.

Let the input be within trace distance `ε` of the ideal injected state with the ideal new qubits.
With the bounds `F` for the accepted failures and `R` for the rejected runs of
`FT/Postselection/Gap/FowlerCircuit.lean`:

* a run is accepted with probability at least `1 - R - ε` (`FowlerCircuit.eightStep_abortProb_le`);
* given acceptance, the law of the logical operator is within `(ε + F) / (1 - R - ε)` of its law in
  the **injected** state (`FowlerCircuit.eightStep_tvDist_grown_le`).

So the output error is the injection error plus a term with the exponent `(1 + g) d`. For `g < 1`
and a number of rounds that is polynomial in `d`, the bound for the probability of acceptance tends
to `1 - ε` as `d` grows.

## What is not proved

* The circuit that injects the state into the small patch is not modelled. Its error is `ε`.
* Growth in one direction only, and the readout of the operator of the basis `b` in which the new
  qubits are prepared. The checks of the other basis have random outcomes on the new qubits. The
  protection of the other logical operator is limited by the `k + 1` columns of the small patch, and
  nothing is claimed about it.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT
open scoped ComplexOrder

namespace FowlerCircuit

variable {m T k : ℕ} {b : CheckBasis}

/-- The data qubits outside the first `k + 1` columns, by their roles. -/
def IsNew (k : ℕ) : Qubit m T → Prop
  | .h _ Y => k < Y.val
  | .v _ Y => k ≤ Y.val
  | _ => False

instance (k : ℕ) : DecidablePred (IsNew k : Qubit m T → Prop) := fun q => by
  cases q <;> unfold IsNew <;> infer_instance

/-- The part of a set of qubits in the first `k + 1` columns. -/
def oldPart (k : ℕ) (r : Qubit m T → F2) (q : Qubit m T) : F2 := if IsNew k q then 0 else r q

/-- **An injected state with new qubits** `ψ`: a unit vector that is fixed by the checks of the
basis `b` of the patch with `k + 1` columns. The new data qubits are in `|0⟩` or `|+⟩`, the
eigenstate of the basis `b`, and the ancillas in `|0⟩`. The logical qubit of the small patch is in
an arbitrary state, for example a magic state. -/
structure IsInjected (b : CheckBasis) (m T k : ℕ) (ψ : (Qubit m T → F2) → ℂ) : Prop where
  /-- The state is normalized. -/
  norm : star ψ ⬝ᵥ ψ = 1
  /-- The checks of the small patch fix the state. -/
  check : ∀ (i : Fin m) (Y : Fin (m + 1)), Y.val ≤ k →
    Pauli.toMatrix (startOp b (oldPart k (checkSupport i Y))) *ᵥ ψ = ψ
  /-- The new data qubits are in the state `|0⟩` or `|+⟩`. -/
  new : ∀ q : Qubit m T, IsNew k q → Pauli.toMatrix (startOp b (Pi.single q 1)) *ᵥ ψ = ψ
  /-- The ancillas of the checks are in `|0⟩`. -/
  ancilla : ∀ r i Y, Pauli.toMatrix (startOp b (Pi.single (Qubit.za r i Y) 1)) *ᵥ ψ = ψ

/-- On the new qubits every operator of the basis `b` acts trivially. -/
theorem IsInjected.toMatrix_startOp {ψ : (Qubit m T → F2) → ℂ} (h : IsInjected b m T k ψ)
    (r : Qubit m T → F2) : Pauli.toMatrix (startOp b r) *ᵥ ψ =
      Pauli.toMatrix (startOp b (oldPart k r)) *ᵥ ψ := by
  classical
  have hsplit : r = oldPart k r +
      ∑ q : Qubit m T, if IsNew k q ∧ r q ≠ 0 then Pi.single q 1 else 0 := by
    funext q
    rw [Pi.add_apply, Finset.sum_apply, sum_eq_single q]
    · by_cases h1 : IsNew k q <;> rcases F2.eq_zero_or_eq_one (r q) with h2 | h2 <;>
        simp [oldPart, h1, h2]
    · intro q' _ hq
      split_ifs
      · exact Pi.single_eq_of_ne (Ne.symm hq) _
      · rfl
    · simp
  have hnew : Pauli.toMatrix (startOp b
      (∑ q : Qubit m T, if IsNew k q ∧ r q ≠ 0 then Pi.single q 1 else 0)) *ᵥ ψ = ψ := by
    refine sum_induction _ (fun r => Pauli.toMatrix (startOp b r) *ᵥ ψ = ψ) ?_ ?_ fun q _ => ?_
    · intro r r' h1 h2
      rw [startOp_add, map_mul, ← mulVec_mulVec, h2, h1]
    · rw [startOp_zero, map_one, one_mulVec]
    · split_ifs with hq
      · exact h.new q hq.1
      · rw [startOp_zero, map_one, one_mulVec]
  conv_lhs => rw [hsplit, startOp_add, map_mul, ← mulVec_mulVec, hnew]

/-- **The growth step keeps the state encoded**: an injected state with new qubits is fixed by all
checks of the basis `b` of the large patch. -/
theorem IsInjected.isEncoded {ψ : (Qubit m T → F2) → ℂ} (h : IsInjected b m T k ψ) :
    IsEncoded b m T ψ where
  norm := h.norm
  ancilla := h.ancilla
  check i Y := by
    rw [h.toMatrix_startOp]
    by_cases hY : Y.val ≤ k
    · exact h.check i Y hY
    · have h0 : oldPart k (checkSupport i Y : Qubit m T → F2) = 0 := by
        funext q
        cases q with
        | h X Y' =>
          simp only [oldPart, IsNew, checkSupport, Pi.zero_apply, Fin.ext_iff]
          split_ifs <;> first | rfl | omega
        | v i' Y' =>
          simp only [oldPart, IsNew, checkSupport, Pi.zero_apply, Fin.ext_iff]
          split_ifs <;> first | rfl | omega
        | _ => simp [oldPart, checkSupport]
      rw [h0, startOp_zero, map_one, one_mulVec]

/-- **The logical operator of the large patch measures the logical operator of the small patch**:
the noiseless law of the experiment is the Born law of the logical operator of the injected state.
-/ theorem IsInjected.logicalLaw_eq {ψ : (Qubit m T → F2) → ℂ} (h : IsInjected b m T k ψ)
    (o : Fin 1 → F2) :
    logicalLaw b m T ψ o = (1 + (-1) ^ (o 0).val *
      (star ψ ⬝ᵥ (Pauli.toMatrix (startOp b (oldPart k obsParity)) *ᵥ ψ)).re) / 2 := by
  rw [h.isEncoded.logicalLaw_eq, h.toMatrix_startOp]

/-- **Almost every run is accepted.** For an input `σ` within trace distance `ε` of an encoded
state, the matching decoder that rejects if the gap is at most `g d log (1 / (980 p))` rejects a run
with probability at most `5 (T + 2) d ρ ^ ((1 - g) d) / (1 - ρ) + ε`, with `d = m + 1` and
`ρ = √(980 p)`. -/
theorem eightStep_abortProb_le {p g : ℝ} (hg : 0 ≤ g) (hp : 0 < p) (hp0 : p < 1 / 980)
    (hm : 1 ≤ m) {dec : Decoder (problem b m T)} (hdec : IsMatchingDecoder p p dec)
    {ψ : (Qubit m T → F2) → ℂ} (hψ : IsEncoded b m T ψ)
    {σ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    {ε : ℝ} (hε : traceDistance σ (vecMulVec ψ (star ψ)) ≤ ε) :
    abortProb (mixedPostselectedLaw (circuit b m T).flat (detectors b m T)
        (circuit b m T).faultModel dec
        ((problem b m T).SmallGap ((matchingGraph b m T).linkCost (lineRate b m p p))
          (gapThreshold 980 m p g)) 0 σ ((circuit b m T).depolWeight (strength p p))) ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ ((1 - g) * (m + 1)) / (1 - √(p * 980)) + ε := by
  set rej := (problem b m T).SmallGap ((matchingGraph b m T).linkCost (lineRate b m p p))
    (gapThreshold 980 m p g)
  set w := (circuit b m T).depolWeight (strength p p)
  have hw : IsLocalStochastic w _ := (circuit b m T).isLocalStochastic_depolWeight
    (strength_nonneg hp.le hp.le) fun n => by unfold strength; split_ifs <;> linarith
  have hρ : (vecMulVec ψ (star ψ)).PosSemidef := posSemidef_vecMulVec_self_star ψ
  have hρ1 : (vecMulVec ψ (star ψ)).trace = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, hψ.norm]
  have habort := abortProb_mixedPostselectedLaw (circuit b m T).flat (detectors b m T)
    (circuit b m T).faultModel rej (vecMulVec ψ (star ψ)) 0 hdec.1 hψ.cleanDetObsProb_eq_zero
    hψ.isProbDist_logicalLaw w
  have hrej := habort.trans_le (eightStep_rejected_le hg hp hp0 hm)
  have hdist : ∀ ρ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      IsProbDist (mixedPostselectedLaw (circuit b m T).flat (detectors b m T)
        (circuit b m T).faultModel dec rej 0 ρ w) := by
    intro ρ h1 h2
    refine isProbDist_mixedLaw hw.nonneg hw.sum_eq_one fun E => ⟨fun y => ?_, ?_⟩
    · exact Circuit.outcomeProb_nonneg _ _ _ h1 y
    · refine (sum_outcomeProb_eq_trace StabGate.ev _
        (FlatCircuit.toNoisyQICCircuit_forall_isTP _ (circuit b m T).measHermitian_flat _ _) _
        ρ).trans ?_
      rw [h2, Complex.one_re]
  have htv := (tvDist_mixedPostselectedLaw_le_traceDistance _ (circuit b m T).measHermitian_flat
    (detectors b m T) (circuit b m T).faultModel dec rej 0 hσ.isHermitian hρ.isHermitian
    (hσ1.trans hρ1.symm) hw.nonneg hw.sum_eq_one).trans hε
  have h := abs_sum_sub_le_statDist ((hdist σ hσ hσ1).sum_eq_one.trans
    (hdist _ hρ hρ1).sum_eq_one.symm) ({none} : Finset (Option (Fin 1 → F2)))
  simp only [sum_singleton] at h
  have h1 := (abs_le.1 (h.trans htv)).2
  unfold abortProb at hrej ⊢
  linarith

/-- **An injected state that is grown and accepted by the gap** (circuit-level noise, the printed
circuit). Let `ψ` be an injected state in the patch with `k + 1` columns together with the new
qubits of the patch of distance `d = m + 1`, let the input `σ` be within trace distance `ε` of `ψ`,
and let `p < 1/980`. With `F` and `R` as in `eightStep_tvDist_accepted_le` and `R + ε < 1`, the law
of the decoded logical operator of the basis `b`, given that the run is accepted, is within
`(ε + F) / (1 - R - ε)` of the Born law of the logical operator of the small patch in `ψ`. -/
theorem eightStep_tvDist_grown_le {p g : ℝ} (hg : 0 ≤ g) (hp : 0 < p) (hp0 : p < 1 / 980)
    (hm : 1 ≤ m) {dec : Decoder (problem b m T)} (hdec : IsMatchingDecoder p p dec)
    {ψ : (Qubit m T → F2) → ℂ} (hψ : IsInjected b m T k ψ)
    {σ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    {ε F R : ℝ} (hε : traceDistance σ (vecMulVec ψ (star ψ)) ≤ ε)
    (hF : 5 * (T + 2) * (m + 1) * √(p * 980) ^ ((1 + g) * (m + 1)) / (1 - √(p * 980)) ≤ F)
    (hR : 5 * (T + 2) * (m + 1) * √(p * 980) ^ ((1 - g) * (m + 1)) / (1 - √(p * 980)) ≤ R)
    (hRε : R + ε < 1) :
    tvDist (acceptedLaw (mixedPostselectedLaw (circuit b m T).flat (detectors b m T)
        (circuit b m T).faultModel dec
        ((problem b m T).SmallGap ((matchingGraph b m T).linkCost (lineRate b m p p))
          (gapThreshold 980 m p g)) 0 σ ((circuit b m T).depolWeight (strength p p))))
      (fun o => (1 + (-1) ^ (o 0).val *
        (star ψ ⬝ᵥ (Pauli.toMatrix (startOp b (oldPart k obsParity)) *ᵥ ψ)).re) / 2) ≤
      (ε + F) / (1 - R - ε) := by
  have h := eightStep_tvDist_accepted_le hg hp hp0 hm hdec hψ.isEncoded hσ hσ1 hε hF hR hRε
  rwa [show logicalLaw b m T ψ = _ from funext hψ.logicalLaw_eq] at h

end FowlerCircuit

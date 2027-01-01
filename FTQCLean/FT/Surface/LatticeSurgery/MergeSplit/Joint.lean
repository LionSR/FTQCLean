/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.OtherSector

/-!
# The outcome of a joint measurement together with the preserved operator

Merge and split of two patches as in `State.lean`, in **one experiment**: the joint law of the
outcome of the joint measurement and of the logical operator that the measurement preserves. For
`Z ⊗ Z` lattice surgery these are the outcome `Z ⊗ Z` and the operator `X ⊗ X` after the split.

The circuit is that of the preserved basis `b`. The outcome is read from the first round of the seam
checks of the other basis `a`, corrected with the later rounds (`OtherSector.lean`), and the
preserved operator from the final data measurement (`Dual.lean`). The two sectors are decoded
separately. No independence of the errors of the two sectors is assumed.

* `tvDist_jointLaw_le`: for every state `ψ` of the two patches and `p < 1/4900`, the joint law is
  within the sum of the failure probabilities of the two sectors of the ideal joint law.
* `idealJointLaw_eq`: the ideal joint law is the Born law of the two commuting operators
  `S = L₁ L₂` (basis `a`) and `P = L₁' L₂'` (basis `b`) in `ψ`:
  `(1 ± ⟨P⟩ ± ⟨S⟩ ± ⟨P S⟩) / 4`. So the preserved operator has the right law **given the outcome**.

With `tvDist_surgeryLaw_le`, both the values of `L₁` and `L₂` and the value of `P` have the right
joint law with the outcome.

## What is not proved

The product of `P` and `L₁` (a logical `Y`-type operator) is not measured in either experiment, so
there is no bound for the trace distance of the logical state after the measurement. For this one
needs a circuit without the final data measurement.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

/-! ### Products of parities -/

namespace FlatCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Sums of commuting checks are commuting checks, and their operators multiply. -/
theorem backPropPauli_add (c : FlatCircuit Q) (hc : MeasHermitian c) :
    ∀ w w' : Fin (numMeas c) → F2, IsCommutingCheck c w → IsCommutingCheck c w' →
      IsCommutingCheck c (w + w') ∧
        backPropPauli c (w + w') = backPropPauli c w * backPropPauli c w' := by
  induction c with
  | nil => exact fun w w' _ _ => ⟨trivial, (one_mul _).symm⟩
  | cons instr c ih =>
    cases instr with
    | gate g =>
      intro w w' h h'
      obtain ⟨h1, h2⟩ := ih hc w w' h h'
      refine ⟨h1, ?_⟩
      exact (congrArg (fun P => g.toPauliAut⁻¹ P) h2).trans (map_mul _ _ _)
    | mpp P =>
      intro w w' h h'
      obtain ⟨h1, h2⟩ := ih hc.2 (fun i => w i.succ) (fun i => w' i.succ) h.2 h'.2
      refine ⟨⟨?_, h1⟩, ?_⟩
      · have h3 : backPropSymp c (fun i => (w + w') i.succ) =
            backPropSymp c (fun i => w i.succ) + backPropSymp c fun i => w' i.succ :=
          backPropSymp_add c (fun i => w i.succ) fun i => w' i.succ
        rw [h3, map_add, LinearMap.add_apply, h.1, h'.1, add_zero]
      · let z : Fin (numMeas (CircuitInstr.mpp P :: c)) := (0 : Fin (numMeas c + 1))
        set A := backPropPauli c fun i => w i.succ
        set A' := backPropPauli c fun i => w' i.succ
        have hPP : P * P = 1 := GenPauli.isHermitian_iff_mul_self.1 hc.1
        have hA : A * P = P * A := Pauli.commute_iff.2 (by rw [toSymp_backPropPauli]; exact h.1)
        change (if w z + w' z = 1 then P else 1) * backPropPauli c _ =
          ((if w z = 1 then P else 1) * A) * ((if w' z = 1 then P else 1) * A')
        refine (congrArg (fun X => (if w z + w' z = 1 then P else 1) * X) h2).trans ?_
        have h11 : (1 : F2) + 1 = 0 := rfl
        have h01 : ¬ ((0 : F2) = 1) := by decide
        rcases F2.eq_zero_or_eq_one (w z) with x | x <;>
          rcases F2.eq_zero_or_eq_one (w' z) with y | y <;>
          simp only [x, y, add_zero, zero_add, h11, h01, ite_true, ite_false, one_mul]
        · rw [← mul_assoc, ← mul_assoc, hA]
        · rw [mul_assoc]
        · rw [mul_assoc, ← mul_assoc A P A', hA, mul_assoc P A A', ← mul_assoc P P, hPP, one_mul]

end FlatCircuit

/-! ### Decoding the observables -/

namespace ComposableFT

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- The observables of the noisy circuit, plus a correction `corr` that is computed from the
detectors. -/
def correctedReadout (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (corr : (D → F2) → O → F2) (f : Λ.Mech → F2) :
    (FlatCircuit.toNoisyQICCircuit c Λ f).Index → O → F2 :=
  (fun x : (D → F2) × (O → F2) => x.2 + corr x.1) ∘ FlatCircuit.noisyDetObsReadout c δ Λ f

/-- **The law of corrected observables**: the values of the observables plus a correction `corr`
that is computed from the detectors, averaged over the law `w` of the fault path. -/
noncomputable def correctedLaw (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (corr : (D → F2) → O → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ) (w : Finset Λ.Mech → ℝ)
    (o : O → F2) : ℝ :=
  ∑ E, w E * (FlatCircuit.toNoisyQICCircuit c Λ (F2.indicator E)).outcomeProb StabGate.ev
    (correctedReadout c δ Λ corr (F2.indicator E)) ρ o

/-- **Corrected observables have their noiseless law** up to the probability that the correction is
wrong, if the detectors are deterministic without noise. -/
theorem tvDist_correctedLaw_le (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (corr : (D → F2) → O → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (hz : ∀ d o, d ≠ 0 → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ)) {w : Finset Λ.Mech → ℝ} (hw0 : ∀ E, 0 ≤ w E)
    (hw1 : ∑ E, w E = 1) :
    tvDist (correctedLaw c δ Λ corr ρ w) (cleanObsLaw c δ ρ) ≤
      eventProb w fun E => corr ((dem c δ Λ).H *ᵥ F2.indicator E) ≠
        (dem c δ Λ).L *ᵥ F2.indicator E := by
  classical
  have hlaw : ∀ (f : Λ.Mech → F2) o, (FlatCircuit.toNoisyQICCircuit c Λ f).outcomeProb StabGate.ev
      (correctedReadout c δ Λ corr f) ρ o =
      cleanObsLaw c δ ρ (o + (corr ((dem c δ Λ).H *ᵥ f) + (dem c δ Λ).L *ᵥ f)) := by
    intro f o
    rw [correctedReadout, outcomeProb_comp_eq_fiberWeight]
    unfold fiberWeight
    rw [sum_filter, Fintype.sum_prod_type, sum_eq_single ((dem c δ Λ).H *ᵥ f)]
    · rw [sum_eq_single (o + corr ((dem c δ Λ).H *ᵥ f))]
      · rw [ite_eq_left (F2.vec_add_add_cancel _ _), FlatCircuit.noisyDetObs_outcomeProb_eq,
          F2.vec_add_self, add_assoc, cleanObsLaw_apply hz]
      · intro o' _ hne
        refine ite_eq_right fun h => hne ?_
        rw [← h, F2.vec_add_add_cancel]
      · exact fun h => absurd (mem_univ _) h
    · intro d _ hd
      refine sum_eq_zero fun o' _ => ?_
      rw [FlatCircuit.noisyDetObs_outcomeProb_eq, hz _ _ fun h => hd ?_, ite_self]
      rw [← F2.vec_add_add_cancel d ((dem c δ Λ).H *ᵥ f), h, zero_add]
    · exact fun h => absurd (mem_univ _) h
  have hshift : ∀ v : O → F2, IsProbDist fun o => cleanObsLaw c δ ρ (o + v) := fun v =>
    ⟨fun o => hπ.nonneg _, (Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ => rfl).trans
      hπ.sum_eq_one⟩
  rw [← sum_filter_eq_eventProb]
  refine tvDist_mixture_le_pred hw0 hw1
    (μ := fun E o => (FlatCircuit.toNoisyQICCircuit c Λ (F2.indicator E)).outcomeProb StabGate.ev
      (correctedReadout c δ Λ corr (F2.indicator E)) ρ o)
    (fun E => ?_) hπ _ fun E hE => ?_
  · simp only [hlaw]
    exact hshift _
  · funext o
    rw [hlaw, not_not.1 hE, F2.vec_add_self, add_zero]

end ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

/-! ### The experiment -/

/-- **The detectors of both sectors** in the circuit of the preserved basis `b`, and two
observables: the preserved logical operator (`0`), and the outcome of the joint measurement
(`1`). -/
noncomputable def jointDetectors (b : CheckBasis) (m T : ℕ) (hk : k < m) :
    DetectorData (circuit b m T).flat (PairDet m T k ⊕ EarlyDet m T k) (Fin 2) where
  det := Sum.elim (pairDetectors b m T hk).det (mergeDetectors b m T k).det
  obs := ![(pairDetectors b m T hk).obs 0, (mergeDetectors b m T k).obs 0]

/-- The correction of the two observables, by separate decoders for the two sectors. -/
noncomputable def jointCorr {hk : k < m} (dec : Decoder (pairProblem b m T hk))
    (dec' : Decoder (mergeProblem b m T k)) (s : PairDet m T k ⊕ EarlyDet m T k → F2) :
    Fin 2 → F2 :=
  ![((pairProblem b m T hk).L *ᵥ dec.decode fun d => s (.inl d)) 0,
    ((mergeProblem b m T k).L *ᵥ dec'.decode fun d => s (.inr d)) 0]

/-- The joint law of the decoded value of the preserved operator and of the decoded outcome, by the
Born rule for the noisy circuit. -/
noncomputable def jointLaw (p : ℝ) {hk : k < m} (dec : Decoder (pairProblem b m T hk))
    (dec' : Decoder (mergeProblem b m T k)) (ρ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ) :
    (Fin 2 → F2) → ℝ :=
  correctedLaw (circuit b m T).flat (jointDetectors b m T hk) (circuit b m T).faultModel
    (jointCorr dec dec') ρ ((circuit b m T).depolWeight (strength p p))

/-- The joint law without noise. -/
noncomputable def idealJointLaw (b : CheckBasis) (m T : ℕ) (hk : k < m)
    (ψ : (Qubit m T → F2) → ℂ) : (Fin 2 → F2) → ℝ :=
  cleanObsLaw (circuit b m T).flat (jointDetectors b m T hk) (vecMulVec ψ (star ψ))

/-- A parity of ancilla outcomes of the other basis is a commuting check, and it measures its region
at the start. -/
theorem otherMask_spec {S : Set (ℤ × ℤ × ℤ)} {u : Qubit m T → F2}
    (h : (circuit b m T).IsRegion (frame b.other) (fun q => u (q.role b.other))
      (fun n q => potential b.other (vertexFun S) n (q.role b.other))) :
    FlatCircuit.IsCommutingCheck (circuit b m T).flat
        (FlatCircuit.parityMask (fun q => u (q.role b.other)) (circuit b m T).flat) ∧
      FlatCircuit.backPropPauli (circuit b m T).flat
        (FlatCircuit.parityMask (fun q => u (q.role b.other)) (circuit b m T).flat) =
          startOp b.other (startParity b.other m T S) :=
  have h1 := h.hasRegion_tail (Nat.zero_le _)
  ⟨h1.comm, h1.backProp⟩

theorem earlyDet_spec (d : EarlyDet m T k) :
    FlatCircuit.IsCommutingCheck (circuit b m T).flat ((mergeDetectors b m T k).det d) ∧
      FlatCircuit.backPropPauli (circuit b m T).flat ((mergeDetectors b m T k).det d) =
        startOp b.other (startParity b.other m T {detPos d.val}) := by
  refine otherMask_spec (S := {detPos d.val}) (u := detParity d.val) ?_
  have h := isRegion_earlyDet (b := b) d
  unfold vertexFun
  convert h using 6

theorem outcome_spec (hk : k < m) :
    FlatCircuit.IsCommutingCheck (circuit b m T).flat ((mergeDetectors b m T k).obs 0) ∧
      FlatCircuit.backPropPauli (circuit b m T).flat ((mergeDetectors b m T k).obs 0) =
        startOp b.other (startParity b.other m T (seamStart k)) := by
  refine otherMask_spec (S := seamStart k) (u := outcomeParity k) ?_
  have h := isRegion_outcome (b := b) (T := T) hk
  unfold vertexFun
  convert h using 6

theorem preserved_spec :
    FlatCircuit.IsCommutingCheck (circuit b m T).flat ((detectors b m T).obs 0) ∧
      FlatCircuit.backPropPauli (circuit b m T).flat ((detectors b m T).obs 0) =
        startOp b obsParity := by
  have h1 := regionMask_spec (b := b) (m := m) (T := T) (f := vertexFun boundaryA) (a := 1)
    (a' := 0) (fun t Y => ite_eq_left rfl) fun t Y => ite_eq_right fun h => by
      have h : (m : ℤ) + 1 = 0 := h
      omega
  have h2 : (detectors b m T).obs 0 = regionMask b m T (vertexFun boundaryA) :=
    obs_eq_regionMask (b := b) (T := T) (k := 0) 0
  rw [h2]
  exact ⟨h1.1, h1.2.trans (congrArg (startOp b) startParity_near)⟩

variable {ψ : (Qubit m T → F2) → ℂ}

theorem cleanDetObsProb_joint_eq_zero (hk : k < m) (h : IsPreservedInput b m T k ψ)
    (h' : IsSurgeryInput b.other m T k ψ) (d : PairDet m T k ⊕ EarlyDet m T k → F2)
    (o : Fin 2 → F2) (hd : d ≠ 0) :
    FlatCircuit.cleanDetObsProb (circuit b m T).flat (jointDetectors b m T hk)
      (vecMulVec ψ (star ψ)) (d, o) = 0 := by
  refine FlatCircuit.cleanDetObsProb_eq_zero_of_fixed (circuit b m T).measHermitian_flat _
    (fun d => ?_) (fun d => ?_) d o hd
  · rcases d with d | d
    · exact (pairDet_spec hk d).1
    · exact (earlyDet_spec d).1
  · rcases d with d | d
    · change Pauli.toMatrix (FlatCircuit.backPropPauli _ ((pairDetectors b m T hk).det d)) *ᵥ ψ = ψ
      rw [(pairDet_spec hk d).2]
      exact h.fixes_det hk d
    · change Pauli.toMatrix (FlatCircuit.backPropPauli _ ((mergeDetectors b m T k).det d)) *ᵥ ψ = ψ
      rw [(earlyDet_spec d).2]
      exact h'.fixes_det d.val fun h1 => d.property.2 ⟨h1.2, h1.1⟩

theorem isProbDist_idealJointLaw (hk : k < m) (h : IsPreservedInput b m T k ψ)
    (_h' : IsSurgeryInput b.other m T k ψ) : IsProbDist (idealJointLaw b m T hk ψ) :=
  isProbDist_cleanObsLaw _ (circuit b m T).measHermitian_flat _ h.norm

/-- **The outcome and the preserved operator of a joint measurement by merge and split, in one
experiment** (circuit-level noise). Two patches of distances `k + 1` and `m - k` are merged for
`T + 1` rounds and split, and every operation fails with probability `p < 1/4900`. For every state
of the two patches, the joint law of the decoded preserved operator and of the decoded outcome is
within

* `4 (T + 2) (m + 1) ρ' ^ (m + 1) / (1 - ρ')`, `ρ' = √(4900 p)`, for the preserved operator, plus
* `5 (m + 1) ρ ^ (T + 1) / (1 - ρ)`, `ρ = √(980 p)`, for a time-like failure of the outcome, plus
* `5 (m + 1) ρ ^ min (k + 1) (m - k) / (1 - ρ)`, for a space-like failure of the outcome,

of the ideal joint law, in total variation. -/
theorem tvDist_jointLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 4900) (hk : k < m)
    {dec : Decoder (pairProblem b m T hk)} (hdec : IsPairDecoder p dec)
    {dec' : Decoder (mergeProblem b m T k)} (hdec' : IsMergeDecoder p dec')
    (h : IsPreservedInput b m T k ψ) (h' : IsSurgeryInput b.other m T k ψ) :
    tvDist (jointLaw p dec dec' (vecMulVec ψ (star ψ))) (idealJointLaw b m T hk ψ) ≤
      4 * (T + 2) * (m + 1) * √(p * 4900) ^ (m + 1) / (1 - √(p * 4900)) +
        (5 * (m + 1) * √(p * 980) ^ (T + 1) / (1 - √(p * 980)) +
          5 * (m + 1) * √(p * 980) ^ min (k + 1) (m - k) / (1 - √(p * 980))) := by
  classical
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  refine (tvDist_correctedLaw_le _ _ _ _ _ (cleanDetObsProb_joint_eq_zero hk h h')
    (isProbDist_idealJointLaw hk h h') hw.nonneg hw.sum_eq_one).trans ?_
  have hsplit := eventProb_le_sum hw.nonneg (univ : Finset (Fin 2)) (![
      fun Φ => (pairProblem b m T hk).L *ᵥ (F2.indicator Φ +
        dec.decode ((pairProblem b m T hk).H *ᵥ F2.indicator Φ)) ≠ 0,
      fun Φ => (mergeProblem b m T k).L *ᵥ (F2.indicator Φ +
        dec'.decode ((mergeProblem b m T k).H *ᵥ F2.indicator Φ)) ≠ 0])
    (R := fun Φ => jointCorr dec dec' ((dem (circuit b m T).flat (jointDetectors b m T hk)
        (circuit b m T).faultModel).H *ᵥ F2.indicator Φ) ≠
      (dem (circuit b m T).flat (jointDetectors b m T hk)
        (circuit b m T).faultModel).L *ᵥ F2.indicator Φ)
    (b := ![preservedFail p dec, mergeOutcomeFail p dec']) (fun Φ hΦ => by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hΦ
      refine ⟨j, mem_univ _, ?_⟩
      have hadd : ∀ {x y : F2}, x ≠ y → y + x ≠ 0 := by decide
      fin_cases j
      · intro h0
        refine hadd hj ?_
        have h1 := congrFun h0 0
        rw [mulVec_add] at h1
        exact h1
      · intro h0
        refine hadd hj ?_
        have h1 := congrFun h0 0
        rw [mulVec_add] at h1
        exact h1) (fun j _ => by fin_cases j <;> exact le_rfl)
  rw [Fin.sum_univ_two] at hsplit
  exact hsplit.trans (add_le_add (preservedFail_le hp hp0 hk hdec)
    (mergeOutcomeFail_le hp (by linarith) hk hdec'))

/-! ### The ideal joint law -/

/-- **The joint Born law** of the preserved operator `P`, the product of the logical operators of
the basis `b` of the two patches, and of the measured operator `S`, the product of the logical
operators of the other basis, in the state `ψ`. -/
noncomputable def bornLaw (b : CheckBasis) (ψ : (Qubit m T → F2) → ℂ) (x y : F2) : ℝ :=
  (1 + (-1) ^ x.val * expect b ψ obsParity +
    (-1) ^ y.val * expect b.other ψ (obsParity + farParity) +
      (-1) ^ (x + y).val * (star ψ ⬝ᵥ (Pauli.toMatrix (startOp b obsParity) *ᵥ
        (Pauli.toMatrix (startOp b.other (obsParity + farParity)) *ᵥ ψ))).re) / 4

/-- **Without noise the outcome and the preserved operator have the joint Born law** of the two
operators in the input state. -/
theorem idealJointLaw_eq (hk : k < m) (h : IsPreservedInput b m T k ψ)
    (h' : IsSurgeryInput b.other m T k ψ) (o : Fin 2 → F2) :
    idealJointLaw b m T hk ψ o = bornLaw b ψ (o 0) (o 1) := by
  classical
  have hP := preserved_spec (b := b) (m := m) (T := T)
  have hS := outcome_spec (b := b) (T := T) hk
  have hPS := FlatCircuit.backPropPauli_add (circuit b m T).flat (circuit b m T).measHermitian_flat
    _ _ hP.1 hS.1
  -- the measured operator on the input
  have hact : Pauli.toMatrix (startOp b.other (startParity b.other m T (seamStart k))) *ᵥ ψ =
      Pauli.toMatrix (startOp b.other (obsParity + farParity)) *ᵥ ψ :=
    Fixes.mulVec_eq (by rw [add_comm]; exact h'.fixes_seam hk)
  set δ := jointDetectors b m T hk with hδ
  have h0 : δ.obs 0 = (detectors b m T).obs 0 := rfl
  have h1 : δ.obs 1 = (mergeDetectors b m T k).obs 0 := rfl
  have hrow : ∀ s : Fin 2 → F2, s ᵥ* δ.obs = s 0 • δ.obs 0 + s 1 • δ.obs 1 := by
    intro s
    funext i
    simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcomm : ∀ s : Fin 2 → F2,
      FlatCircuit.IsCommutingCheck (circuit b m T).flat (s ᵥ* δ.obs) := by
    intro s
    rw [hrow, h0, h1]
    rcases F2.eq_zero_or_eq_one (s 0) with x | x <;>
      rcases F2.eq_zero_or_eq_one (s 1) with y | y <;>
      simp only [x, y, zero_smul, one_smul, add_zero, zero_add]
    · exact FlatCircuit.isCommutingCheck_zero _
    · exact hS.1
    · exact hP.1
    · exact hPS.1
  have hborn := FlatCircuit.sum_cleanDetObsProb_eq (circuit b m T).flat
    (circuit b m T).measHermitian_flat δ hcomm (vecMulVec ψ (star ψ)) o
  rw [sum_eq_single 0 (fun d _ hd => cleanDetObsProb_joint_eq_zero hk h h' d o hd)
    (fun h'' => absurd (mem_univ _) h'')] at hborn
  refine Eq.trans ((cleanObsLaw_apply (cleanDetObsProb_joint_eq_zero hk h h') o).trans hborn) ?_
  have htr : ∀ A : Pauli (Qubit m T), (Pauli.toMatrix A * vecMulVec ψ (star ψ)).trace =
      star ψ ⬝ᵥ (Pauli.toMatrix A *ᵥ ψ) := fun A => by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have e00 : (Pauli.toMatrix (FlatCircuit.backPropPauli (circuit b m T).flat
      (![0, 0] ᵥ* δ.obs)) * vecMulVec ψ (star ψ)).trace = 1 := by
    rw [hrow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
    rw [FlatCircuit.backPropPauli_zero, htr, map_one, one_mulVec, h.norm]
  have e10 : (Pauli.toMatrix (FlatCircuit.backPropPauli (circuit b m T).flat
      (![1, 0] ᵥ* δ.obs)) * vecMulVec ψ (star ψ)).trace =
        star ψ ⬝ᵥ (Pauli.toMatrix (startOp b obsParity) *ᵥ ψ) := by
    rw [hrow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul, add_zero]
    rw [h0, hP.2, htr]
  have e01 : (Pauli.toMatrix (FlatCircuit.backPropPauli (circuit b m T).flat
      (![0, 1] ᵥ* δ.obs)) * vecMulVec ψ (star ψ)).trace =
        star ψ ⬝ᵥ (Pauli.toMatrix (startOp b.other (obsParity + farParity)) *ᵥ ψ) := by
    rw [hrow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul, zero_add]
    rw [h1, hS.2, htr, hact]
  have e11 : (Pauli.toMatrix (FlatCircuit.backPropPauli (circuit b m T).flat
      (![1, 1] ᵥ* δ.obs)) * vecMulVec ψ (star ψ)).trace =
        star ψ ⬝ᵥ (Pauli.toMatrix (startOp b obsParity) *ᵥ
          (Pauli.toMatrix (startOp b.other (obsParity + farParity)) *ᵥ ψ)) := by
    rw [hrow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    rw [h0, h1, hPS.2, hP.2, hS.2, htr, map_mul, ← mulVec_mulVec, hact]
  let e : F2 × F2 ≃ (Fin 2 → F2) :=
    { toFun := fun x => ![x.1, x.2]
      invFun := fun s => (s 0, s 1)
      left_inv := fun x => rfl
      right_inv := fun s => by funext j; fin_cases j <;> rfl }
  rw [← e.sum_comp]
  have he : ∀ x y, e (x, y) = ![x, y] := fun _ _ => rfl
  have htwo : ∀ g : F2 → ℂ, ∑ x, g x = g 0 + g 1 := Fin.sum_univ_two
  have hdot : ∀ x y : F2, ![x, y] ⬝ᵥ o = x * o 0 + y * o 1 := fun x y => by
    rw [dotProduct, Fin.sum_univ_two]
    rfl
  simp only [Fintype.sum_prod_type, htwo, he, e00, e01, e10, e11, hdot]
  have h11 : (1 : F2) + 1 = 0 := rfl
  have v0 : (0 : F2).val = 0 := rfl
  have v1 : (1 : F2).val = 1 := rfl
  have h4 : ((2 : ℂ) ^ Fintype.card (Fin 2))⁻¹ = (((4 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Fintype.card_fin]; push_cast; norm_num
  rw [h4, Complex.re_ofReal_mul]
  unfold bornLaw expect
  rcases F2.eq_zero_or_eq_one (o 0) with x | x <;>
    rcases F2.eq_zero_or_eq_one (o 1) with y | y <;>
    simp only [x, y, mul_zero, mul_one, add_zero, zero_add, h11, v0, v1, pow_zero, pow_one,
      one_mul, neg_mul, Complex.add_re, Complex.neg_re, Complex.one_re] <;>
    ring

end FowlerCircuit

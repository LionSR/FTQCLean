/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.BornThreshold
import FTQCLean.FT.FowlerCircuit.ExactLaw
import FTQCLean.FT.FowlerCircuit.RealisticThreshold

/-!
# The measured logical readouts of the surface code, in both bases

`RealisticThreshold.lean` bounds the probability that the errors of the syndrome extraction circuit
of the planar surface code (Fowler `1206.0800`, Fig. 2) lead to a wrong correction of the logical
`Z` readout or of the logical `X` readout. This file states these results for the measured outcomes
of the noisy circuit, with probabilities given by the Born rule. There are two experiments:

* the data qubits start in the logical state `|0⟩`, and `Z` is measured on all of them at the end;
* the data qubits start in the logical state `|+⟩`, and `X` is measured on all of them at the end.

In both experiments all detection events and the logical readout are zero without errors, so a
logical readout is wrong if it is one after the correction.

## Main definitions

* `PlanarCode.inputStateX m C T`: the input state of the second experiment.
* `PlanarCode.outcomeLawX O cyc p ψ`: the distribution of its detection events and of its logical
  readout.

## Main results

* `PlanarCode.cleanDetObsProb_circuit`, `PlanarCode.cleanDetObsProb_circuitX`: **without errors all
  detection events and both logical readouts vanish**.
* `PlanarCode.prob_wrong_readoutZ_eq`, `PlanarCode.prob_wrong_readoutX_eq`: the probability of a
  wrong readout is the probability of `PlanarCode.Fails` or of `PlanarCode.FailsX`.
* `PlanarCode.prob_wrong_readoutZ_nondemolition_le`,
  `PlanarCode.prob_wrong_readoutX_nondemolition_le`: **the bounds for `p ≤ 3 / 2000`** with
  minimum-weight matching, for the circuit of `1009.3686`.
-/

open Matrix FlatCircuit Finset

namespace ParallelSched

variable {V A B : Type} {T : ℕ} [DecidableEq V] [DecidableEq A] [DecidableEq B]
variable [Fintype V] [Fintype A] [Fintype B]
variable (S : ParallelSched V A B) (O : Serialization V A B T)

/-! ### The gates and the measured operators of both circuits -/

/-- A set of Pauli operators that is preserved by the `CNOT` gates is preserved by every gate of a
round. -/
theorem slotInstr_inv_mem {N : Submonoid (Pauli (Qb V A B T))}
    (hN : ∀ a b (h : a ≠ b), ∀ P ∈ N, (CliffordGate.CNOT a b h).toPauliAut⁻¹ P ∈ N)
    {σ : Slot V A B T} {g : CliffordGate (Qb V A B T)} (h : S.slotInstr σ = .gate g)
    {P : Pauli (Qb V A B T)} (hP : P ∈ N) : g.toPauliAut⁻¹ P ∈ N := by
  have hone : (CliffordGate.pauli (1 : Pauli (Qb V A B T))).toPauliAut⁻¹ P ∈ N := by
    rwa [toPauliAut_pauli_one_inv]
  rcases σ with ⟨r, ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q
  · simp only [slotInstr] at h
    split at h <;> cases h
    exacts [hN _ _ _ _ hP, hone]
  · simp only [slotInstr] at h
    split at h <;> cases h
    exacts [hN _ _ _ _ hP, hone]
  all_goals cases h

theorem pullsBack_circ {N : Submonoid (Pauli (Qb V A B T))}
    (hN : ∀ a b (h : a ≠ b), ∀ P ∈ N, (CliffordGate.CNOT a b h).toPauliAut⁻¹ P ∈ N) :
    PullsBack N (S.circ O) := by
  intro g hg P hP
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 hg
  exact S.slotInstr_inv_mem hN hi hP

theorem pullsBack_circX {N : Submonoid (Pauli (Qb V A B T))}
    (hN : ∀ a b (h : a ≠ b), ∀ P ∈ N, (CliffordGate.CNOT a b h).toPauliAut⁻¹ P ∈ N) :
    PullsBack N (S.circX O) := by
  intro g hg P hP
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 hg
  rcases h : O.pos.symm i with σ | q
  · rw [h] at hi
    exact S.slotInstr_inv_mem hN hi hP
  · rw [h] at hi
    cases hi

/-- The operators in a parity of `Z`-type measurements are products of `Z` operators. -/
theorem ZSupp.measPauli_mem {w : Fin (S.circ O).numMeas → F2} (hw : S.ZSupp O w)
    {m : Fin (S.circ O).numMeas} (hm : w m ≠ 0) : (S.circ O).measPauli m ∈ zOps (Qb V A B T) := by
  by_contra h
  refine hm (hw m fun ℓ hℓ => h ?_)
  rw [hℓ, measPauli_mIdx]
  exact ⟨Pi.single (ℓ.qubit A) 1, rfl⟩

/-- Corresponding measurements measure corresponding operators. -/
theorem measPauli_measEquiv (m : Fin (S.circX O).numMeas) :
    (S.swap.circ O.swap).measPauli (S.measEquiv O m) = hadamard ((S.circX O).measPauli m) := by
  have h1 := getElem_measStep (S.circX O) m
  have h2 := getElem_measStep (S.swap.circ O.swap) (S.measEquiv O m)
  have hs := S.measStep_measEquiv O m
  have hlt : ((S.circX O).measStep m).val < (S.swap.circ O.swap).length :=
    hs ▸ ((S.swap.circ O.swap).measStep (S.measEquiv O m)).isLt
  have h3 := S.isHadamardImage_getElem O ((S.circX O).measStep m).isLt hlt
  have h4 : (S.swap.circ O.swap)[((S.circX O).measStep m).val] =
      .mpp ((S.swap.circ O.swap).measPauli (S.measEquiv O m)) := by
    rw [← h2]
    simp only [hs]
  rw [h1, h4] at h3
  exact h3

/-- **All operators measured in the circuit with the final measurement of `X` are Hermitian.** -/
theorem measHermitian_circX : MeasHermitian (S.circX O) := by
  have h : ∀ σ : Slot V A B T, ∀ P, S.slotInstrX σ = .mpp P → P.IsHermitian := by
    rintro (⟨r, ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q) P hP
    · simp only [slotInstrX, slotInstr] at hP
      split at hP <;> cases hP
    · simp only [slotInstrX, slotInstr] at hP
      split at hP <;> cases hP
    · cases hP; exact Pauli.isHermitian_X _
    · cases hP; exact Pauli.isHermitian_Z _
    · cases hP; exact Pauli.isHermitian_X _
  rw [measHermitian_iff]
  intro m
  have hget := getElem_measStep (S.circX O) m
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 (hget ▸ List.getElem_mem ((S.circX O).measStep m).isLt)
  exact h _ _ hi

/-- The operators in a parity of `X`-type measurements are products of `X` operators. -/
theorem measPauli_circX_mem {w : Fin (S.swap.circ O.swap).numMeas → F2}
    (hw : S.swap.ZSupp O.swap w) {m : Fin (S.circX O).numMeas} (hm : w (S.measEquiv O m) ≠ 0) :
    (S.circX O).measPauli m ∈ xOps (Qb V A B T) := by
  by_contra h
  refine hm (hw _ fun ℓ hℓ => h ?_)
  have h1 := S.measPauli_measEquiv O m
  rw [hℓ, measPauli_mIdx] at h1
  have h2 := hadamard_single (V := V) (A := A) (B := B) (T := T) (qubitSwap.symm (ℓ.qubit B)) false
  simp only [Equiv.apply_symm_apply] at h2
  exact ⟨Pi.single (qubitSwap.symm (ℓ.qubit B)) 1, hadamard.injective (h2.trans h1)⟩

/-- **A parity of `X`-type measurements is a commuting check** of the circuit with the final
measurement of `X`. -/
theorem isCommutingCheck_circX {w : Fin (S.swap.circ O.swap).numMeas → F2}
    (hw : S.swap.ZSupp O.swap w) : IsCommutingCheck (S.circX O) (w ∘ S.measEquiv O) := by
  have h := (isCommutingCheck_iff_backPropSympAt _ _).1 (S.swap.isCommutingCheck_of_zSupp O.swap hw)
  rw [isCommutingCheck_iff_backPropSympAt]
  intro m
  have h1 := h (S.measEquiv O m)
  rw [Symp.form_comm, ← dotProduct_pauliFlipVec_eq_form_backPropAt] at h1 ⊢
  rw [← h1]
  refine Fintype.sum_equiv (S.measEquiv O) _ _ fun m' => ?_
  rw [Function.comp_apply, measPauli_measEquiv]
  refine congrArg _ (S.pauliFlipVec_circX O ?_ (S.measStep_measEquiv O m').symm _).symm
  rw [Fin.val_succ, Fin.val_succ, measStep_measEquiv]

/-- The `Z`-type stabilizers of the input state of the circuit with the final measurement of `X`: on
the data qubits the space `D`, arbitrary on the ancillas of the `Z`-checks, which are in `|0⟩`, and
trivial on the ancillas of the `X`-checks, which are in `|+⟩`. -/
def inputZ (D : LinearCode F2 V) : LinearCode F2 (Qb V A B T) where
  carrier := {z | (fun q => z (dq q)) ∈ D ∧ ∀ r a, z (xa r a) = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨D.add_mem hx hy, fun r b => by simp [hx' r b, hy' r b]⟩
  zero_mem' := ⟨D.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨D.smul_mem c hx, fun r b => by simp [hx' r b]⟩

theorem layerFinX_zero : S.layerFinX O 0 = 0 := by
  refine Fin.ext ?_
  change layerStep O 0 = 0
  simp [layerStep]

end ParallelSched

namespace PlanarCode

variable {m C T : ℕ}

/-! ### The logical state `|+⟩` -/

/-- The `Z`-check `b` as a vector on the data qubits. -/
def zCheck (b : ZCheck m C) (q : Data m C) : F2 :=
  ∑ k : Fin 4, if zData b k = some q then 1 else 0

variable (m C) in
/-- The span of the `Z`-checks: the `Z`-type stabilizers of the logical state `|+⟩`. -/
def stabZ : LinearCode F2 (Data m C) := Submodule.span F2 (Set.range zCheck)

/-- A `Z`-check, applied as an error at the start of the circuit, has no effect. -/
theorem IsEndSumX.zCheck_dotProduct {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}
    (hf : IsEndSumX m δ f) (b : ZCheck m C) : zCheck b ⬝ᵥ f 0 = 0 := by
  obtain ⟨i, c⟩ := b
  have h1 : zCheck (i, c) ⬝ᵥ f 0 = ∑ k : Fin 4, (zData (i, c) k).elim 0 (f 0) := by
    simp only [dotProduct, zCheck, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    cases zData (i, c) k <;> simp
  have hW : f 0 (Sum.inl (i, c.castSucc)) = δ c i 0 + δ c (i + 1) 0 := by
    simpa using hf.horizontal 0 0 i c.castSucc (by norm_num)
  have hE : f 0 (Sum.inl (i, c.succ)) = δ (c + 1) i 0 + δ (c + 1) (i + 1) 0 := by
    simpa using hf.horizontal 0 0 i c.succ (by norm_num)
  have hN : (zData (i, c) 0).elim 0 (f 0) = δ c i 0 + δ (c + 1) i 0 := by
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [zData_north_zero, Option.elim_none, Fin.val_zero, hf.left c (c + 1) 0 0]
      grind
    · rw [zData_north_succ]
      simpa using hf.vertical 0 0 i' c (by norm_num)
  have hS : (zData (i, c) 3).elim 0 (f 0) = δ c (i + 1) 0 + δ (c + 1) (i + 1) 0 := by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [zData_south_last]
      simp [hf.right]
    · rw [zData_south_castSucc]
      simpa using hf.vertical 0 0 i' c (by norm_num)
  rw [h1, Fin.sum_univ_four, hN, hS, zData_west, zData_east]
  rw [Option.elim_some, Option.elim_some, hW, hE]
  grind

/-- The stabilizers of the logical state `|+⟩` have no effect at the start of the circuit. -/
theorem IsEndSumX.dotProduct_eq_zero {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}
    (hf : IsEndSumX m δ f) {z : Data m C → F2} (hz : z ∈ stabZ m C) : z ⬝ᵥ f 0 = 0 := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨b, rfl⟩ := h
    exact hf.zCheck_dotProduct b
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]

variable (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T) (cyc : Cycle)

variable (m C T) in
/-- **The input state of the experiment for the logical `X` readout**: the data qubits in the
logical state `|+⟩` of the code, whose `Z`-type stabilizers are the `Z`-checks and whose `X`-type
stabilizers are all `X`-type operators that commute with them, the ancillas of the `X`-checks in
`|+⟩` and the ancillas of the `Z`-checks in `|0⟩`. -/
def inputStateX : StabCode (Qubit m C T) :=
  xStateCode (ParallelSched.inputZ (A := XCheck m C) (B := ZCheck m C) (T := T) (stabZ m C)).dual

/-- The stabilizers `inputStateX` define a single state. -/
theorem finrank_codeSpace_inputStateX :
    Module.finrank ℂ (inputStateX m C T).codeSpace = 1 :=
  finrank_codeSpace_xStateCode _

/-- The input state exists. -/
theorem exists_mem_codeSpace_inputStateX :
    ∃ ψ ∈ (inputStateX m C T).codeSpace, star ψ ⬝ᵥ ψ = 1 :=
  exists_mem_codeSpace_xStateCode _

/-- **Without errors the detection events of the `X`-checks and the logical `X` readout are
deterministic.** -/
theorem isStateDeterministic_detectorsX :
    (detectorsX O).IsStateDeterministic (inputStateX m C T) := by
  have hspread : ∀ {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}, IsEndSumX m δ f →
      ∀ (r : Fin T) (b : ZCheck m C), (sched m C).swap.spread f 0 r.val b = 0 := by
    intro δ f hf r b
    rw [ParallelSched.spread_start]
    exact hf.spread_zero r.val b.1 b.2
  constructor
  · intro d
    refine deterministicCheck_xStateCode_dual _ _ _ fun E hE => ?_
    change (sched m C).eventRowX O d.1 d.2 ⬝ᵥ _ = 0
    rw [← (sched m C).layerFinX_zero O, ParallelSched.eventRowX_dotProduct _ O _ _ (Nat.zero_le _)]
    have h1 := (isEndSumX_event d).dotProduct_eq_zero hE.1
    rw [dotProduct] at h1
    rw [h1]
    simp [hspread (isEndSumX_event d), hE.2]
  · intro u
    refine deterministicCheck_xStateCode_dual _ _ _ fun E hE => ?_
    change (sched m C).readoutRowX O firstRow ⬝ᵥ _ = 0
    rw [← (sched m C).layerFinX_zero O, ParallelSched.readoutRowX_dotProduct _ O _ (Nat.zero_le _)]
    have h1 := (isEndSumX_firstRow (m := m) (C := C)).dotProduct_eq_zero hE.1
    rw [dotProduct] at h1
    rw [h1]
    simp [hspread isEndSumX_firstRow]

/-! ### The outcomes without errors -/

variable {ψ : (Qubit m C T → F2) → ℂ}

/-- **Without errors all detection events of the `Z`-checks and the logical `Z` readout vanish**, if
the data qubits start in the logical state `|0⟩`. -/
theorem cleanDetObsProb_circuit (hψ : ψ ∈ (inputState m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (x : (Fin (T + 1) × ZCheck m C → F2) × (Unit → F2)) :
    cleanDetObsProb (circuit O) (detectors O) (Matrix.vecMulVec ψ (star ψ)) x =
      if x = (0, 0) then 1 else 0 :=
  cleanDetObsProb_eq_delta _ ((sched m C).measHermitian_circ O) (detectors O) (inputState m C T)
    (isStateDeterministic_detectors O)
    (fun d => (sched m C).isCommutingCheck_of_zSupp O ((sched m C).zSupp_eventRow O d.1 d.2))
    (fun _ => (sched m C).isCommutingCheck_of_zSupp O ((sched m C).zSupp_readoutRow O leftColumn))
    ((sched m C).pullsBack_circ O fun _ _ h _ hP => toPauliAut_cnot_inv_mem_zOps h hP)
    (fun _ hP h => mem_xStateCode_of_mem_zOps hP h)
    (fun d _ hm => ((sched m C).zSupp_eventRow O d.1 d.2).measPauli_mem _ _ hm)
    (fun _ _ hm => ((sched m C).zSupp_readoutRow O leftColumn).measPauli_mem _ _ hm) hψ hnorm x

/-- **Without errors all detection events of the `X`-checks and the logical `X` readout vanish**, if
the data qubits start in the logical state `|+⟩`. -/
theorem cleanDetObsProb_circuitX (hψ : ψ ∈ (inputStateX m C T).codeSpace)
    (hnorm : star ψ ⬝ᵥ ψ = 1) (x : (Fin (T + 1) × XCheck m C → F2) × (Unit → F2)) :
    cleanDetObsProb (circuitX O) (detectorsX O) (Matrix.vecMulVec ψ (star ψ)) x =
      if x = (0, 0) then 1 else 0 :=
  cleanDetObsProb_eq_delta _ ((sched m C).measHermitian_circX O) (detectorsX O) (inputStateX m C T)
    (isStateDeterministic_detectorsX O)
    (fun d => (sched m C).isCommutingCheck_circX O
      ((sched m C).swap.zSupp_eventRow O.swap d.1 d.2))
    (fun _ => (sched m C).isCommutingCheck_circX O
      ((sched m C).swap.zSupp_readoutRow O.swap firstRow))
    ((sched m C).pullsBack_circX O fun _ _ h _ hP => toPauliAut_cnot_inv_mem_xOps h hP)
    (fun _ hP h => mem_xStateCode_of_mem_xOps hP h)
    (fun d _ hm => (sched m C).measPauli_circX_mem O
      ((sched m C).swap.zSupp_eventRow O.swap d.1 d.2) hm)
    (fun _ _ hm => (sched m C).measPauli_circX_mem O
      ((sched m C).swap.zSupp_readoutRow O.swap firstRow) hm) hψ hnorm x

/-! ### The outcomes of the noisy circuits -/

/-- The joint distribution of the detection events of the `X`-checks and of the logical `X` readout
of the noisy circuit with the final measurement of `X`, on the input state `ψ`. -/
noncomputable def outcomeLawX (p : ℝ) (ψ : (Qubit m C T → F2) → ℂ)
    (x : (Fin (T + 1) × XCheck m C → F2) × (Unit → F2)) : ℝ :=
  noisyDetObsProb (circuitX O) (detectorsX O) (faultModelX O cyc)
    (fun f => noise cyc p (F2.support (ι := Fault cyc m C T) f)) (Matrix.vecMulVec ψ (star ψ)) x

open Classical in
/-- **The probability of a wrong logical `Z` readout** after the correction, by the Born rule. -/
theorem prob_wrong_readoutZ_eq (p : ℝ)
    (dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T))
    (hψ : ψ ∈ (inputState m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec x.1) ≠ 0, outcomeLaw O cyc p ψ x =
      ∑ Φ with Fails O cyc dec Φ, noise cyc p Φ := by
  have h : ∀ f : Fault cyc m C T → F2, errorSet cyc f = F2.support f := fun f => by
    ext μ
    rw [F2.mem_support_iff_eq_one]
    simp [errorSet]
  have h1 : ∀ x, outcomeLaw O cyc p ψ x = noisyDetObsProb (circuit O) (detectors O)
      (faultModel O cyc) (fun f => noise cyc p (F2.support (ι := Fault cyc m C T) f))
      (Matrix.vecMulVec ψ (star ψ)) x := fun x =>
    congrArg (fun ν => noisyDetObsProb (circuit O) (detectors O) (faultModel O cyc) ν _ x)
      (funext fun f => congrArg (noise cyc p) (h f))
  refine (sum_congr rfl fun x _ => h1 x).trans ?_
  exact prob_wrong_readout_eq (circuit O) (detectors O) (faultModel O cyc) (noise cyc p) _
    (cleanDetObsProb_circuit O hψ hnorm) (fun d => Fowler.leftParity ends IsLeft (dec d))
    (Fails O cyc dec) (hf := fun _ => Classical.propDecidable _) fun _ => Iff.rfl

open Classical in
/-- **The probability of a wrong logical `X` readout** after the correction, by the Born rule. -/
theorem prob_wrong_readoutX_eq (p : ℝ)
    (dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T))
    (hψ : ψ ∈ (inputStateX m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (dec x.1) ≠ 0, outcomeLawX O cyc p ψ x =
      ∑ Φ with FailsX O cyc dec Φ, noise cyc p Φ :=
  prob_wrong_readout_eq (circuitX O) (detectorsX O) (faultModelX O cyc) (noise cyc p) _
    (cleanDetObsProb_circuitX O hψ hnorm) (fun d => Fowler.leftParity endsX IsLeft (dec d))
    (FailsX O cyc dec) (hf := fun _ => Classical.propDecidable _) fun _ => Iff.rfl

/-- **The measured logical `Z` readout for `p ≤ 3 / 2000`.** The data qubits start in the logical
state `|0⟩`, the circuit of `1009.3686`, Fig. 1, runs for `T` rounds with failure probability `p` of
every operation, and all data qubits are measured in the `Z` basis. The logical readout, corrected
by a minimum-weight matching of the detection events, is wrong with a probability that decreases
exponentially with the number of columns. -/
theorem prob_wrong_readoutZ_nondemolition_le (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 3 / 2000) {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsMinWeightMatching ends vtx dec)
    (hψ : ψ ∈ (inputState m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec x.1) ≠ 0,
        outcomeLaw O .nondemolition p ψ x ≤
      16000 / 3 * ((m + 1) * (T + 1)) * (497 / 500) ^ (C + 1) := by
  classical
  rw [prob_wrong_readoutZ_eq O .nondemolition p dec hψ hnorm]
  refine (prob_fails_weighted_le O .nondemolition hm isAdmissible_zRate_nondemolition hp0 hp
    (isLeastWeightMatching_lineCost hdec (by norm_num) (by norm_num))).trans_eq ?_
  ring

/-- **The measured logical `X` readout for `p ≤ 3 / 2000`.** The data qubits start in the logical
state `|+⟩`, the circuit of `1009.3686`, Fig. 1, runs for `T` rounds with failure probability `p` of
every operation, and all data qubits are measured in the `X` basis. The logical readout, corrected
by a minimum-weight matching of the detection events, is wrong with a probability that decreases
exponentially with the number of rows. -/
theorem prob_wrong_readoutX_nondemolition_le (hC : 1 ≤ C) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 3 / 2000) {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdec : Fowler.IsMinWeightMatching endsX vtxX dec)
    (hψ : ψ ∈ (inputStateX m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (dec x.1) ≠ 0,
        outcomeLawX O .nondemolition p ψ x ≤
      16000 / 3 * ((C + 1) * (T + 1)) * (497 / 500) ^ (m + 1) := by
  classical
  rw [prob_wrong_readoutX_eq O .nondemolition p dec hψ hnorm]
  refine (prob_failsX_weighted_le O .nondemolition hC isAdmissible_xRate_nondemolition hp0 hp
    (isLeastWeightMatching_lineCost hdec (by norm_num) (by norm_num))).trans_eq ?_
  ring

end PlanarCode

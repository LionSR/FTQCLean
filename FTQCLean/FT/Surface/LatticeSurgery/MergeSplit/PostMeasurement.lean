/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.FaultSets
import FTQCLean.FT.Magic.Injection.CornerState
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.LogicalState
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.OpenCircuit

/-!
# The logical state after a joint measurement by merge and split

Two patches of the surface code with distances `k + 1` and `m - k` are merged by the `T + 1` rounds
of the printed circuit of Fowler (`1206.0800v2`) and split. The circuit is `openCircuit m T`: the
data qubits are not measured at the end, so it maps states to states. `b.other` is the basis of the
measured operator `L₁ L₂`, the product of the logical operators of the two patches, and `b` is the
other basis.

* `decodedState`: the state of the two logical qubits and of a classical register with the decoded
  outcome, for given faults. The syndrome consists of the ancilla outcomes and of ideal measurements
  of the checks of the two patches after the split. The two sectors are decoded separately.
* `decodedState_eq`: for all faults this is the ideal output up to the flips that remain after the
  correction.
* `traceDistance_decodedOutput_le`: **for every state of the two patches, the output is close to the
  output of an ideal measurement of `L₁ L₂` in trace distance**, with the outcome in the register.
  The bound is the sum of the failure probabilities of the sectors.

`Joint.lean` bounds output laws of experiments that end with a measurement of all data qubits. The
bound here is for the state, so it holds for every later measurement of the logical qubits,
also of `Y`-type operators. No independence of the errors of the two sectors is assumed.
`LogicalExpectation.lean` shows that the state of the two logical qubits has the expectations of all
logical Pauli operators that commute with `Z₁ Z₂`, and `Input.lean` constructs an input.

## What is not proved

* The input is a state of the two patches without errors. The measurements of the checks after the
  split are ideal. There are no rounds of the separate patches before the merge or after the split.
* The state of the logical qubits is given by the operators `Z₁`, `Z₂` and `X₁ X₂`
  (`LogicalQubits.logicalState`), so coherences between different values of `Z₁ Z₂`, which an
  ideal measurement removes, are not part of it.
* The noise is independent depolarizing noise of the operations of the circuit.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT
open scoped ComplexOrder

/-! ### Trace preservation -/

namespace TimedCircuit

variable {ι : Type} [DecidableEq ι] [Fintype ι] (C : TimedCircuit ι)

/-- The branches of the noisy circuit form a trace-preserving family. -/
theorem sum_noisyKraus (E : Finset C.Mech) :
    ∑ p, (C.noisyKraus E p)ᴴ * C.noisyKraus E p = 1 :=
  Circuit.isTP_krausFamily StabGate.ev _
    (FlatCircuit.toFaultedQICCircuit_forall_isTP C.flat C.measHermitian_flat
      (C.faultModel.combinedPauli E))

end TimedCircuit

namespace LogicalQubits

variable {n D : Type*} [Fintype n] [DecidableEq n] [Fintype D]

/-- **Ideal measurements** of the operators `A d` one after the other, with the results `t d`. -/
noncomputable def measureAll (A : D → Matrix n n ℂ) (t : D → F2) : Matrix n n ℂ :=
  ((univ : Finset D).toList.map fun d => proj (A d) (t d)).prod

omit [Fintype n] [DecidableEq n] in
theorem eq_sgn_smul {K M : Matrix n n ℂ} {x : F2} (h : K = F2.sign ℂ x • M) : M = F2.sign ℂ x • K :=
  by
  rw [h, smul_smul, F2.sign_mul_self, one_smul]

theorem proj_mulVec_of_eigen {A : Matrix n n ℂ} {e : F2} {v : n → ℂ} (h : A *ᵥ v = F2.sign ℂ e • v)
    (x : F2) : proj A x *ᵥ v = if x = e then v else 0 := by
  rw [proj, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, h, smul_smul, ← F2.sign_add]
  split_ifs with h1
  · rw [h1, CharTwo.add_self_eq_zero, F2.sign_zero, one_smul, ← two_smul ℂ, smul_smul]
    norm_num
  · have h2 : ∀ x e : F2, ¬ x = e → x + e = 1 := by decide
    rw [h2 _ _ h1, F2.sign_one, neg_one_smul, add_neg_cancel, smul_zero]

/-- On a common eigenvector the measurements have definite results and do nothing. -/
theorem measureAll_mulVec_of_eigen {A : D → Matrix n n ℂ} {e : D → F2} {v : n → ℂ}
    (h : ∀ d, A d *ᵥ v = F2.sign ℂ (e d) • v) (t : D → F2) :
    measureAll A t *ᵥ v = if t = e then v else 0 := by
  have h1 : ∀ l : List D, (l.map fun d => proj (A d) (t d)).prod *ᵥ v =
      if ∀ d ∈ l, t d = e d then v else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih]
      by_cases h2 : ∀ d ∈ l, t d = e d
      · rw [ite_eq_left h2, proj_mulVec_of_eigen (h d)]
        exact ite_congr (propext ⟨fun h3 => List.forall_mem_cons.2 ⟨h3, h2⟩,
          fun h3 => (List.forall_mem_cons.1 h3).1⟩) (fun _ => rfl) fun _ => rfl
      · rw [ite_eq_right h2, mulVec_zero, ite_eq_right fun h3 => h2 fun d hd =>
          h3 d (List.mem_cons_of_mem _ hd)]
  rw [measureAll, h1]
  simp only [mem_toList, mem_univ, true_implies, funext_iff]

theorem logicalState_zero (A₁ A₂ B : Matrix n n ℂ) : logicalState A₁ A₂ B 0 = 0 := by
  ext x y
  simp [logicalState, logicalVec]

theorem flipState_zero_matrix (a b c : F2) :
    flipState a b c (0 : Matrix (F2 × F2) (F2 × F2) ℂ) = 0 := by
  ext x y
  simp [flipState]

theorem registerState_zero : registerState (fun _ => 0) = 0 := by
  ext i j
  simp [registerState]

theorem registerState_sum {κ : Type*} (s : Finset κ)
    (M : κ → F2 → Matrix (F2 × F2) (F2 × F2) ℂ) :
    ∑ p ∈ s, registerState (M p) = registerState fun o => ∑ p ∈ s, M p o := by
  ext i j
  simp only [Matrix.sum_apply, registerState, of_apply]
  split_ifs
  · rfl
  · exact sum_const_zero

/-- The ideal state depends only on the action of the measured operator on the input. -/
theorem idealState_congr {A₁ A₂ B S S' : Matrix n n ℂ} {ψ : n → ℂ} (h : S *ᵥ ψ = S' *ᵥ ψ) :
    idealState A₁ A₂ B S ψ = idealState A₁ A₂ B S' ψ := by
  funext o
  unfold idealState proj
  rw [smul_mulVec, smul_mulVec, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, h]

end LogicalQubits

namespace FowlerCircuit

open LogicalQubits

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

/-! ### Operators at the end -/

theorem isData_role (a : CheckBasis) (q : Qubit m T) : IsData (q.role a) ↔ IsData q := by
  cases a <;> cases q <;> exact Iff.rfl

theorem measStep_of_isData {q : Qubit m T} (h : IsData q) : measStep q = 8 * T + 7 := by
  cases q <;> first | rfl | exact h.elim

/-- An operator of a function that is read only on the data qubits has no ancilla outcomes. -/
theorem endParity_eq_zero {a : CheckBasis} (j : Fin 2) :
    endParity a m T (vertexFun (readSet m k j.castSucc)) = 0 := by
  have h : openParity (m := m) (T := T) a (vertexFun (readSet m k j.castSucc)) = 0 := by
    classical
    funext q
    unfold openParity
    split_ifs with hq
    · rfl
    · have h1 := surgeryParity_eq (b := a) (k := k) j.castSucc (q.role a)
      rw [measStep_role] at h1
      refine Eq.trans ?_ (h1.symm.trans ?_)
      · unfold vertexFun
        rfl
      · have h2 : ¬ IsData (q.role a) := fun h => hq ((isData_role a q).1 h)
        generalize q.role a = q' at h2
        fin_cases j <;> cases q' <;> first | rfl | exact (h2 trivial).elim
  unfold endParity
  rw [h]
  exact funext fun i => zero_dotProduct _

/-- The outcome is not an operator at the end. -/
theorem endOp_outcome {a : CheckBasis} : endOp a m T (vertexFun (readSet m k 2)) = 1 := by
  have h : openRegion (m := m) (T := T) a (vertexFun (readSet m k 2)) (8 * T + 8) = 0 := by
    classical
    funext q
    unfold openRegion
    split_ifs with hq
    · have h1 := surgeryParity_eq (b := a) (k := k) 2 (q.role a)
      have h2 : IsData (q.role a) := (isData_role a q).2 hq
      rw [measStep_of_isData h2] at h1
      rw [min_eq_right (by omega)]
      refine Eq.trans ?_ (h1.symm.trans ?_)
      · unfold vertexFun
        rfl
      · generalize q.role a = q' at h2
        cases q' <;> first | rfl | exact h2.elim
    · exact potential_data_last _ (by omega)
  unfold endOp
  rw [h]
  exact Pauli.framed_zero _

/-! ### The checks after the split -/

/-- The function on the vertices of a detector of the preserved sector. -/
noncomputable def pairFun (hk : k < m) (d : PairDet m T k) : ℤ × ℤ × ℤ → F2 :=
  vertexFun {detPos d.val} + if IsEndTime T d.val.1.val ∧ d.val.2.2.val = k then
    vertexFun {detPos (partner hk d.val)} else 0

/-- **The detectors of both sectors**: those of the measured basis `b.other` and those of the
preserved basis `b`. -/
abbrev BothDet (m T k : ℕ) : Type := SeamDet m T k ⊕ PairDet m T k

/-- **The checks after the split**: the operator of a detector on the data qubits after the last
round. It is one for the detectors that are complete before. -/
noncomputable def finalCheck (b : CheckBasis) (hk : k < m) : BothDet m T k → Pauli (Qubit m T) :=
  Sum.elim (fun d => endOp b.other m T (vertexFun {detPos d.val}))
    fun d => endOp b m T (pairFun hk d)

/-- The ancilla outcomes in a detector. -/
noncomputable def finalParity (b : CheckBasis) (hk : k < m) :
    BothDet m T k → Fin (openCircuit m T).flat.numMeas → F2 :=
  Sum.elim (fun d => endParity b.other m T (vertexFun {detPos d.val}))
    fun d => endParity b m T (pairFun hk d)

/-- The flips of the detectors of both sectors by the faults `E`. -/
noncomputable def bothFlips (b : CheckBasis) (hk : k < m) (E : Finset (openCircuit m T).Mech) :
    BothDet m T k → F2 :=
  Sum.elim ((surgeryProblem b.other m T k).H *ᵥ F2.indicator E)
    ((pairProblem b m T hk).H *ᵥ F2.indicator E)

theorem pairFun_side (hk : k < m) (d : PairDet m T k) : (∀ t Y, pairFun hk d (t, 0, Y) = 0) ∧
    ∀ t Y, pairFun hk d (t, (m : ℤ) + 1, Y) = 0 := by
  have h1 := vertexFun_det_side d.val
  have h2 := vertexFun_det_side (partner hk d.val)
  unfold pairFun
  split_ifs
  · exact ⟨fun t Y => by rw [Pi.add_apply, h1.1, h2.1, add_zero],
      fun t Y => by rw [Pi.add_apply, h1.2, h2.2, add_zero]⟩
  · exact ⟨fun t Y => by rw [add_zero, h1.1], fun t Y => by rw [add_zero, h1.2]⟩

theorem pairFun_mask (hk : k < m) (d : PairDet m T k) :
    regionMask b m T (pairFun hk d) = (pairDetectors b m T hk).det d := by
  unfold pairFun
  rw [regionMask_add, ← det_eq_regionMask]
  change _ = (detectors b m T).det d.val + (if _ then _ else _)
  split_ifs
  · exact congrArg _ (det_eq_regionMask _).symm
  · rw [regionMask_zero]

theorem pairFun_start (hk : k < m) (d : PairDet m T k) :
    (fun q : Qubit m T => potential b (pairFun hk d) 0 q) = startParity b m T {detPos d.val} +
      if IsEndTime T d.val.1.val ∧ d.val.2.2.val = k then
        startParity b m T {detPos (partner hk d.val)} else 0 := by
  unfold pairFun
  rw [startParity_add_fun]
  refine congrArg₂ (· + ·) rfl ?_
  split_ifs
  · rfl
  · exact funext fun q => potential_zero_fun 0 q

variable {ψ : (Qubit m T → F2) → ℂ} {E : Finset (openCircuit m T).Mech}

/-- An operator that fixes the input has a definite value in every branch. -/
theorem endOp_mulVec {a : CheckBasis} {f : ℤ × ℤ × ℤ → F2} {c c' : F2} (ha : ∀ t Y, f (t, 0, Y) = c)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = c') (hE : ∀ μ ∈ E, μ.2.1 ∈ (openCircuit m T).ops μ.1)
    (hψ : Fixes a ψ fun q => potential a f 0 q) (p : (openCircuit m T).Branch E) :
    Pauli.toMatrix (endOp a m T f) *ᵥ ((openCircuit m T).noisyKraus E p *ᵥ ψ) =
      F2.sign ℂ (endParity a m T f ⬝ᵥ (openCircuit m T).outcomes E p +
        ∑ μ ∈ E, regionMask a m T f ⬝ᵥ (circuit a m T).faultModel.flipVec μ) •
          ((openCircuit m T).noisyKraus E p *ᵥ ψ) := by
  rw [mulVec_mulVec, open_heisenberg ha hb hE p, smul_mulVec, ← mulVec_mulVec, hψ]
  rfl

/-- **The checks after the split have definite values in every branch**: the parity of the ancilla
outcomes plus the flips by the faults. -/
theorem finalCheck_mulVec (hk : k < m) (hE : ∀ μ ∈ E, μ.2.1 ∈ (openCircuit m T).ops μ.1)
    (h : IsPreservedInput b m T k ψ) (h' : IsSurgeryInput b.other m T k ψ)
    (p : (openCircuit m T).Branch E) (d : BothDet m T k) :
    Pauli.toMatrix (finalCheck b hk d) *ᵥ ((openCircuit m T).noisyKraus E p *ᵥ ψ) =
      F2.sign ℂ (finalParity b hk d ⬝ᵥ (openCircuit m T).outcomes E p + bothFlips b hk E d) •
        ((openCircuit m T).noisyKraus E p *ᵥ ψ) := by
  rcases d with d | d
  · have h1 := endOp_mulVec (a := b.other) (vertexFun_det_side d.val).1 (vertexFun_det_side d.val).2
      hE (h'.fixes_det d.val fun h1 => d.property ⟨h1.1, Or.inl h1.2⟩) p
    have h2 : bothFlips b hk E (.inl d) = ∑ μ ∈ E, regionMask b.other m T (vertexFun {detPos d.val})
        ⬝ᵥ (circuit b.other m T).faultModel.flipVec μ := by
      rw [← det_eq_regionMask]
      exact F2.mulVec_indicator_apply (surgeryProblem b.other m T k).H E d
    rw [h2]
    exact h1
  · have h1 := endOp_mulVec (a := b) (pairFun_side hk d).1 (pairFun_side hk d).2 hE (ψ := ψ)
      (by rw [pairFun_start]; exact h.fixes_det hk d) p
    have h2 : bothFlips b hk E (.inr d) = ∑ μ ∈ E, regionMask b m T (pairFun hk d)
        ⬝ᵥ (circuit b m T).faultModel.flipVec μ := by
      rw [pairFun_mask]
      exact F2.mulVec_indicator_apply (pairProblem b m T hk).H E d
    rw [h2]
    exact h1

/-! ### The decoded state -/

/-- The operators that act as `Z₁`, `Z₂` of the two patches after the split, for the measured basis
`a`. -/
noncomputable def patchOp (a : CheckBasis) (m T k : ℕ) (j : Fin 2) :
    Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ :=
  Pauli.toMatrix (endOp a m T (vertexFun (readSet m k j.castSucc)))

/-- The operator that acts as `X₁ X₂` after the split, for the preserved basis `b`. -/
noncomputable def jointOp (b : CheckBasis) (m T : ℕ) :
    Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ :=
  Pauli.toMatrix (endOp b m T (vertexFun boundaryA))

/-- The corrections of the measured sector: of `Z₁`, `Z₂` and of the outcome. -/
noncomputable def surgeryCorr {a : CheckBasis} (dec : Decoder (surgeryProblem a m T k))
    (s : SeamDet m T k → F2) : Fin 3 → F2 := (surgeryProblem a m T k).L *ᵥ dec.decode s

/-- The correction of the preserved sector. -/
noncomputable def pairCorr {hk : k < m} (dec : Decoder (pairProblem b m T hk))
    (s : PairDet m T k → F2) : F2 := ((pairProblem b m T hk).L *ᵥ dec.decode s) 0

/-- The decoded output of a branch with the outcome parity `y`, the syndrome `s` and the state `φ`
of the qubits. -/
noncomputable def branchState {hk : k < m} (dec : Decoder (surgeryProblem b.other m T k))
    (dec' : Decoder (pairProblem b m T hk)) (y : F2) (s : BothDet m T k → F2)
    (φ : (Qubit m T → F2) → ℂ) : F2 → Matrix (F2 × F2) (F2 × F2) ℂ := fun o =>
  if y + surgeryCorr dec (fun d => s (.inl d)) 2 = o then
    flipState (surgeryCorr dec (fun d => s (.inl d)) 0) (surgeryCorr dec (fun d => s (.inl d)) 1)
      (pairCorr dec' fun d => s (.inr d))
      (logicalState (patchOp b.other m T k 0) (patchOp b.other m T k 1) (jointOp b m T) φ)
  else 0

/-- **The decoded output for the faults `E`**: the sum over the branches `p` of the noisy circuit
and over the results `t` of ideal measurements of all checks after the split. The syndrome consists
of the parities of the ancilla outcomes and of `t`. The register holds the corrected outcome. -/
noncomputable def decodedState {hk : k < m} (dec : Decoder (surgeryProblem b.other m T k))
    (dec' : Decoder (pairProblem b m T hk)) (ψ : (Qubit m T → F2) → ℂ)
    (E : Finset (openCircuit m T).Mech) : Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  ∑ p, ∑ t, registerState (branchState dec dec'
    (endParity b.other m T (vertexFun (seamStart k)) ⬝ᵥ (openCircuit m T).outcomes E p)
    (fun d => finalParity b hk d ⬝ᵥ (openCircuit m T).outcomes E p + t d)
    (measureAll (fun d => Pauli.toMatrix (finalCheck b hk d)) t *ᵥ
      ((openCircuit m T).noisyKraus E p *ᵥ ψ)))

/-- **The ideal output**: the operator `L₁ L₂`, the product of the logical operators of the basis
`b.other` of the two patches, is measured in the state `ψ`, and the outcome is in the register. -/
noncomputable def idealOutput (b : CheckBasis) (ψ : (Qubit m T → F2) → ℂ) :
    F2 → Matrix (F2 × F2) (F2 × F2) ℂ :=
  idealState (Pauli.toMatrix (startOp b.other obsParity))
    (Pauli.toMatrix (startOp b.other farParity))
    (Pauli.toMatrix (startOp b obsParity))
    (Pauli.toMatrix (startOp b.other (obsParity + farParity))) ψ

theorem isSign_startOp (a : CheckBasis) (r : Qubit m T → F2) :
    IsSign (Pauli.toMatrix (startOp a r)) := ⟨conjTranspose_startOp r, startOp_mul_self r⟩

theorem startOp_mul_comm (a : CheckBasis) (r r' : Qubit m T → F2) :
    Pauli.toMatrix (startOp a r) * Pauli.toMatrix (startOp a r') =
      Pauli.toMatrix (startOp a r') * Pauli.toMatrix (startOp a r) := by
  rw [← map_mul, ← map_mul, ← startOp_add, ← startOp_add, add_comm]

/-- The preserved operator commutes with the operator that the seam measures. -/
theorem preserved_mul_seam (hk : k < m) :
    Pauli.toMatrix (startOp b (obsParity : Qubit m T → F2)) *
        Pauli.toMatrix (startOp b.other (startParity b.other m T (seamStart k))) =
      Pauli.toMatrix (startOp b.other (startParity b.other m T (seamStart k))) *
        Pauli.toMatrix (startOp b obsParity) := by
  have hP := preserved_spec (b := b) (m := m) (T := T)
  have hS := outcome_spec (b := b) (T := T) hk
  have hc := (circuit b m T).measHermitian_flat
  have h1 := (FlatCircuit.backPropPauli_add _ hc _ _ hP.1 hS.1).2
  have h2 := (FlatCircuit.backPropPauli_add _ hc _ _ hS.1 hP.1).2
  rw [add_comm, h2, hP.2, hS.2] at h1
  rw [← map_mul, ← map_mul, h1]

/-- The flips of the observables of both sectors. -/
theorem open_heisenberg_read {a : CheckBasis} (hk : k < m) (j : Fin 3)
    (hE : ∀ μ ∈ E, μ.2.1 ∈ (openCircuit m T).ops μ.1) (p : (openCircuit m T).Branch E) :
    Pauli.toMatrix (endOp a m T (vertexFun (readSet m k j))) * (openCircuit m T).noisyKraus E p =
      F2.sign ℂ (endParity a m T (vertexFun (readSet m k j)) ⬝ᵥ (openCircuit m T).outcomes E p +
        ((surgeryProblem a m T k).L *ᵥ F2.indicator E) j) • ((openCircuit m T).noisyKraus E p *
          Pauli.toMatrix (startOp a (startParity a m T (readSet m k j)))) := by
  have h2 : ((surgeryProblem a m T k).L *ᵥ F2.indicator E) j =
      ∑ μ ∈ E, regionMask a m T (vertexFun (readSet m k j)) ⬝ᵥ
        (circuit a m T).faultModel.flipVec μ := by
    rw [← obs_eq_regionMask]
    exact F2.mulVec_indicator_apply (surgeryProblem a m T k).L E j
  rw [h2]
  have hside : ∃ c c' : F2, (∀ t Y, vertexFun (readSet m k j) (t, 0, Y) = c) ∧
      ∀ t Y, vertexFun (readSet m k j) (t, (m : ℤ) + 1, Y) = c' := by
    fin_cases j
    · refine ⟨1, 0, fun t Y => ite_eq_left rfl, fun t Y => ite_eq_right fun h' => ?_⟩
      have h' : (m : ℤ) + 1 = 0 := h'
      omega
    · refine ⟨0, 1, fun t Y => ite_eq_right fun h' => ?_, fun t Y => ite_eq_left rfl⟩
      have h' : (0 : ℤ) = m + 1 := h'
      omega
    · refine ⟨0, 0, fun t Y => ite_eq_right fun h' => ?_, fun t Y => ite_eq_right fun h' => ?_⟩
      · have h' : (0 : ℤ) = k + 1 := h'.2
        omega
      · have h' : (m : ℤ) + 1 = k + 1 := h'.2
        omega
  obtain ⟨c, c', ha, hb⟩ := hside
  exact open_heisenberg ha hb hE p

/-- The flips of `Z₁`, `Z₂` and of the outcome that remain after the correction. -/
noncomputable def surgeryRest (dec : Decoder (surgeryProblem b.other m T k))
    (E : Finset (openCircuit m T).Mech) : Fin 3 → F2 :=
  surgeryCorr dec ((surgeryProblem b.other m T k).H *ᵥ F2.indicator E) +
    (surgeryProblem b.other m T k).L *ᵥ F2.indicator E

/-- The flip of `X₁ X₂` that remains after the correction. -/
noncomputable def pairRest {hk : k < m} (dec : Decoder (pairProblem b m T hk))
    (E : Finset (openCircuit m T).Mech) : F2 :=
  pairCorr dec ((pairProblem b m T hk).H *ᵥ F2.indicator E) +
    ((pairProblem b m T hk).L *ᵥ F2.indicator E) 0

/-- **The decoded output for the faults `E`** is the ideal output, up to the flips that the decoders
do not correct. -/
theorem decodedState_eq {hk : k < m} (dec : Decoder (surgeryProblem b.other m T k))
    (dec' : Decoder (pairProblem b m T hk)) (h : IsPreservedInput b m T k ψ)
    (h' : IsSurgeryInput b.other m T k ψ) (hE : ∀ μ ∈ E, μ.2.1 ∈ (openCircuit m T).ops μ.1) :
    decodedState dec dec' ψ E = shiftState (surgeryRest dec E 0) (surgeryRest dec E 1)
      (pairRest dec' E) (surgeryRest dec E 2) (idealOutput b ψ) := by
  set y : (openCircuit m T).Branch E → F2 := fun p =>
    endParity b.other m T (vertexFun (seamStart k)) ⬝ᵥ (openCircuit m T).outcomes E p with hy
  set corr := surgeryCorr dec ((surgeryProblem b.other m T k).H *ᵥ F2.indicator E) with hcorr
  set corr' := pairCorr dec' ((pairProblem b m T hk).H *ᵥ F2.indicator E) with hcorr'
  -- only one result of the final checks occurs
  have hbranch : ∀ p, ∑ t, registerState (branchState dec dec' (y p)
      (fun d => finalParity b hk d ⬝ᵥ (openCircuit m T).outcomes E p + t d)
      (measureAll (fun d => Pauli.toMatrix (finalCheck b hk d)) t *ᵥ
        ((openCircuit m T).noisyKraus E p *ᵥ ψ))) =
      registerState (branchState dec dec' (y p) (bothFlips b hk E)
        ((openCircuit m T).noisyKraus E p *ᵥ ψ)) := by
    intro p
    have hm := measureAll_mulVec_of_eigen (finalCheck_mulVec hk hE h h' p)
    rw [sum_eq_single fun d => finalParity b hk d ⬝ᵥ (openCircuit m T).outcomes E p +
      bothFlips b hk E d]
    · rw [hm, ite_eq_left rfl]
      refine congrArg (fun s => registerState (branchState dec dec' (y p) s _)) (funext fun d => ?_)
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · intro t _ ht
      rw [hm, ite_eq_right ht, ← registerState_zero]
      refine congrArg registerState (funext fun o => ?_)
      unfold branchState
      rw [logicalState_zero, flipState_zero_matrix, ite_self]
    · exact fun h => absurd (mem_univ _) h
  refine (sum_congr rfl fun p _ => hbranch p).trans ?_
  rw [registerState_sum, shiftState]
  refine congrArg registerState (funext fun o => ?_)
  have hL := fun j p => open_heisenberg_read (a := b.other) hk j hE p
  have hP := fun p => open_heisenberg_read (a := b) (T := T) hk 0 hE p
  have key := sum_logicalState (y := y)
    (a := ((surgeryProblem b.other m T k).L *ᵥ F2.indicator E) 0)
    (b := ((surgeryProblem b.other m T k).L *ᵥ F2.indicator E) 1)
    (c := ((pairProblem b m T hk).L *ᵥ F2.indicator E) 0)
    (d := ((surgeryProblem b.other m T k).L *ᵥ F2.indicator E) 2)
    (L₁ := patchOp b.other m T k 0) (L₂ := patchOp b.other m T k 1) (L := jointOp b m T)
    (A₁ := Pauli.toMatrix (startOp b.other obsParity))
    (A₂ := Pauli.toMatrix (startOp b.other farParity)) (B := Pauli.toMatrix (startOp b obsParity))
    (S := Pauli.toMatrix (startOp b.other (startParity b.other m T (seamStart k))))
    ((openCircuit m T).sum_noisyKraus E)
    (fun p => by
      have h1 := hL 0 p
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, endParity_eq_zero, zero_dotProduct,
        zero_add] at h1
      exact h1.trans (congrArg (fun r => _ • (_ * Pauli.toMatrix (startOp b.other r)))
        startParity_near))
    (fun p => by
      have h1 := hL 1 p
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, endParity_eq_zero, zero_dotProduct,
        zero_add] at h1
      exact h1.trans (congrArg (fun r => _ • (_ * Pauli.toMatrix (startOp b.other r)))
        startParity_far))
    (fun p => by
      have h1 := hP p
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, endParity_eq_zero, zero_dotProduct,
        zero_add] at h1
      exact h1.trans (congrArg (fun r => _ • (_ * Pauli.toMatrix (startOp b r)))
        startParity_near))
    (fun p => by
      have h1 := hL 2 p
      rw [endOp_outcome, map_one, Matrix.one_mul] at h1
      exact eq_sgn_smul h1)
    (isSign_startOp _ _) (isSign_startOp _ _) (startOp_mul_comm _ _ _) (startOp_mul_comm _ _ _)
    (preserved_mul_seam hk) ψ (o + corr 2)
  have hcond : ∀ x c o : F2, (x + c = o) = (x = o + c) := by decide
  have hideal : idealState (Pauli.toMatrix (startOp b.other obsParity))
      (Pauli.toMatrix (startOp b.other farParity)) (Pauli.toMatrix (startOp b obsParity))
      (Pauli.toMatrix (startOp b.other (startParity b.other m T (seamStart k)))) ψ =
      idealOutput b ψ :=
    idealState_congr (Fixes.mulVec_eq (by rw [add_comm]; exact h'.fixes_seam hk))
  rw [hideal] at key
  have hflip := congrArg (flipState (corr 0) (corr 1) corr') key
  rw [flipState_flipState, flipState_sum, sum_filter] at hflip
  refine Eq.trans (sum_congr rfl fun p _ => ?_) (hflip.trans ?_)
  · unfold branchState
    simp only [hcond]
    rfl
  · rw [add_assoc]
    rfl

/-! ### The noise of the open circuit -/

/-- The distribution of the faults of the open circuit: every operation fails with probability `p`,
by a uniformly random Pauli error. -/
noncomputable def openWeight (m T : ℕ) (p : ℝ) : Finset (openCircuit m T).Mech → ℝ :=
  (openCircuit m T).depolWeight (strength p p)

theorem isLocalStochastic_openWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (openWeight m T p) ((openCircuit m T).faultRate (strength p p)) :=
  (openCircuit m T).isLocalStochastic_depolWeight (strength_nonneg hp0 hp0)
    fun n => by unfold strength; split_ifs <;> linarith

/-- The faults of the open circuit are at most as likely as in the memory experiment of each
basis. -/
theorem isLocalStochastic_openWeight_circuit (a : CheckBasis) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (Loc := (circuit a m T).Mech) (openWeight m T p)
      ((circuit a m T).faultRate (strength p p)) := by
  refine (isLocalStochastic_openWeight hp0 hp1).mono fun μ => ?_
  by_cases h : μ.2.1 ∈ (openCircuit m T).ops μ.1
  · refine le_of_eq ?_
    unfold TimedCircuit.faultRate
    exact (ite_eq_left h).trans (ite_eq_left (mem_ops.2 ((mem_open_iff a).1 h).1)).symm
  · exact (ite_eq_right h).trans_le
      ((circuit a m T).faultRate_nonneg (strength_nonneg hp0 hp0) μ)

/-- Only operations of the open circuit fail. -/
theorem mem_ops_of_openWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hE : openWeight m T p E ≠ 0) :
    ∀ μ ∈ E, μ.2.1 ∈ (openCircuit m T).ops μ.1 := by
  intro μ hμ
  by_contra h
  have hw := isLocalStochastic_openWeight (m := m) (T := T) hp0 hp1
  have h1 := hw.sum_superset_le {μ}
  rw [prod_singleton, show (openCircuit m T).faultRate (strength p p) μ = 0 from ite_eq_right h]
    at h1
  have h2 := single_le_sum (f := openWeight m T p) (fun Φ _ => hw.nonneg Φ)
    (mem_filter.2 ⟨mem_univ E, singleton_subset_iff.2 hμ⟩)
  exact hE (le_antisymm (h2.trans h1) (hw.nonneg E))

theorem eventProb_surgeryRest_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hk : k < m)
    {dec : Decoder (surgeryProblem b.other m T k)} (hdec : IsSurgeryDecoder p dec) (j : Fin 3) :
    (eventProb (openWeight m T p) fun E => surgeryRest dec E j ≠ 0) ≤
      #(readVertices m T k j) * (5 * √(p * 980) ^ readDist m T k j / (1 - √(p * 980))) := by
  have hw := isLocalStochastic_openWeight_circuit (m := m) (T := T) b.other hp.le (by linarith)
  refine (eventProb_mono hw.nonneg fun E h => ?_).trans
    (eventProb_surgeryFail_le hp hp0 hk hw hdec j)
  rw [mulVec_add, add_comm]
  exact h

theorem eventProb_pairRest_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 4900) (hk : k < m)
    {dec : Decoder (pairProblem b m T hk)} (hdec : IsPairDecoder p dec) :
    (eventProb (openWeight m T p) fun E => pairRest dec E ≠ 0) ≤
      4 * (T + 2) * (m + 1) * √(p * 4900) ^ (m + 1) / (1 - √(p * 4900)) := by
  have hw := isLocalStochastic_openWeight_circuit (m := m) (T := T) b hp.le (by linarith)
  refine (eventProb_mono hw.nonneg fun E h => ?_).trans
    (eventProb_preservedFail_le hp hp0 hk hw hdec)
  rw [mulVec_add, add_comm]
  exact fun h0 => h (congrFun h0 0)

/-- **The probability of a logical failure** of the joint measurement: some flip remains after the
correction. -/
theorem eventProb_rest_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 4900) (hk : k < m)
    {dec : Decoder (surgeryProblem b.other m T k)} (hdec : IsSurgeryDecoder p dec)
    {dec' : Decoder (pairProblem b m T hk)} (hdec' : IsPairDecoder p dec') :
    (eventProb (openWeight m T p) fun E => ¬ (surgeryRest dec E = 0 ∧ pairRest dec' E = 0)) ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ (k + 1) / (1 - √(p * 980)) +
      5 * (T + 2) * (m + 1) * √(p * 980) ^ (m - k) / (1 - √(p * 980)) +
      (5 * (m + 1) * √(p * 980) ^ (T + 1) / (1 - √(p * 980)) +
        5 * (m + 1) * √(p * 980) ^ min (k + 1) (m - k) / (1 - √(p * 980))) +
      4 * (T + 2) * (m + 1) * √(p * 4900) ^ (m + 1) / (1 - √(p * 4900)) := by
  classical
  have hp2 : p < 1 / 980 := by linarith
  have hw := isLocalStochastic_openWeight (m := m) (T := T) hp.le (by linarith)
  refine (eventProb_le_sum hw.nonneg (univ : Finset (Fin 4))
    ![fun E => surgeryRest dec E 0 ≠ 0, fun E => surgeryRest dec E 1 ≠ 0,
      fun E => surgeryRest dec E 2 ≠ 0, fun E => pairRest dec' E ≠ 0]
    (fun E hE => ?_) (fun j _ => le_rfl)).trans ?_
  · by_contra hall
    push Not at hall
    refine hE ⟨funext fun j => ?_, not_not.1 (hall 3 (mem_univ _))⟩
    fin_cases j
    · exact not_not.1 (hall 0 (mem_univ _))
    · exact not_not.1 (hall 1 (mem_univ _))
    · exact not_not.1 (hall 2 (mem_univ _))
  · rw [Fin.sum_univ_four]
    exact add_le_add (add_le_add (add_le_add
      ((eventProb_surgeryRest_le hp hp2 hk hdec 0).trans (readVertices_patch_le hp2 hp 0))
      ((eventProb_surgeryRest_le hp hp2 hk hdec 1).trans (readVertices_patch_le hp2 hp 1)))
      ((eventProb_surgeryRest_le hp hp2 hk hdec 2).trans (readVertices_outcome_le hp2 hp)))
      (eventProb_pairRest_le hp hp0 hk hdec')

/-! ### The main theorem -/

/-- **The decoded output of merge and split**: the state of the register and of the two logical
qubits, averaged over the faults. -/
noncomputable def decodedOutput (p : ℝ) {hk : k < m} (dec : Decoder (surgeryProblem b.other m T k))
    (dec' : Decoder (pairProblem b m T hk)) (ψ : (Qubit m T → F2) → ℂ) :
    Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  ∑ E, (openWeight m T p E : ℂ) • decodedState dec dec' ψ E

theorem posSemidef_idealOutput : (registerState (idealOutput b ψ)).PosSemidef :=
  posSemidef_idealState

theorem trace_idealOutput (hψ : star ψ ⬝ᵥ ψ = 1) : (registerState (idealOutput b ψ)).trace = 1 :=
  trace_idealState (isSign_startOp _ _) (isSign_startOp _ _) (isSign_startOp _ _)
    (isSign_startOp _ _) hψ

/-- **The logical state after a joint measurement by merge and split** (circuit-level noise). Two
patches of distances `k + 1` and `m - k` are merged for `T + 1` rounds and split, and every
operation fails with probability `p < 1/4900`. For every state `ψ` of the two patches, the decoded
state of the two logical qubits together with the decoded outcome is within

* `5 (T + 2) (m + 1) (ρ ^ (k + 1) + ρ ^ (m - k)) / (1 - ρ)`, `ρ = √(980 p)`, for `Z₁` and `Z₂`, plus
* `5 (m + 1) (ρ ^ (T + 1) + ρ ^ min (k + 1) (m - k)) / (1 - ρ)`, for the outcome, plus
* `4 (T + 2) (m + 1) ρ' ^ (m + 1) / (1 - ρ')`, `ρ' = √(4900 p)`, for `X₁ X₂`,

of the output of an ideal measurement of `L₁ L₂` in the state `ψ`, in trace distance. -/
theorem traceDistance_decodedOutput_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 4900) (hk : k < m)
    {dec : Decoder (surgeryProblem b.other m T k)} (hdec : IsSurgeryDecoder p dec)
    {dec' : Decoder (pairProblem b m T hk)} (hdec' : IsPairDecoder p dec')
    (h : IsPreservedInput b m T k ψ) (h' : IsSurgeryInput b.other m T k ψ) :
    traceDistance (decodedOutput p dec dec' ψ) (registerState (idealOutput b ψ)) ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ (k + 1) / (1 - √(p * 980)) +
      5 * (T + 2) * (m + 1) * √(p * 980) ^ (m - k) / (1 - √(p * 980)) +
      (5 * (m + 1) * √(p * 980) ^ (T + 1) / (1 - √(p * 980)) +
        5 * (m + 1) * √(p * 980) ^ min (k + 1) (m - k) / (1 - √(p * 980))) +
      4 * (T + 2) * (m + 1) * √(p * 4900) ^ (m + 1) / (1 - √(p * 4900)) := by
  classical
  have hp1 : p ≤ 1 := by linarith
  have hw := isLocalStochastic_openWeight (m := m) (T := T) hp.le hp1
  have hE := fun E => decodedState_eq (E := E) dec dec' h h'
  refine (traceDistance_mixture_le hw.nonneg hw.sum_eq_one (fun E h0 => ?_) posSemidef_idealOutput
    (trace_idealOutput h.norm) (fun E => ¬ (surgeryRest dec E = 0 ∧ pairRest dec' E = 0))
    fun E h0 hgood => ?_).trans ?_
  · rw [hE E (mem_ops_of_openWeight hp.le hp1 h0)]
    exact ⟨posSemidef_shiftState posSemidef_idealOutput _ _ _ _,
      (trace_shiftState _ _ _ _ _).trans (trace_idealOutput h.norm)⟩
  · obtain ⟨h1, h2⟩ := not_not.1 hgood
    rw [hE E (mem_ops_of_openWeight hp.le hp1 h0), h1, h2]
    exact shiftState_zero _
  · rw [sum_filter_eq_eventProb]
    exact eventProb_rest_le hp hp0 hk hdec hdec'

end FowlerCircuit

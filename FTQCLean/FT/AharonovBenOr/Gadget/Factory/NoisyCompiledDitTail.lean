/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CompiledDitTail
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionColumnRecovery

/-!
# Located output of a noisy appended dit half

Here the preceding dit and phase halves are clean. A fault in the appended
circuit can leave a physical error even when the earlier reports are clean.
The conclusion retains the error sector instead of applying an ideal decoder.
-/

open Matrix Finset
open scoped Matrix

namespace FTQCLean.AharonovBenOr.FactoryNoisyCompiledDitTail

open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault RecoveryFaultSets
open RecoveryFaultLocations CompiledRecoveryAttachment
open FactoryActiveExtraction FactoryCompiledDitTail FactoryTerminalWeylBudget
open FactoryPhaseSUMCompleteness FactoryDecodedTailCompleteness RecoveryResourceBoundary
open FTQCLean.RecordedKraus FTQCLean.CircuitGram
open QuantumCircuit AddressedFaultSupport FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => Word I p
local notation "In" => Input I p
local notation "Out" => Output I p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Joint" => R × W → ℂ

/-- On an output with its physical bank sliced off, the amplitudes of different
data Weyls can still interfere. The reference is not sliced. -/
noncomputable def dataSector (D : Finset I) (v : Joint) : Submodule ℂ Joint :=
  Submodule.span ℂ {w | ∃ a z : W,
    wordSupport a ⊆ D ∧ wordSupport z ⊆ D ∧ w = dataWeyl a z v}

omit [DecidableEq I] in
theorem dataWeyl_mem_dataSector (D : Finset I) (v : Joint) (a z : W)
    (ha : wordSupport a ⊆ D) (hz : wordSupport z ⊆ D) :
    dataWeyl a z v ∈ dataSector D v :=
  Submodule.subset_span ⟨a, z, ha, hz, rfl⟩

theorem ditBank_mem_dataSector (D : Finset I) (v : Joint) (u : Env)
    (w : R × Out → ℂ) (hw : w ∈ weylSetSpan D v) :
    ditBank u w ∈ dataSector D v := by
  change w ∈ (dataSector D v).comap (ditBank u)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  change ditBank u (dataSpectator (dataWeyl a z v) η) ∈ dataSector D v
  rw [ditBank_dataSpectator]
  exact (dataSector D v).smul_mem _ (dataWeyl_mem_dataSector D v a z ha hz)

/-- The supplied-target block evaluates the actual chronological matrices.
No data-dependent promise is used in defining this linear map. -/
noncomputable def historyDit {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) (b : W) :
    Joint →ₗ[ℂ] (R × Out → ℂ) :=
  runHalfInput C b (evalHistory H.steps) (evalHistory T.steps)

theorem historyDit_mem_weylSetSpan {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) (b : W)
    (hH : H.coordinates.card ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C) :
    historyDit H T b v ∈ weylSetSpan (H.coordinates ∪ T.coordinates) v := by
  have hBudget : phaseBudget H.coordinates (0 : W) ≤ q := by
    simpa [phaseBudget, wordSupport] using hH
  have he := runHalfInput_weyl C 0 0 b (evalHistory H.steps) (evalHistory T.steps) v hv
  simp only [dataWeyl_zero] at he
  unfold historyDit
  rw [he]
  have h := extraction_tail_recovered_coherent H T 0 b hBudget hC
    (fun y => v (y.1, y.2.val))
  simpa only [extendCode_restrict C v hv] using h

/-- The prior clean two halves with both actual physical banks kept.
The fault in the appended half is not charged to this prefix. -/
noncomputable def cleanPrefixBank (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W) (u : Banks) :
    Joint →ₗ[ℂ] Joint :=
  (phaseBank sZ D qZ c bZ u).comp (ditRun p sX C qX bX)

theorem cleanPrefixBank_shift_eq (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ e : W) (u : Banks) (he : hammingNorm e ≤ qX)
    (hC : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    cleanPrefixBank sX sZ C D qX qZ c bX bZ u (dataWeyl e 0 v) =
      (idealSpectator C qX e bX u.1 * idealSpectator D qZ 0 bZ u.2) • v := by
  have hX := ditRun_weyl p sX C qX e 0 bX he hC v hv
  let ηX := idealSpectator C qX e bX
  let ηZ := idealSpectator D qZ 0 bZ
  have hX' : ditRun p sX C qX bX (dataWeyl e 0 v) = dataSpectator v ηX := by
    simpa only [dataWeyl_zero] using hX
  have hZ := phaseRun_weyl p sZ D qZ c 0 0 bZ (by simp [hammingNorm]) hD
    (attachEarlier v ηX) (attachEarlier_rotated_support p D c v ηX hvF)
  have hshift : weightedFourierPhaseShift p c 0 = 0 := by
    funext i
    simp [weightedFourierPhaseShift]
  simp only [dataWeyl_zero, hshift, dotProduct_zero, AddChar.map_zero_eq_one, one_smul] at hZ
  change bankSlice u (phaseRun p sZ D qZ c bZ (keepEarlierPorts (ditRun p sX C qX bX
    (dataWeyl e 0 v)))) = _
  have hkeep : keepEarlierPorts (dataSpectator v ηX) = attachEarlier v ηX := by
    simpa only [dataWeyl_zero] using keepEarlierPorts_dataWeyl 0 0 v ηX
  rw [hX', hkeep, hZ, bothSpectators_product]
  change bankKet (bothSpectators v (fun u => ηX u.1 * ηZ u.2)) u = _
  rw [bankKet_both]

theorem cleanPrefixBank_eq (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W) (u : Banks)
    (hC : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    cleanPrefixBank sX sZ C D qX qZ c bX bZ u v =
      (idealSpectator C qX 0 bX u.1 * idealSpectator D qZ 0 bZ u.2) • v := by
  simpa only [dataWeyl_zero] using
    cleanPrefixBank_shift_eq sX sZ C D qX qZ c bX bZ 0 u
      (by simp) hC hD v hv hvF

/-- The physical branch of the clean prefix followed by the noisy appended
dit half. The output retains the complete final bank before slicing. -/
noncomputable def appendedHistory {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) : Joint →ₗ[ℂ] (R × Out → ℂ) :=
  (historyDit H T b).comp (cleanPrefixBank sX sZ C D qX qZ c bX bZ u)

/-- A fault in the appended half may alter its bank, but cannot force the
data outside the located Weyl sector. In a single-fault rectangle the
caller charges this branch instead of the earlier active SUM fault. -/
theorem appendedHistory_mem_weylSetSpan {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks)
    (hH : H.coordinates.card ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    appendedHistory H T sX sZ D qX qZ c bX bZ b u v ∈
      weylSetSpan (H.coordinates ∪ T.coordinates) v := by
  simp only [appendedHistory, LinearMap.comp_apply,
    cleanPrefixBank_eq sX sZ C D qX qZ c bX bZ u hX hZ v hv hvF, map_smul]
  exact (weylSetSpan _ v).smul_mem _ (historyDit_mem_weylSetSpan H T b hH hC v hv)

/-- No raw transcript is assumed correct: this projects the actual bank,
not the bank predicted by the fault-free circuit. -/
theorem appendedHistory_bank_mem_dataSector {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (w : Env)
    (hH : H.coordinates.card ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    ditBank w (appendedHistory H T sX sZ D qX qZ c bX bZ b u v) ∈
      dataSector (H.coordinates ∪ T.coordinates) v :=
  ditBank_mem_dataSector _ v w _
    (appendedHistory_mem_weylSetSpan H T sX sZ D qX qZ c bX bZ b u
      hH hC hX hZ v hv hvF)

/-- Attaching a prepared reserve is an input isometry. It restricts
columns, not rows, of each actual terminal operator. -/
noncomputable def reserveColumns (b : W) (T : KrausFamily Out Out) : KrausFamily In Out :=
  ⟨T.Index, fun t => (T.op t).submatrix id (attachTail b)⟩

theorem reserveColumns_isTP (b : W) (T : KrausFamily Out Out) (hT : T.IsTP) :
    (reserveColumns b T).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  have h : (reserveColumns b T).effect = T.effect.submatrix (attachTail b) (attachTail b) := by
    have hterm (t : T.Index) :
        ((T.op t).submatrix id (attachTail b))ᴴ * (T.op t).submatrix id (attachTail b) =
          ((T.op t)ᴴ * T.op t).submatrix (attachTail b) (attachTail b) := by
      rw [Matrix.conjTranspose_submatrix]
      exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl Out) _
    ext i j
    simp only [KrausFamily.effect, reserveColumns, Matrix.sum_apply, hterm,
      Matrix.submatrix_apply]
    rfl
  rw [h, KrausFamily.isTP_iff_effect_eq_one.mp hT]
  ext i j
  simp [Matrix.one_apply, (attachTail_injective p b).eq_iff]

section Gram

variable [Fintype R]

/-- Terminal alternatives may depend on the earlier extraction alternative.
No independence between the two families is needed. Each conditional
family must itself be complete. -/
theorem runHalfInput_conditional_sum_dot (C : LinearCode Dit I) (b : W)
    (A : KrausFamily In In) (hA : A.IsTP)
    (T : A.Index → KrausFamily Out Out) (hT : ∀ a, (T a).IsTP) (v w : Joint) :
    let B := fun a (t : (T a).Index) => runHalfInput C b (A.op a) ((T a).op t)
    (∑ a : A.Index, ∑ t : (T a).Index, star (B a t v) ⬝ᵥ B a t w) = star v ⬝ᵥ w := by
  intro B
  let l (u : Joint) (r : R) : In → ℂ := fun z => loadTargets u (uniformBank C) (r, z)
  let k (a : A.Index) (t : (T a).Index) (r : R) (y : Out) :=
    star (B a t v (r, y)) * B a t w (r, y)
  change (∑ a : A.Index, ∑ t : (T a).Index, ∑ z : R × Out, k a t z.1 z.2) = _
  have hproduct (a : A.Index) (t : (T a).Index) :
      (∑ z : R × Out, k a t z.1 z.2) = ∑ r : R, ∑ y : Out, k a t r y :=
    Fintype.sum_prod_type (fun z : R × Out => k a t z.1 z.2)
  have hrow (a : A.Index) (r : R) :
      (∑ t : (T a).Index, ∑ y : Out, k a t r y) =
        star (A.op a *ᵥ l v r) ⬝ᵥ (A.op a *ᵥ l w r) := by
    let S := reserveColumns b (T a)
    have hentry (u : Joint) (t : (T a).Index) (y : Out) :
        B a t u (r, y) = (S.op t *ᵥ (A.op a *ᵥ l u r)) y := by
      change B a t u (r, y) = (((T a).op t).submatrix id (attachTail b) *ᵥ
        (A.op a *ᵥ l u r)) y
      rw [Matrix.mulVec_mulVec]
      exact runHalfInput_matrix C b (A.op a) ((T a).op t) u r y
    simp only [k, hentry]
    change (∑ t : S.Index, star (S.op t *ᵥ (A.op a *ᵥ l v r)) ⬝ᵥ
      (S.op t *ᵥ (A.op a *ᵥ l w r))) = _
    exact kraus_sum_dot S (reserveColumns_isTP b (T a) (hT a)) _ _
  calc
    _ = ∑ a : A.Index, ∑ r : R, ∑ t : (T a).Index, ∑ y : Out, k a t r y := by
      simp only [hproduct]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ r : R, ∑ x : W, star (v (r, x)) * w (r, x) := by
      simp_rw [hrow]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun r _ =>
        (kraus_sum_dot A hA (l v r) (l w r)).trans (loadTargets_dot p C v w r))
    _ = _ := (Fintype.sum_prod_type (fun z : R × W => star (v z) * w z)).symm

/-- Independently of the sector bound, keeping every bank alternative gives
a complete mixed Gram instrument for the clean prefix and both sets of
physical Kraus alternatives. An earlier bank can select the actual
channel, but that channel must be complete at that bank. -/
theorem appendedBanks_conditional_sum_dot (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ b : W)
    (A : Banks → KrausFamily In In) (hA : ∀ u, (A u).IsTP)
    (T : ∀ u, (A u).Index → KrausFamily Out Out) (hT : ∀ u a, (T u a).IsTP)
    (v w : Joint) :
    let B := fun (u : Banks) (a : (A u).Index) (t : (T u a).Index) (z : Env) (v₀ : Joint) =>
      ditBank z (runHalfInput C b ((A u).op a) ((T u a).op t)
        (cleanPrefixBank sX sZ C D qX qZ c bX bZ u v₀))
    (∑ u : Banks, ∑ a : (A u).Index, ∑ t : (T u a).Index, ∑ z : Env,
      star (B u a t z v) ⬝ᵥ B u a t z w) = star v ⬝ᵥ w := by
  intro B
  let P := fun u : Banks => cleanPrefixBank (R := R) sX sZ C D qX qZ c bX bZ u
  calc
    _ = ∑ u : Banks, star (P u v) ⬝ᵥ P u w := by
      apply Finset.sum_congr rfl
      intro u _
      change (∑ a : (A u).Index, ∑ t : (T u a).Index, ∑ z : Env,
        star (ditBank z (runHalfInput C b ((A u).op a) ((T u a).op t) (P u v))) ⬝ᵥ
          ditBank z (runHalfInput C b ((A u).op a) ((T u a).op t) (P u w))) = _
      simp_rw [ditBank_sum_dot]
      exact runHalfInput_conditional_sum_dot C b (A u) (hA u) (T u) (hT u) (P u v) (P u w)
    _ = star (ditRun p sX C qX bX v) ⬝ᵥ ditRun p sX C qX bX w :=
      FactoryDitSUMCompleteness.phaseBank_sum_dot sZ D qZ c bZ _ _
    _ = _ := ditRun_dot p sX C qX bX v w

end Gram

/-- Evaluation certificates tie the complete families to the specified
chronological extraction and correction schedules. Indices are unchanged
by this certification, including the conditioning on earlier banks. -/
structure AppendedHistories (s : Schedule I) (C : LinearCode Dit I) (q : ℕ)
    (waits : List (PrivateReports.Site I p)) where
  extraction : Banks → KrausFamily In In
  terminal : ∀ u, (extraction u).Index → KrausFamily Out Out
  extractHistory : ∀ u, (extraction u).Index → ExtractionHistory s p
  terminalHistory : ∀ u (a : (extraction u).Index), (terminal u a).Index →
    TailHistory C q s.order waits
  extract_eval : ∀ u a, (extraction u).op a = evalHistory (extractHistory u a).steps
  terminal_eval : ∀ u a t, (terminal u a).op t = evalHistory (terminalHistory u a t).steps
  extract_tp : ∀ u, (extraction u).IsTP
  terminal_tp : ∀ u a, (terminal u a).IsTP

/-- Full bank slice of a certified instrument; no comparison with an
idealized transcript occurs in the index. -/
noncomputable def AppendedHistories.branch {s : Schedule I} {C : LinearCode Dit I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)} (L : AppendedHistories s C q waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (a : (L.extraction u).Index)
    (t : (L.terminal u a).Index) (z : Env) : Joint →ₗ[ℂ] Joint :=
  (ditBank z).comp
    ((runHalfInput C b ((L.extraction u).op a) ((L.terminal u a).op t)).comp
      (cleanPrefixBank sX sZ C D qX qZ c bX bZ u))

theorem AppendedHistories.branch_certified {s : Schedule I} {C : LinearCode Dit I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)} (L : AppendedHistories s C q waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (a : (L.extraction u).Index)
    (t : (L.terminal u a).Index) (z : Env) (v : Joint) :
    L.branch sX sZ D qX qZ c bX bZ b u a t z v =
      ditBank z (appendedHistory (L.extractHistory u a) (L.terminalHistory u a t)
        sX sZ D qX qZ c bX bZ b u v) := by
  simp only [branch, LinearMap.comp_apply, L.extract_eval, L.terminal_eval,
    appendedHistory, historyDit]

theorem AppendedHistories.sum_dot [Fintype R] {s : Schedule I}
    {C : LinearCode Dit I} {q : ℕ} {waits : List (PrivateReports.Site I p)}
    (L : AppendedHistories s C q waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (v w : Joint) :
    let B := L.branch sX sZ D qX qZ c bX bZ b
    (∑ u : Banks, ∑ a : (L.extraction u).Index, ∑ t : (L.terminal u a).Index, ∑ z : Env,
      star (B u a t z v) ⬝ᵥ B u a t z w) = star v ⬝ᵥ w :=
  appendedBanks_conditional_sum_dot sX sZ C D qX qZ c bX bZ b
    L.extraction L.extract_tp L.terminal L.terminal_tp v w

/-- Every branch of the same complete instrument lands in its own
located sector. Extracting a common location budget across stages is a
separate obligation; no two individually charged faults are combined. -/
theorem AppendedHistories.branch_mem_dataSector {s : Schedule I}
    {C : LinearCode Dit I} {q : ℕ} {waits : List (PrivateReports.Site I p)}
    (L : AppendedHistories s C q waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (a : (L.extraction u).Index)
    (t : (L.terminal u a).Index) (z : Env)
    (hH : (L.extractHistory u a).coordinates.card ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    L.branch sX sZ D qX qZ c bX bZ b u a t z v ∈
      dataSector
        ((L.extractHistory u a).coordinates ∪ (L.terminalHistory u a t).coordinates) v := by
  rw [L.branch_certified]
  exact appendedHistory_bank_mem_dataSector (L.extractHistory u a) (L.terminalHistory u a t)
    sX sZ D qX qZ c bX bZ b u z hH hC hX hZ v hv hvF

end FTQCLean.AharonovBenOr.FactoryNoisyCompiledDitTail

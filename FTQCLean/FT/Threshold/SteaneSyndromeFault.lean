/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneSyndrome

/-!
# One faulty location in a data-coupled syndrome measurement

For an accepted factory record, the candidate is coupled on its resident block. During
the 19 factory clocks the data wait. A parallel H (bit check) or wait (phase check)
on the candidate, seven parallel pair gates, and simultaneous data waits and destructive
readout complete the circuit. The phase check takes single-qubit X readout as a primitive.
-/

open Matrix Finset Steane713.Ancilla
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome

private noncomputable def extraction (a : Axis) (m : Word) : State →ₗ[ℂ] Ket where
  toFun w := measure a m (cells (gate a *ᵥ w))
  map_add' u v := by
    rw [Matrix.mulVec_add]
    change (∑ y : Word, bra a m y • (Ancilla.read y (cells (gate a *ᵥ u)) +
      Ancilla.read y (cells (gate a *ᵥ v)))) = _
    simp only [smul_add, Finset.sum_add_distrib, measure]
  map_smul' c u := by
    rw [Matrix.mulVec_smul]
    change (∑ y : Word, bra a m y • (c • Ancilla.read y (cells (gate a *ᵥ u)))) = _
    simp only [smul_comm (bra a m _) c, ← Finset.smul_sum, measure, RingHom.id_apply]

noncomputable def dataMap (a : Axis) (m : Word) (v : Ket) : Ket →ₗ[ℂ] Ket :=
  (extraction a m).comp
    ({ toFun := fun d => tensorBlock d v
       map_add' := fun _ _ => funext fun _ => add_mul ..
       map_smul' := fun _ _ => funext fun _ => mul_assoc .. } : Ket →ₗ[ℂ] State)

noncomputable def ancMap (a : Axis) (m : Word) (d : Ket) : Ket →ₗ[ℂ] Ket :=
  (extraction a m).comp
    ({ toFun := tensorBlock d
       map_add' := fun _ _ => funext fun _ => mul_add ..
       map_smul' := fun _ _ => funext fun _ => mul_left_comm .. } : Ket →ₗ[ℂ] State)

theorem dataMap_apply (a : Axis) (m : Word) (d v : Ket) :
    dataMap a m v d = branch a m d v := by
  unfold dataMap extraction branch
  rfl

theorem ancMap_apply (a : Axis) (m : Word) (d v : Ket) :
    ancMap a m d v = branch a m d v := by
  unfold ancMap extraction branch
  rfl

/-- All weight-at-most-one errors acting on the *same* data ket. -/
noncomputable def errorSpan (ψ : Ket) : Submodule ℂ Ket :=
  Submodule.span ℂ {d | ∃ P : Pauli Wire, P.weight ≤ 1 ∧ act P ψ = d}

theorem act_mem {P : Pauli Wire} (hP : P.weight ≤ 1) (ψ : Ket) : act P ψ ∈ errorSpan ψ :=
  Submodule.subset_span ⟨P, hP, rfl⟩

theorem self_mem (ψ : Ket) : ψ ∈ errorSpan ψ := by
  simpa [act] using act_mem (P := 1) (by simp) ψ

theorem errorSpan_le_filter {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    errorSpan ψ ≤ code.errorSpace 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨P, hP, rfl⟩
  exact StabCode.toMatrix_mulVec_mem_errorSpace hP hψ

theorem local_act_mem {A : Matrix Word Word ℂ} {i : Wire} (h : ManyBody.IsSupportedOn A {i})
    (ψ : Ket) : A *ᵥ ψ ∈ errorSpan ψ := by
  have hA := h.mem_weightAtMostOperators (show ({i} : Finset Wire).card ≤ 1 by simp)
  rw [← Pauli.span_toMatrix_weight_le] at hA
  clear h
  induction hA using Submodule.span_induction with
  | mem _ hh => obtain ⟨P, hP, rfl⟩ := hh; exact act_mem hP ψ
  | zero => simp
  | add _ _ _ _ hu hv => simpa [Matrix.add_mulVec] using (errorSpan ψ).add_mem hu hv
  | smul c _ _ hu => simpa [Matrix.smul_mulVec] using (errorSpan ψ).smul_mem c hu

theorem act_normal (P : Pauli Wire) (ψ : Ket) :
    act P ψ = (Complex.I ^ P.phase.val) • act (xz P.x P.z) ψ := by
  have h := GenPauli.eq_scalar_mul_ofX_mul_ofZ P
  rw [mul_assoc] at h
  conv_lhs => rw [act, h, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mulVec]

private theorem weight_normal (P : Pauli Wire) : (xz P.x P.z).weight = P.weight := by
  simp only [GenPauli.weight_eq_card_support]
  apply congrArg Finset.card
  ext i
  simp [GenPauli.mem_support, xz]

/-- Extend checks on the Pauli basis to arbitrary local operators and coherent error spans. -/
theorem map_errorSpan {L : Ket →ₗ[ℂ] Ket} {ψ : Ket} {T : Submodule ℂ Ket}
    (h : ∀ x z, (xz x z).weight ≤ 1 → L (act (xz x z) ψ) ∈ T) {d : Ket}
    (hd : d ∈ errorSpan ψ) : L d ∈ T := by
  change d ∈ T.comap L
  apply (Submodule.span_le.mpr ?_ : errorSpan ψ ≤ T.comap L) hd
  rintro _ ⟨P, hP, rfl⟩
  change L (act P ψ) ∈ T
  rw [act_normal, map_smul]
  exact T.smul_mem _ (h _ _ ((weight_normal P).le.trans hP))

/-- An ideal check on data with a coherent one-site input error preserves the one-error
span on every record. The stronger basis-state equality is `ideal_record`. -/
theorem ideal_preserves (a : Axis) (m : Word) {ψ d : Ket} (hψ : ψ ∈ code.codeSpace)
    (hd : d ∈ errorSpan ψ) : branch a m d (ancilla a) ∈ errorSpan ψ := by
  apply map_errorSpan (L := dataMap a m (ancilla a)) (ψ := ψ) _ hd
  intro x z h
  rw [dataMap_apply, ideal_record _ _ _ _ hψ]
  split_ifs
  · exact (errorSpan ψ).smul_mem _ (act_mem h ψ)
  · exact (errorSpan ψ).zero_mem

theorem wt_left_right (x z : Word) :
    (Pauli.ofX x : Pauli Wire).weight ≤ (xz x z).weight ∧
    (Pauli.ofZ z : Pauli Wire).weight ≤ (xz x z).weight := by
  simp only [GenPauli.weight_eq_card_support]
  constructor <;> apply Finset.card_le_card <;> intro j hj <;>
    simp_all [GenPauli.mem_support, xz]

/-- A single-error ancilla can propagate to at most one data wire, for every raw record.
The two cases copy only its Z or X component respectively. -/
theorem ancilla_fault (a : Axis) (m : Word) {ψ v : Ket} (hψ : ψ ∈ code.codeSpace)
    (hv : v ∈ errorSpan (ancilla a)) : branch a m ψ v ∈ errorSpan ψ := by
  apply map_errorSpan (L := ancMap a m ψ) _ hv
  intro x z h
  have hp := propagated a hψ 0 0 x z
  simp only [xz, GenPauli.ofX_zero, GenPauli.ofZ_zero, one_mul, mul_one, act,
    map_one, Matrix.one_mulVec] at hp
  rw [ancMap_apply, branch, hp]
  cases a <;> simp only [zero_add, add_zero, cells_product, measure_product]
  · exact (errorSpan ψ).smul_mem _ (act_mem ((wt_left_right x z).2.trans h) ψ)
  · exact (errorSpan ψ).smul_mem _ (act_mem ((wt_left_right x z).1.trans h) ψ)

/-- The physical change of ancilla basis, performed on the resident candidate. -/
noncomputable def basis : Axis → Ket →ₗ[ℂ] Ket
  | .bit => H.mulVecLin
  | .phase => LinearMap.id

theorem basis_ideal (a : Axis) : basis a zeroKet = ancilla a := by
  cases a
  · exact H_zero
  · rfl

theorem basis_fault (a : Axis) {v : Ket} (hv : v ∈ oneError) :
    basis a v ∈ errorSpan (ancilla a) := by
  cases a with
  | phase => exact hv
  | bit =>
    apply map_errorSpan (L := H.mulVecLin) (ψ := zeroKet) _ hv
    intro x z hw
    let P := PauliAut.transversalH Wire (xz x z)
    have heq : H *ᵥ act (xz x z) zeroKet = act P plusKet := by
      rw [act, Matrix.mulVec_mulVec, Clifford.transversalH_mul_toMatrix, ← Matrix.mulVec_mulVec,
        H_zero]
    have hwt : P.weight = (xz x z).weight := by
      simp only [GenPauli.weight_eq_card_support]
      apply congrArg Finset.card
      ext i
      simp [P, GenPauli.mem_support, Pauli.transversalHFun, or_comm]
    change H *ᵥ act (xz x z) zeroKet ∈ errorSpan plusKet
    rw [heq]
    exact act_mem (hwt.le.trans hw) plusKet

/-- The raw branch obtained by measuring after a local deviation on one interacting pair. -/
noncomputable def afterPair (a : Axis) (m : Word) (i : Wire) (F : Matrix Cell Cell ℂ)
    (ψ v : Ket) : Ket := measure a m (pairAt i F (cells (gate a *ᵥ tensorBlock ψ v)))

/-- Even a coherent two-qubit CNOT fault induces a single matrix on the *specified*
data site for a fixed raw record. The same matrix works on every logical input. -/
theorem pair_effective (a : Axis) (m : Word) (i : Wire) (F : Matrix Cell Cell ℂ) :
    ∃ K : Matrix Word Word ℂ, ManyBody.IsSupportedOn K {i} ∧
      ∀ ψ ∈ code.codeSpace, afterPair a m i F ψ (ancilla a) = K *ᵥ ψ := by
  choose A hA h using read_pair_product (ancilla a) i F
  refine ⟨∑ y, bra a m y • A y, ?_, ?_⟩
  · exact (ManyBody.supportedOperators (fun _ : Wire => F2) {i}).sum_mem fun y _ => (hA y).smul _
  · intro ψ hψ
    simp only [afterPair, gate_clean a hψ, cells_product, measure, h, Matrix.sum_mulVec,
      Matrix.smul_mulVec]

theorem pair_fault (a : Axis) (m : Word) (i : Wire) (F : Matrix Cell Cell ℂ)
    {ψ : Ket} (hψ : ψ ∈ code.codeSpace) : afterPair a m i F ψ (ancilla a) ∈ errorSpan ψ := by
  obtain ⟨K, hK, h⟩ := pair_effective a m i F
  rw [h ψ hψ]
  exact local_act_mem hK ψ

/-- One complete factory attempt on its two blocks with the data waiting. The conversion
clock applies H or identity in parallel. A single-qubit readout deviation acts directly
before the specified basis measurement. -/
inductive FaultSite
  | factory (l : Ancilla.Location)
  | dataWait (clock : Fin 19) (i : Wire)
  | conversion (onAncilla : Bool) (i : Wire)
  | coupling (i : Wire)
  | readout (onAncilla : Bool) (i : Wire)
  deriving DecidableEq, Fintype

def Local (i : Wire) := {A : Matrix Word Word ℂ // ManyBody.IsSupportedOn A {i}}

def FaultSite.Error : FaultSite → Type
  | .factory l => l.Error
  | .dataWait _ i | .conversion _ i => Local i
  | .coupling _ => Matrix Cell Cell ℂ
  | .readout _ _ => Matrix F2 F2 ℂ

set_option maxRecDepth 100000 in
theorem faultSite_count : Fintype.card FaultSite = 409 := by decide

open Kronecker in
/-- Keep the factory record and syndrome record separately. An ideal factory contributes
`zeroKet r` to each subsequent branch by `Ancilla.idealBranch_eq`. -/
noncomputable def faulty (a : Axis) (r m : Word) (ψ : Ket) : (l : FaultSite) → l.Error → Ket
  | .factory l, F => branch a m ψ (basis a (faultBranch r l F))
  | .dataWait _ _, F | .conversion false _, F =>
    zeroKet r • branch a m (F.val *ᵥ ψ) (ancilla a)
  | .conversion true _, F => zeroKet r • branch a m ψ (F.val *ᵥ ancilla a)
  | .coupling i, F => zeroKet r • afterPair a m i F ψ (ancilla a)
  | .readout false i, F => zeroKet r • afterPair a m i (F ⊗ₖ 1) ψ (ancilla a)
  | .readout true i, F => zeroKet r • afterPair a m i (1 ⊗ₖ F) ψ (ancilla a)

/-- Clean data, one internal fault, and arbitrary raw syndrome. This is conditional only
on the verifier actually accepting the separately retained factory record. -/
theorem internal_one_fault (a : Axis) {r : Word} (hr : accepts r = true) (m : Word)
    {ψ : Ket} (hψ : ψ ∈ code.codeSpace) (l : FaultSite) (F : l.Error) :
    faulty a r m ψ l F ∈ errorSpan ψ := by
  cases l with
  | factory l => exact ancilla_fault _ _ hψ (basis_fault _ (accepted_one_fault hr l F))
  | dataWait _ _ =>
    exact (errorSpan ψ).smul_mem _ (ideal_preserves _ _ hψ (local_act_mem F.property _))
  | conversion b i =>
    cases b
    · exact (errorSpan ψ).smul_mem _ (ideal_preserves _ _ hψ (local_act_mem F.property _))
    · exact (errorSpan ψ).smul_mem _ (ancilla_fault _ _ hψ (local_act_mem F.property _))
  | coupling i => exact (errorSpan ψ).smul_mem _ (pair_fault _ _ i _ hψ)
  | readout b i =>
    cases b <;> exact (errorSpan ψ).smul_mem _ (pair_fault _ _ i _ hψ)

/-- A final physical bit flip can create a nonzero report on clean data. The raw
singleton record has exactly the indicated amplitude and leaves the logical ket intact. -/
theorem flipped_bit_readout (r : Word) (i : Wire) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    faulty .bit r (Pi.single i 1) ψ (.readout true i)
      (Matrix.of fun a b : F2 => if b = a + 1 then (1 : ℂ) else 0) =
        (zeroKet r * (1 / 4 : ℂ)) • ψ ∧ report (Pi.single i 1) ≠ 0 := by
  constructor
  · simp only [faulty, afterPair, gate_clean _ hψ, cells_product, measure, bra, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, read_target_op,
      Matrix.of_apply, Pi.single_eq_same, F2.add_self, ite_mul, one_mul, zero_mul]
    have hz : Function.update (Pi.single i (1 : F2)) i 0 = (0 : Word) := by
      ext j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
    simp [hz, ancilla, plusKet_apply, smul_smul]
  · revert i
    decide

/-- If a factory uses two parallel attempts, the coupling can target the resident block
specified by the first-success label. Both possible labels give the same support bound. -/
theorem selected_candidate (a : Axis) (m : Word) {ψ : Ket} (hψ : ψ ∈ code.codeSpace)
    (p q : Attempt) (r s : Word) (budget : p = .ideal ∨ q = .ideal)
    (nonzero : product (p.output r) (q.output s) ≠ 0) :
    (firstAccepted r s = some false ∧ branch a m ψ (basis a (p.output r)) ∈ errorSpan ψ) ∨
    (firstAccepted r s = some true ∧ branch a m ψ (basis a (q.output s)) ∈ errorSpan ψ) := by
  rcases two_attempts_first_success p q r s budget nonzero with ⟨h, hp⟩ | ⟨h, hq⟩
  · exact Or.inl ⟨h, ancilla_fault _ _ hψ (basis_fault _ hp)⟩
  · exact Or.inr ⟨h, ancilla_fault _ _ hψ (basis_fault _ hq)⟩

/-- Fixed matrix blocks of a joint local fault can be contracted with arbitrary environment
amplitudes at that same site, separately for each output environment index and record. -/
theorem internal_with_environment {I O : Type*} [Fintype I] (a : Axis) {r : Word}
    (hr : accepts r = true) (m : Word) {ψ : Ket} (hψ : ψ ∈ code.codeSpace)
    (l : FaultSite) (F : O → I → l.Error) (η : I → ℂ) (o : O) :
    (∑ i, η i • faulty a r m ψ l (F o i)) ∈ errorSpan ψ :=
  (errorSpan ψ).sum_mem fun _ _ => (errorSpan ψ).smul_mem _ (internal_one_fault a hr m hψ l _)

theorem branch_smul (a : Axis) (m : Word) (c : ℂ) (d v : Ket) :
    branch a m (c • d) v = c • branch a m d v := (dataMap a m v).map_smul c d

private theorem afterPair_smul (a : Axis) (m : Word) (i : Wire) (F : Matrix Cell Cell ℂ)
    (c : ℂ) (d v : Ket) : afterPair a m i F (c • d) v = c • afterPair a m i F d v := by
  have ht : tensorBlock (c • d) v = c • tensorBlock d v := funext fun _ => mul_assoc ..
  have hp (w : JointKet) : pairAt i F (c • w) = c • pairAt i F w := by
    funext p
    simp only [pairAt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm ..
  have hc (w : State) : cells (c • w) = c • cells w := rfl
  have hr (y : Word) (w : JointKet) : Ancilla.read y (c • w) = c • Ancilla.read y w := rfl
  simp only [afterPair, ht, Matrix.mulVec_smul, hc, hp, measure, hr,
    smul_comm (bra a m _) c, ← Finset.smul_sum]

theorem faulty_smul (a : Axis) (r m : Word) (c : ℂ) (d : Ket) (l : FaultSite) (F : l.Error) :
    faulty a r m (c • d) l F = c • faulty a r m d l F := by
  cases l with
  | factory => exact branch_smul ..
  | dataWait => simp only [faulty, Matrix.mulVec_smul, branch_smul, smul_comm (zeroKet r) c]
  | conversion b i =>
    cases b <;> simp [faulty, Matrix.mulVec_smul, branch_smul, smul_comm (zeroKet r) c]
  | coupling i =>
    change zeroKet r • afterPair a m i F (c • d) (ancilla a) = _
    rw [afterPair_smul a m i F c d (ancilla a), smul_comm (zeroKet r) c]
    rfl
  | readout b i => cases b <;> simp only [faulty, afterPair_smul, smul_comm (zeroKet r) c]

end Steane713.Syndrome

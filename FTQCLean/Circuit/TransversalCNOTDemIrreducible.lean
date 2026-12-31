/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Fintype.FinThree
import FTQCLean.Circuit.TransversalCNOTDem

/-!
# Irreducibility of weight-3 readout hyperedges in the transversal CNOT detector model

`FTQCLean.Circuit.TransversalCNOTDem` proves that a readout flip on a control-block `Z` check in
the round immediately preceding the transversal CNOT produces the weight-3 hyperedge
`{.inl (false, .inr j), .inr (false, .inr j), .inr (true, .inr j)}` (and dually for a
target-block `X` check `i`), as described in Cain et al., arXiv:2403.03272v2, §III.

This file completely characterizes the decomposability of those weight-3 hyperedges into
graphlike (order `≤ 2`) hyperedges of the same model `TransversalCNOTDem.hypergraph HX HZ obs`:

1. **Non-decomposability into pairs of order-`≤ 2` hyperedges (all mechanisms, including time
   boundaries):** whenever every data qubit in `Z`-check `j` participates in at least one other
   `Z`-check (`∀ k, HZ j k = 1 → ∃ j' ≠ j, HZ j' k = 1`, which holds for every bulk check of a
   surface code), the weight-3 hyperedge is **not** equal to the `F₂` sum of any one or two
   hyperedges of order `≤ 2` of the full model (`not_eq_add_of_order_le_two_control_Z`, and the
   dual `not_eq_add_of_order_le_two_target_X`).
2. **Sharpness (converse at a degree-1 boundary qubit):** if `Z`-check `j` contains a data qubit
   `k` lying in no other `Z`-check (e.g. a rough-boundary qubit of a planar surface code), then
   the weight-3 hyperedge **is** the sum of two order-`≤ 2` data-error hyperedges: the order-1
   slice-0 `X` error and the order-2 slice-1 copied `X` error on `(false, k)`
   (`exists_two_decomp_of_unique_col_control_Z`, and `exists_two_decomp_of_unique_col_target_X`).
3. **Arbitrary-sum irreducibility over interior mechanisms:** excluding only the open-time-boundary
   readout flips at the first and last rounds (`t = 0` and `t = 2`), whenever every column of `HZ`
   has even weight (`∀ k, ∑ j', HZ j' k = 0`, e.g. a closed surface code), the weight-3 hyperedge
   does **not** lie in the `F₂`-linear span of all interior hyperedges of order `≤ 2`
   `not_mem_span_interior_order_le_two_target_X`).
4. **Time-boundary decomposition (sharpness of the interior condition):** in the 3-round window with
   open time boundaries at rounds `0` and `2`, the weight-3 hyperedge equals the sum of three
   order-1 time-boundary readout flips (`boundary_readout_decomp_control_Z`,
   `boundary_readout_decomp_target_X`).

Source: M. Cain, C. Zhao, H. Zhou, N. Meister, J. P. Bonilla Ataides, A. Jaffe, D. Bluvstein
and M. D. Lukin, *Correlated decoding of logical algorithms with transversal gates*,
arXiv:2403.03272v2, §III.
-/

open Finset Matrix FlatCircuit Pauli

namespace TransversalCNOTDem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {rX rZ : ℕ}
variable (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2)
variable {O : Type*} [Fintype O] (obs : Matrix O (Fin (circuit HX HZ).numMeas) F2)

/-- The `F₂` detector indicator vector (column of `H`) of fault mechanism `μ`. -/
noncomputable def col (μ : Mech HX HZ) : CheckIdx rX rZ ⊕ CheckIdx rX rZ → F2 :=
  fun d => (hypergraph HX HZ obs).H d μ

theorem col_eq_one_iff (μ : Mech HX HZ) (d : CheckIdx rX rZ ⊕ CheckIdx rX rZ) :
    col HX HZ obs μ d = 1 ↔ d ∈ (hypergraph HX HZ obs).hyperedge μ := by
  rw [DistProblem.mem_hyperedge, col]

/-! ### Complete classification of readout and data-error hyperedges -/

theorem exists_meas_eq (m : Fin (circuit HX HZ).numMeas) :
    ∃ (t : Fin 3) (q : CheckIdx rX rZ), meas HX HZ t q = m := by
  have hm : m.val < 3 * numChecks rX rZ := by
    rw [← numMeas_circuit HX HZ]; exact m.isLt
  have hpos : 0 < numChecks rX rZ := by
    by_contra h0; push Not at h0
    have : numChecks rX rZ = 0 := Nat.eq_zero_of_le_zero h0
    omega
  refine ⟨⟨m.val / numChecks rX rZ, Nat.div_lt_of_lt_mul (by linarith)⟩,
    (checkOrder rX rZ).symm ⟨m.val % numChecks rX rZ, Nat.mod_lt _ hpos⟩, ?_⟩
  apply Fin.ext
  simp only [meas, Equiv.apply_symm_apply]
  have hdiv := Nat.div_add_mod m.val (numChecks rX rZ)
  linarith [mul_comm (numChecks rX rZ) (m.val / numChecks rX rZ)]

theorem col_readout_zero (q : CheckIdx rX rZ) (d : CheckIdx rX rZ ⊕ CheckIdx rX rZ) :
    col HX HZ obs (Sum.inl (meas HX HZ 0 q)) d = if d = .inl q then 1 else 0 := by
  rw [col, hypergraph_H_readout]
  rcases d with q' | q'
  · simp [detRow, Pi.single_apply, meas_inj, eq_comm]
  · simp [detRow, meas_inj, Finset.sum_apply]

theorem col_readout_two (q : CheckIdx rX rZ) (d : CheckIdx rX rZ ⊕ CheckIdx rX rZ) :
    col HX HZ obs (Sum.inl (meas HX HZ 2 q)) d = if d = .inr q then 1 else 0 := by
  rw [col, hypergraph_H_readout]
  rcases d with q' | q'
  · simp [detRow, meas_inj]
  · simp [detRow, Pi.single_apply, meas_inj, Finset.sum_apply, eq_comm]

theorem col_readout_one_inl (q q' : CheckIdx rX rZ) :
    col HX HZ obs (Sum.inl (meas HX HZ 1 q)) (.inl q') = if q = q' then 1 else 0 := by
  rw [col, hypergraph_H_readout, detRow_inl_meas_one]

theorem col_readout_one_inr (q q' : CheckIdx rX rZ) :
    col HX HZ obs (Sum.inl (meas HX HZ 1 q)) (.inr q') = if q ∈ cnotPre q' then 1 else 0 := by
  rw [col, hypergraph_H_readout, detRow_inr_meas_one]

theorem order_readout_target_X (i : Fin rX) :
    (hypergraph HX HZ obs).order (Sum.inl (meas HX HZ 1 (true, .inl i))) = 3 := by
  rw [DistProblem.order, hyperedge_readout_target_X]
  simp

private theorem cliffordPrefix_sliceStep_zero :
    cliffordPrefix (circuit HX HZ) (sliceStep HX HZ 0).val = 1 := by
  have h : (sliceStep HX HZ 0).val = (round HX HZ).length := by simp [sliceStep]
  rw [h, circuit]
  exact (cliffordPrefix_append_of_le _ _ le_rfl).trans (cliffordPrefix_round _ _ _)

private theorem cliffordPrefix_sliceStep_two :
    cliffordPrefix (circuit HX HZ) (sliceStep HX HZ 2).val = PauliAut.transversalCNOT ι := by
  have h : (sliceStep HX HZ 2).val =
      (round HX HZ).length + ((round HX HZ).length +
        ((cnotLayer ι).map CircuitInstr.gate).length) := by
    simp [sliceStep]; ring
  rw [h, circuit]
  refine (cliffordPrefix_length_add _ _ _).trans ?_
  rw [cliffordPrefix_length_add, cliffordAut_round, mul_one, cliffordPrefix_append_of_le _ _ le_rfl]
  unfold cliffordPrefix
  rw [List.take_length, cliffordAut_cnotLayer, mul_one]

private theorem pauliFlipVec_sliceStep_zero_meas_zero (E : Pauli (Bool × ι)) (q : CheckIdx rX rZ) :
    (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 0) E (meas HX HZ 0 q) = 0 := by
  have hq := (checkOrder rX rZ q).isLt
  have h : ¬ (sliceStep HX HZ 0).val ≤ (measStep (circuit HX HZ) (meas HX HZ 0 q)).val := by
    rw [measStep_meas_zero]; simp [sliceStep]
  simp only [pauliFlipVec, h, ↓reduceIte]

private theorem pauliFlipVec_sliceStep_zero_meas_one (E : Pauli (Bool × ι)) (q : CheckIdx rX rZ) :
    (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 0) E (meas HX HZ 1 q) =
      Symp.form E.toSymp (checkOp HX HZ q).toSymp := by
  have h : (sliceStep HX HZ 0).val ≤ (measStep (circuit HX HZ) (meas HX HZ 1 q)).val := by
    rw [measStep_meas_one]; simp [sliceStep]
  simp only [pauliFlipVec, h, ↓reduceIte]
  rw [cliffordBetween, (measPauli_meas_one HX HZ q).2, (measPauli_meas_one HX HZ q).1,
    cliffordPrefix_sliceStep_zero, inv_one, mul_one, PauliAut.one_apply]

private theorem pauliFlipVec_sliceStep_zero_meas_two (E : Pauli (Bool × ι)) (q : CheckIdx rX rZ) :
    (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 0) E (meas HX HZ 2 q) =
      ∑ q' ∈ cnotPre q, Symp.form E.toSymp (checkOp HX HZ q').toSymp := by
  have h : (sliceStep HX HZ 0).val ≤ (measStep (circuit HX HZ) (meas HX HZ 2 q)).val := by
    rw [measStep_meas_two]; simp [sliceStep]
  simp only [pauliFlipVec, h, ↓reduceIte]
  rw [cliffordBetween, (measPauli_meas_two HX HZ q).2, (measPauli_meas_two HX HZ q).1,
    cliffordPrefix_sliceStep_zero, inv_one, mul_one]
  have hadj := PauliAut.form_toSymp_apply (PauliAut.transversalCNOT ι) E
    ((PauliAut.transversalCNOT ι)⁻¹ (checkOp HX HZ q))
  rw [PauliAut.apply_inv_apply, PauliAut.inv_transversalCNOT] at hadj
  rw [hadj, toSymp_transversalCNOT_checkOp HX HZ q, map_sum]

private theorem pauliFlipVec_sliceStep_two_meas_zero (E : Pauli (Bool × ι)) (q : CheckIdx rX rZ) :
    (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 2) E (meas HX HZ 0 q) = 0 := by
  have hq := (checkOrder rX rZ q).isLt
  have h : ¬ (sliceStep HX HZ 2).val ≤ (measStep (circuit HX HZ) (meas HX HZ 0 q)).val := by
    rw [measStep_meas_zero]; simp [sliceStep]; omega
  simp only [pauliFlipVec, h, ↓reduceIte]

private theorem pauliFlipVec_sliceStep_two_meas_one (E : Pauli (Bool × ι)) (q : CheckIdx rX rZ) :
    (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 2) E (meas HX HZ 1 q) = 0 := by
  have hq := (checkOrder rX rZ q).isLt
  have h : ¬ (sliceStep HX HZ 2).val ≤ (measStep (circuit HX HZ) (meas HX HZ 1 q)).val := by
    rw [measStep_meas_one]; simp [sliceStep]; omega
  simp only [pauliFlipVec, h, ↓reduceIte]

private theorem pauliFlipVec_sliceStep_two_meas_two (E : Pauli (Bool × ι)) (q : CheckIdx rX rZ) :
    (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 2) E (meas HX HZ 2 q) =
      Symp.form E.toSymp (checkOp HX HZ q).toSymp := by
  have h : (sliceStep HX HZ 2).val ≤ (measStep (circuit HX HZ) (meas HX HZ 2 q)).val := by
    rw [measStep_meas_two]; simp [sliceStep]; omega
  simp only [pauliFlipVec, h, ↓reduceIte]
  rw [cliffordBetween, (measPauli_meas_two HX HZ q).2, (measPauli_meas_two HX HZ q).1,
    cliffordPrefix_sliceStep_two, mul_inv_cancel, PauliAut.one_apply]

/-- A slice-0 single-qubit data error never flips any `.inr` (post-CNOT) detector. -/
theorem col_slice_zero_inr (p : Bool × ι) (P : SinglePauliType) (q : CheckIdx rX rZ) :
    col HX HZ obs (Sum.inr (0, p, P)) (.inr q) = 0 := by
  rw [col, hypergraph_H_apply]
  have hv : (faultModel HX HZ).flipVec (Sum.inr (0, p, P)) =
      (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 0) (P.toPauli p) := by
    simp [FaultModel.flipVec, faultModel]
  rw [hv, of_detRow_mulVec, detRow, add_dotProduct, sum_dotProduct, single_dotProduct]
  simp only [single_dotProduct, one_mul, pauliFlipVec_sliceStep_zero_meas_two,
    pauliFlipVec_sliceStep_zero_meas_one, F2.add_self]

/-- Exact action of a slice-0 single-qubit data error on `.inl` detectors. -/
theorem col_slice_zero_inl (p : Bool × ι) (P : SinglePauliType) (q : CheckIdx rX rZ) :
    col HX HZ obs (Sum.inr (0, p, P)) (.inl q) =
      Symp.form (P.toPauli p).toSymp (checkOp HX HZ q).toSymp := by
  rw [col, hypergraph_H_apply]
  have hv : (faultModel HX HZ).flipVec (Sum.inr (0, p, P)) =
      (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 0) (P.toPauli p) := by
    simp [FaultModel.flipVec, faultModel]
  rw [hv, of_detRow_mulVec, detRow, add_dotProduct, single_dotProduct, single_dotProduct,
    pauliFlipVec_sliceStep_zero_meas_one, pauliFlipVec_sliceStep_zero_meas_zero]
  simp

/-- A slice-1 single-qubit data error never flips any `.inl` (pre-CNOT) detector. -/
theorem col_slice_one_inl (p : Bool × ι) (P : SinglePauliType) (q : CheckIdx rX rZ) :
    col HX HZ obs (Sum.inr (1, p, P)) (.inl q) = 0 := by
  rw [col, hypergraph_H_apply]
  have hv : (faultModel HX HZ).flipVec (Sum.inr (1, p, P)) =
      (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 1) (P.toPauli p) := by
    simp [FaultModel.flipVec, faultModel]
  rw [hv, of_detRow_mulVec, detRow, add_dotProduct, single_dotProduct, single_dotProduct,
    pauliFlipVec_sliceStep_one_meas_zero, pauliFlipVec_sliceStep_one_meas_one]
  simp

/-- Exact action of a slice-1 single-qubit data error on `.inr` detectors. -/
theorem col_slice_one_inr (p : Bool × ι) (P : SinglePauliType) (q : CheckIdx rX rZ) :
    col HX HZ obs (Sum.inr (1, p, P)) (.inr q) =
      Symp.form (PauliAut.transversalCNOT ι (P.toPauli p)).toSymp (checkOp HX HZ q).toSymp := by
  rw [col, hypergraph_H_apply]
  have hv : (faultModel HX HZ).flipVec (Sum.inr (1, p, P)) =
      (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 1) (P.toPauli p) := by
    simp [FaultModel.flipVec, faultModel]
  rw [hv, of_detRow_mulVec, detRow, add_dotProduct, sum_dotProduct, single_dotProduct]
  simp only [single_dotProduct, one_mul, pauliFlipVec_sliceStep_one_meas_one,
    Finset.sum_const_zero, add_zero, pauliFlipVec_sliceStep_one_meas_two]

/-- A slice-2 single-qubit data error never flips any `.inl` detector. -/
theorem col_slice_two_inl (p : Bool × ι) (P : SinglePauliType) (q : CheckIdx rX rZ) :
    col HX HZ obs (Sum.inr (2, p, P)) (.inl q) = 0 := by
  rw [col, hypergraph_H_apply]
  have hv : (faultModel HX HZ).flipVec (Sum.inr (2, p, P)) =
      (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 2) (P.toPauli p) := by
    simp [FaultModel.flipVec, faultModel]
  rw [hv, of_detRow_mulVec, detRow, add_dotProduct, single_dotProduct, single_dotProduct,
    pauliFlipVec_sliceStep_two_meas_zero, pauliFlipVec_sliceStep_two_meas_one]
  simp

/-- Exact action of a slice-2 single-qubit data error on `.inr` detectors. -/
theorem col_slice_two_inr (p : Bool × ι) (P : SinglePauliType) (q : CheckIdx rX rZ) :
    col HX HZ obs (Sum.inr (2, p, P)) (.inr q) =
      Symp.form (P.toPauli p).toSymp (checkOp HX HZ q).toSymp := by
  rw [col, hypergraph_H_apply]
  have hv : (faultModel HX HZ).flipVec (Sum.inr (2, p, P)) =
      (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 2) (P.toPauli p) := by
    simp [FaultModel.flipVec, faultModel]
  rw [hv, of_detRow_mulVec, detRow, add_dotProduct, sum_dotProduct, single_dotProduct]
  simp only [single_dotProduct, one_mul, pauliFlipVec_sliceStep_two_meas_one,
    Finset.sum_const_zero, add_zero, pauliFlipVec_sliceStep_two_meas_two]

/-- Symplectic pairing between a single-qubit Pauli on `(b, k)` and `checkOp`. -/
private theorem symp_singlePauli_checkOp (b : Bool) (k : ι) (P : SinglePauliType)
    (b' : Bool) (c : Fin rX ⊕ Fin rZ) :
    Symp.form (P.toPauli (b, k)).toSymp (checkOp HX HZ (b', c)).toSymp =
      match c with
      | .inl i => if b' = b ∧ (P = .Z ∨ P = .Y) then HX i k else 0
      | .inr j => if b' = b ∧ (P = .X ∨ P = .Y) then HZ j k else 0 := by
  cases P <;> cases c <;> cases b <;> cases b' <;>
    simp [SinglePauliType.toPauli, checkOp, blockVec, GenPauli.toSymp, Symp.form_mk,
      dotProduct, Fintype.sum_prod_type, Pi.single_apply, Pauli.X, Pauli.Y, Pauli.Z]

/-- Symplectic pairing between a CNOT-propagated single-qubit Pauli on `(b, k)` and `checkOp`. -/
private theorem symp_cnot_singlePauli_checkOp (b : Bool) (k : ι) (P : SinglePauliType)
    (b' : Bool) (c : Fin rX ⊕ Fin rZ) :
    Symp.form (PauliAut.transversalCNOT ι (P.toPauli (b, k))).toSymp
      (checkOp HX HZ (b', c)).toSymp =
      match c with
      | .inl i => if (b = true ∨ b' = false) ∧ (P = .Z ∨ P = .Y) then HX i k else 0
      | .inr j => if (b = false ∨ b' = true) ∧ (P = .X ∨ P = .Y) then HZ j k else 0 := by
  cases P <;> cases c <;> cases b <;> cases b' <;>
    simp [SinglePauliType.toPauli, checkOp, blockVec, Pauli.transversalCNOTFun,
      GenPauli.toSymp, Symp.form_mk, dotProduct, Fintype.sum_prod_type, Pi.single_apply,
      Pauli.X, Pauli.Y, Pauli.Z]

/-! ### Helper: order lower bound from three distinct flipped detectors -/

private theorem three_le_order_of_mem {μ : Mech HX HZ}
    {d₁ d₂ d₃ : CheckIdx rX rZ ⊕ CheckIdx rX rZ}
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (hm1 : col HX HZ obs μ d₁ = 1) (hm2 : col HX HZ obs μ d₂ = 1)
    (hm3 : col HX HZ obs μ d₃ = 1) :
    3 ≤ (hypergraph HX HZ obs).order μ := by
  have hsub : ({d₁, d₂, d₃} : Finset _) ⊆ (hypergraph HX HZ obs).hyperedge μ := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> exact (col_eq_one_iff HX HZ obs μ _).mp ‹_›
  have hcard : ({d₁, d₂, d₃} : Finset _).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_insert_of_notMem (by simp [h23]),
      card_singleton]
  have hle : ({d₁, d₂, d₃} : Finset _).card ≤ (hypergraph HX HZ obs).order μ :=
    card_le_card hsub
  omega

/-! ### Theorem 1: Non-decomposability into pairs of order-`≤ 2` hyperedges (full model) -/

/-- No mechanism of the full model has hyperedge `{.inr (false, .inr j), .inr (true, .inr j)}`
when every qubit in `Z`-check `j` lies in at least one other `Z`-check. -/
private theorem no_mech_eq_pair_control_Z {j : Fin rZ}
    (hbulk : ∀ k : ι, HZ j k = 1 → ∃ j' : Fin rZ, j' ≠ j ∧ HZ j' k = 1) (μ : Mech HX HZ) :
    col HX HZ obs μ ≠
      (fun d => if d = .inr (false, .inr j) ∨ d = .inr (true, .inr j) then 1 else 0) := by
  intro heq
  have h1 : col HX HZ obs μ (.inr (false, .inr j)) = 1 := by simp [heq]
  have h2 : col HX HZ obs μ (.inr (true, .inr j)) = 1 := by simp [heq]
  rcases μ with m | ⟨t, ⟨b, k⟩, P⟩
  · obtain ⟨t, q, rfl⟩ := exists_meas_eq HX HZ m
    rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
    · rw [col_readout_zero] at h1; simp at h1
    · have h0 : col HX HZ obs (Sum.inl (meas HX HZ 1 q)) (.inl q) = 0 := by simp [heq]
      rw [col_readout_one_inl] at h0; simp at h0
    · rw [col_readout_two] at h1 h2
      split_ifs at h1 h2 with c1 c2
      · cases c1.trans c2.symm
      · exact zero_ne_one h2
      · exact zero_ne_one h1
      · exact zero_ne_one h1
  · rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
    · rw [col_slice_zero_inr] at h1; exact zero_ne_one h1
    · rw [col_slice_one_inr, symp_cnot_singlePauli_checkOp] at h1 h2
      simp only [Bool.false_eq_true, or_false] at h1
      split_ifs at h1 with hc
      · obtain ⟨j', hj', hjk'⟩ := hbulk k h1
        have h0 : col HX HZ obs (Sum.inr (1, (b, k), P)) (.inr (false, .inr j')) = 0 := by
          simp [heq, hj']
        rw [col_slice_one_inr, symp_cnot_singlePauli_checkOp] at h0
        simp only [Bool.false_eq_true, or_false, hc] at h0
        rw [hjk'] at h0; exact one_ne_zero h0
      · exact zero_ne_one h1
    · rw [col_slice_two_inr, symp_singlePauli_checkOp] at h1 h2
      cases b <;> simp at h1 h2

/-- **Pair irreducibility of the control-`Z` weight-3 hyperedge** (Cain et al.,
arXiv:2403.03272v2, §III): for any `Z`-check `j` such that every data qubit in check `j` belongs
to at least one other `Z`-check (e.g. every bulk check of a surface code), the weight-3 readout
hyperedge `{.inl (false, .inr j), .inr (false, .inr j), .inr (true, .inr j)}` is **not** equal to
the `F₂` sum of any two mechanisms `μ₁, μ₂` of order `≤ 2` in the full model (even including open
time-boundary readout flips at rounds `0` and `2`). -/
theorem not_eq_add_of_order_le_two_control_Z {j : Fin rZ}
    (hbulk : ∀ k : ι, HZ j k = 1 → ∃ j' : Fin rZ, j' ≠ j ∧ HZ j' k = 1)
    {μ₁ μ₂ : Mech HX HZ}
    (h1 : (hypergraph HX HZ obs).order μ₁ ≤ 2)
    (h2 : (hypergraph HX HZ obs).order μ₂ ≤ 2) :
    col HX HZ obs μ₁ + col HX HZ obs μ₂ ≠
      col HX HZ obs (Sum.inl (meas HX HZ 1 (false, .inr j))) := by
  -- Prove the asymmetric case where the first mechanism flips `.inl (false, .inr j)`.
  have hasym : ∀ a b : Mech HX HZ,
      (hypergraph HX HZ obs).order a ≤ 2 → (hypergraph HX HZ obs).order b ≤ 2 →
      col HX HZ obs a (.inl (false, .inr j)) = 1 →
      col HX HZ obs a + col HX HZ obs b ≠
        col HX HZ obs (Sum.inl (meas HX HZ 1 (false, .inr j))) := by
    intro a b ha hb ha_flip hsum
    have he3_inl : ∀ q, col HX HZ obs (Sum.inl (meas HX HZ 1 (false, .inr j))) (.inl q) =
        if q = (false, .inr j) then 1 else 0 := fun q => by
      rw [col_readout_one_inl]; simp [eq_comm]
    have he3_inr : ∀ q, col HX HZ obs (Sum.inl (meas HX HZ 1 (false, .inr j))) (.inr q) =
        if q = (false, .inr j) ∨ q = (true, .inr j) then 1 else 0 := fun q => by
      rw [col_readout_one_inr]
      rcases q with ⟨bl, i | j'⟩ <;> cases bl <;> simp [cnotPre, eq_comm]
    rcases a with m | ⟨t, ⟨bl, k⟩, P⟩
    · obtain ⟨t, q, rfl⟩ := exists_meas_eq HX HZ m
      rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
      · rw [col_readout_zero] at ha_flip
        split_ifs at ha_flip with hq
        · cases hq
          apply no_mech_eq_pair_control_Z HX HZ obs hbulk b
          funext d
          have hd := congrFun hsum d
          simp only [Pi.add_apply] at hd
          rcases d with q' | q'
          · rw [col_readout_zero, he3_inl] at hd
            by_cases hq' : q' = (false, .inr j) <;> simpa [hq'] using hd
          · rw [col_readout_zero, he3_inr] at hd
            simpa using hd
        · exact zero_ne_one ha_flip
      · rw [col_readout_one_inl] at ha_flip
        split_ifs at ha_flip with hq
        · subst hq
          rw [order_readout_control_Z] at ha; omega
        · exact zero_ne_one ha_flip
      · rw [col_readout_two] at ha_flip; simp at ha_flip
    · rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
      · rw [col_slice_zero_inl, symp_singlePauli_checkOp] at ha_flip
        dsimp only at ha_flip
        split_ifs at ha_flip with hc
        · obtain ⟨j', hj', hjk'⟩ := hbulk k ha_flip
          have ha_j' : col HX HZ obs (Sum.inr (0, (bl, k), P)) (.inl (false, .inr j')) = 1 := by
            rw [col_slice_zero_inl, symp_singlePauli_checkOp]
            dsimp only; rw [ite_eq_left hc]; exact hjk'
          have hb1 : col HX HZ obs b (.inl (false, .inr j')) = 1 := by
            have hd := congrFun hsum (.inl (false, .inr j'))
            simp only [Pi.add_apply, ha_j', he3_inl, hj', Prod.mk.injEq, Sum.inr.injEq,
              true_and, ↓reduceIte] at hd
            rcases F2.eq_zero_or_eq_one (col HX HZ obs b (.inl (false, .inr j'))) with h0 | h1'
            · simp [h0] at hd
            · exact h1'
          have hb2 : col HX HZ obs b (.inr (false, .inr j)) = 1 := by
            have hd := congrFun hsum (.inr (false, .inr j))
            simp only [Pi.add_apply, col_slice_zero_inr, zero_add, he3_inr, true_or,
              ↓reduceIte] at hd
            exact hd
          have hb3 : col HX HZ obs b (.inr (true, .inr j)) = 1 := by
            have hd := congrFun hsum (.inr (true, .inr j))
            simp only [Pi.add_apply, col_slice_zero_inr, zero_add, he3_inr, or_true,
              ↓reduceIte] at hd
            exact hd
          have h3 := three_le_order_of_mem HX HZ obs (by simp) (by simp) (by simp)
            hb1 hb2 hb3
          omega
        · exact zero_ne_one ha_flip
      · rw [col_slice_one_inl] at ha_flip; exact zero_ne_one ha_flip
      · rw [col_slice_two_inl] at ha_flip; exact zero_ne_one ha_flip
  intro hsum
  have hflip := congrFun hsum (.inl (false, .inr j))
  rw [Pi.add_apply, col_readout_one_inl] at hflip
  simp only [↓reduceIte] at hflip
  rcases F2.eq_zero_or_eq_one (col HX HZ obs μ₁ (.inl (false, .inr j))) with h0 | h1'
  · rw [h0, zero_add] at hflip
    exact hasym μ₂ μ₁ h2 h1 hflip (by rw [add_comm]; exact hsum)
  · exact hasym μ₁ μ₂ h1 h2 h1' hsum

/-- No mechanism of the full model has hyperedge `{.inr (true, .inl i), .inr (false, .inl i)}`
when every qubit in `X`-check `i` lies in at least one other `X`-check. -/
private theorem no_mech_eq_pair_target_X {i : Fin rX}
    (hbulk : ∀ k : ι, HX i k = 1 → ∃ i' : Fin rX, i' ≠ i ∧ HX i' k = 1) (μ : Mech HX HZ) :
    col HX HZ obs μ ≠
      (fun d => if d = .inr (true, .inl i) ∨ d = .inr (false, .inl i) then 1 else 0) := by
  intro heq
  have h1 : col HX HZ obs μ (.inr (true, .inl i)) = 1 := by simp [heq]
  have h2 : col HX HZ obs μ (.inr (false, .inl i)) = 1 := by simp [heq]
  rcases μ with m | ⟨t, ⟨b, k⟩, P⟩
  · obtain ⟨t, q, rfl⟩ := exists_meas_eq HX HZ m
    rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
    · rw [col_readout_zero] at h1; simp at h1
    · have h0 : col HX HZ obs (Sum.inl (meas HX HZ 1 q)) (.inl q) = 0 := by simp [heq]
      rw [col_readout_one_inl] at h0; simp at h0
    · rw [col_readout_two] at h1 h2
      split_ifs at h1 h2 with c1 c2
      · cases c1.trans c2.symm
      · exact zero_ne_one h2
      · exact zero_ne_one h1
      · exact zero_ne_one h1
  · rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
    · rw [col_slice_zero_inr] at h1; exact zero_ne_one h1
    · rw [col_slice_one_inr, symp_cnot_singlePauli_checkOp] at h1 h2
      simp only [Bool.true_eq_false, or_false] at h1
      split_ifs at h1 with hc
      · obtain ⟨i', hi', hik'⟩ := hbulk k h1
        have h0 : col HX HZ obs (Sum.inr (1, (b, k), P)) (.inr (true, .inl i')) = 0 := by
          simp [heq, hi']
        rw [col_slice_one_inr, symp_cnot_singlePauli_checkOp] at h0
        simp only [Bool.true_eq_false, or_false, hc] at h0
        rw [hik'] at h0; exact one_ne_zero h0
      · exact zero_ne_one h1
    · rw [col_slice_two_inr, symp_singlePauli_checkOp] at h1 h2
      cases b <;> simp at h1 h2

/-- **Pair irreducibility of the target-`X` weight-3 hyperedge** (dual of
`not_eq_add_of_order_le_two_control_Z`): for any `X`-check `i` such that every data qubit in
check `i` belongs to at least one other `X`-check, the weight-3 readout hyperedge
`{.inl (true, .inl i), .inr (true, .inl i), .inr (false, .inl i)}` is **not** equal to the `F₂`
sum of any two mechanisms of order `≤ 2` in the full model. -/
theorem not_eq_add_of_order_le_two_target_X {i : Fin rX}
    (hbulk : ∀ k : ι, HX i k = 1 → ∃ i' : Fin rX, i' ≠ i ∧ HX i' k = 1)
    {μ₁ μ₂ : Mech HX HZ}
    (h1 : (hypergraph HX HZ obs).order μ₁ ≤ 2)
    (h2 : (hypergraph HX HZ obs).order μ₂ ≤ 2) :
    col HX HZ obs μ₁ + col HX HZ obs μ₂ ≠
      col HX HZ obs (Sum.inl (meas HX HZ 1 (true, .inl i))) := by
  have hasym : ∀ a b : Mech HX HZ,
      (hypergraph HX HZ obs).order a ≤ 2 → (hypergraph HX HZ obs).order b ≤ 2 →
      col HX HZ obs a (.inl (true, .inl i)) = 1 →
      col HX HZ obs a + col HX HZ obs b ≠
        col HX HZ obs (Sum.inl (meas HX HZ 1 (true, .inl i))) := by
    intro a b ha hb ha_flip hsum
    have he3_inl : ∀ q, col HX HZ obs (Sum.inl (meas HX HZ 1 (true, .inl i))) (.inl q) =
        if q = (true, .inl i) then 1 else 0 := fun q => by
      rw [col_readout_one_inl]; simp [eq_comm]
    have he3_inr : ∀ q, col HX HZ obs (Sum.inl (meas HX HZ 1 (true, .inl i))) (.inr q) =
        if q = (true, .inl i) ∨ q = (false, .inl i) then 1 else 0 := fun q => by
      rw [col_readout_one_inr]
      rcases q with ⟨bl, i' | j⟩ <;> cases bl <;> simp [cnotPre, eq_comm]
    rcases a with m | ⟨t, ⟨bl, k⟩, P⟩
    · obtain ⟨t, q, rfl⟩ := exists_meas_eq HX HZ m
      rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
      · rw [col_readout_zero] at ha_flip
        split_ifs at ha_flip with hq
        · cases hq
          apply no_mech_eq_pair_target_X HX HZ obs hbulk b
          funext d
          have hd := congrFun hsum d
          simp only [Pi.add_apply] at hd
          rcases d with q' | q'
          · rw [col_readout_zero, he3_inl] at hd
            by_cases hq' : q' = (true, .inl i) <;> simpa [hq'] using hd
          · rw [col_readout_zero, he3_inr] at hd
            simpa using hd
        · exact zero_ne_one ha_flip
      · rw [col_readout_one_inl] at ha_flip
        split_ifs at ha_flip with hq
        · subst hq
          rw [order_readout_target_X] at ha; omega
        · exact zero_ne_one ha_flip
      · rw [col_readout_two] at ha_flip; simp at ha_flip
    · rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
      · rw [col_slice_zero_inl, symp_singlePauli_checkOp] at ha_flip
        dsimp only at ha_flip
        split_ifs at ha_flip with hc
        · obtain ⟨i', hi', hik'⟩ := hbulk k ha_flip
          have ha_i' : col HX HZ obs (Sum.inr (0, (bl, k), P)) (.inl (true, .inl i')) = 1 := by
            rw [col_slice_zero_inl, symp_singlePauli_checkOp]
            dsimp only; rw [ite_eq_left hc]; exact hik'
          have hb1 : col HX HZ obs b (.inl (true, .inl i')) = 1 := by
            have hd := congrFun hsum (.inl (true, .inl i'))
            simp only [Pi.add_apply, ha_i', he3_inl, hi', Prod.mk.injEq, Sum.inl.injEq,
              true_and, ↓reduceIte] at hd
            rcases F2.eq_zero_or_eq_one (col HX HZ obs b (.inl (true, .inl i'))) with h0 | h1'
            · simp [h0] at hd
            · exact h1'
          have hb2 : col HX HZ obs b (.inr (true, .inl i)) = 1 := by
            have hd := congrFun hsum (.inr (true, .inl i))
            simp only [Pi.add_apply, col_slice_zero_inr, zero_add, he3_inr, true_or,
              ↓reduceIte] at hd
            exact hd
          have hb3 : col HX HZ obs b (.inr (false, .inl i)) = 1 := by
            have hd := congrFun hsum (.inr (false, .inl i))
            simp only [Pi.add_apply, col_slice_zero_inr, zero_add, he3_inr, or_true,
              ↓reduceIte] at hd
            exact hd
          have h3 := three_le_order_of_mem HX HZ obs (by simp) (by simp) (by simp)
            hb1 hb2 hb3
          omega
        · exact zero_ne_one ha_flip
      · rw [col_slice_one_inl] at ha_flip; exact zero_ne_one ha_flip
      · rw [col_slice_two_inl] at ha_flip; exact zero_ne_one ha_flip
  intro hsum
  have hflip := congrFun hsum (.inl (true, .inl i))
  rw [Pi.add_apply, col_readout_one_inl] at hflip
  simp only [↓reduceIte] at hflip
  rcases F2.eq_zero_or_eq_one (col HX HZ obs μ₁ (.inl (true, .inl i))) with h0 | h1'
  · rw [h0, zero_add] at hflip
    exact hasym μ₂ μ₁ h2 h1 hflip (by rw [add_comm]; exact hsum)
  · exact hasym μ₁ μ₂ h1 h2 h1' hsum

/-! ### Theorem 2: Sharp converse at a degree-1 boundary qubit -/

/-- **Sharpness of `not_eq_add_of_order_le_two_control_Z`**: if `Z`-check `j` contains a data
qubit `k` participating in no other `Z`-check (e.g. a rough-boundary qubit of a planar surface
code), then the weight-3 hyperedge **is** the sum of two order-`≤ 2` data-error hyperedges: the
order-1 slice-0 `X` error and the order-2 slice-1 copied `X` error on `(false, k)`. -/
theorem exists_two_decomp_of_unique_col_control_Z {j : Fin rZ} {k : ι}
    (hjk : HZ j k = 1) (huniq : ∀ j' : Fin rZ, j' ≠ j → HZ j' k = 0) :
    let μ₁ : Mech HX HZ := Sum.inr (0, (false, k), .X)
    let μ₂ : Mech HX HZ := Sum.inr (1, (false, k), .X)
    (hypergraph HX HZ obs).order μ₁ = 1 ∧
      (hypergraph HX HZ obs).order μ₂ = 2 ∧
      col HX HZ obs μ₁ + col HX HZ obs μ₂ =
        col HX HZ obs (Sum.inl (meas HX HZ 1 (false, .inr j))) := by
  dsimp only
  have he1 : (hypergraph HX HZ obs).hyperedge (Sum.inr (0, (false, k), .X)) =
      {.inl (false, .inr j)} := by
    ext d
    rw [← col_eq_one_iff]
    rcases d with ⟨b, i | j'⟩ | q
    · rw [col_slice_zero_inl, symp_singlePauli_checkOp]; simp
    · rw [col_slice_zero_inl, symp_singlePauli_checkOp]
      cases b <;> by_cases hj' : j' = j <;> simp [hj', hjk, huniq]
    · rw [col_slice_zero_inr]; simp
  have he2 : (hypergraph HX HZ obs).hyperedge (Sum.inr (1, (false, k), .X)) =
      {.inr (false, .inr j), .inr (true, .inr j)} := by
    ext d
    rw [mem_hyperedge_data_X_control]
    constructor
    · rintro ⟨b, j', rfl, h1⟩
      have hj' : j' = j := by
        by_contra hne; rw [huniq j' hne] at h1; exact zero_ne_one h1
      subst hj'; cases b <;> simp
    · intro hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact ⟨false, j, rfl, hjk⟩
      · exact ⟨true, j, rfl, hjk⟩
  refine ⟨by rw [DistProblem.order, he1]; simp, by rw [DistProblem.order, he2]; simp, ?_⟩
  funext d
  rw [Pi.add_apply]
  rcases d with q | q
  · rw [col_slice_one_inl, add_zero, col_readout_one_inl]
    rcases q with ⟨b, i | j'⟩
    · rw [col_slice_zero_inl, symp_singlePauli_checkOp]; simp
    · rw [col_slice_zero_inl, symp_singlePauli_checkOp]
      cases b <;> by_cases hj' : j' = j
      · subst hj'; simp [hjk]
      · simp [huniq j' hj', Ne.symm hj']
      · simp
      · simp
  · rw [col_slice_zero_inr, zero_add, col_readout_one_inr, col_slice_one_inr,
      symp_cnot_singlePauli_checkOp]
    rcases q with ⟨b, i | j'⟩
    · cases b <;> simp [cnotPre]
    · cases b <;> by_cases hj' : j' = j
      · subst hj'; simp [hjk, cnotPre]
      · simp [huniq j' hj', cnotPre, Ne.symm hj']
      · subst hj'; simp [hjk, cnotPre]
      · simp [huniq j' hj', cnotPre, Ne.symm hj']

/-- **Sharpness of `not_eq_add_of_order_le_two_target_X`**: if `X`-check `i` contains a data qubit
`k` participating in no other `X`-check, then the weight-3 target-`X` hyperedge is the sum of
the order-1 slice-0 `Z` error and the order-2 slice-1 copied `Z` error on `(true, k)`. -/
theorem exists_two_decomp_of_unique_col_target_X {i : Fin rX} {k : ι}
    (hik : HX i k = 1) (huniq : ∀ i' : Fin rX, i' ≠ i → HX i' k = 0) :
    let μ₁ : Mech HX HZ := Sum.inr (0, (true, k), .Z)
    let μ₂ : Mech HX HZ := Sum.inr (1, (true, k), .Z)
    (hypergraph HX HZ obs).order μ₁ = 1 ∧
      (hypergraph HX HZ obs).order μ₂ = 2 ∧
      col HX HZ obs μ₁ + col HX HZ obs μ₂ =
        col HX HZ obs (Sum.inl (meas HX HZ 1 (true, .inl i))) := by
  dsimp only
  have he1 : (hypergraph HX HZ obs).hyperedge (Sum.inr (0, (true, k), .Z)) =
      {.inl (true, .inl i)} := by
    ext d
    rw [← col_eq_one_iff]
    rcases d with ⟨b, i' | j⟩ | q
    · rw [col_slice_zero_inl, symp_singlePauli_checkOp]
      cases b <;> by_cases hi' : i' = i <;> simp [hi', hik, huniq]
    · rw [col_slice_zero_inl, symp_singlePauli_checkOp]; simp
    · rw [col_slice_zero_inr]; simp
  have he2 : (hypergraph HX HZ obs).hyperedge (Sum.inr (1, (true, k), .Z)) =
      {.inr (true, .inl i), .inr (false, .inl i)} := by
    ext d
    rw [← col_eq_one_iff]
    rcases d with q | ⟨b, i' | j⟩
    · rw [col_slice_one_inl]; simp
    · rw [col_slice_one_inr, symp_cnot_singlePauli_checkOp]
      cases b <;> by_cases hi' : i' = i <;> simp [hi', hik, huniq]
    · rw [col_slice_one_inr, symp_cnot_singlePauli_checkOp]; simp
  refine ⟨by rw [DistProblem.order, he1]; simp, by rw [DistProblem.order, he2]; simp, ?_⟩
  funext d
  rw [Pi.add_apply]
  rcases d with q | q
  · rw [col_slice_one_inl, add_zero, col_readout_one_inl]
    rcases q with ⟨b, i' | j⟩
    · rw [col_slice_zero_inl, symp_singlePauli_checkOp]
      cases b <;> by_cases hi' : i' = i
      · simp
      · simp
      · subst hi'; simp [hik]
      · simp [huniq i' hi', Ne.symm hi']
    · rw [col_slice_zero_inl, symp_singlePauli_checkOp]; simp
  · rw [col_slice_zero_inr, zero_add, col_readout_one_inr, col_slice_one_inr,
      symp_cnot_singlePauli_checkOp]
    rcases q with ⟨b, i' | j⟩
    · cases b <;> by_cases hi' : i' = i
      · subst hi'; simp [hik, cnotPre]
      · simp [huniq i' hi', cnotPre, Ne.symm hi']
      · subst hi'; simp [hik, cnotPre]
      · simp [huniq i' hi', cnotPre, Ne.symm hi']
    · cases b <;> simp [cnotPre]

/-! ### Theorem 3: Arbitrary-sum irreducibility over interior mechanisms -/

/-- A fault mechanism is *interior* if it is not an open-time-boundary readout flip at the first
round (`t = 0`) or the last round (`t = 2`). -/
def IsInterior (μ : Mech HX HZ) : Prop :=
  match μ with
  | Sum.inl m => ∀ q : CheckIdx rX rZ, m ≠ meas HX HZ 0 q ∧ m ≠ meas HX HZ 2 q
  | Sum.inr _ => True

/-- **Arbitrary-sum irreducibility of the control-`Z` weight-3 hyperedge over interior
mechanisms** (Cain et al., arXiv:2403.03272v2, §III): when every column of `HZ` has even weight
(e.g. a closed surface / toric code, or any CSS code with even `Z`-column weights), the weight-3
readout hyperedge `{.inl (false, .inr j), .inr (false, .inr j), .inr (true, .inr j)}` is **not**
equal to the `F₂` sum of **any** finite set of interior mechanisms of order `≤ 2`. -/
theorem not_mem_span_interior_order_le_two_control_Z (heven : ∀ k : ι, ∑ j' : Fin rZ, HZ j' k = 0)
    (j : Fin rZ) (S : Finset (Mech HX HZ))
    (hS : ∀ μ ∈ S, IsInterior HX HZ μ ∧ (hypergraph HX HZ obs).order μ ≤ 2) :
    ∑ μ ∈ S, col HX HZ obs μ ≠ col HX HZ obs (Sum.inl (meas HX HZ 1 (false, .inr j))) := by
  intro heq
  have hphi_rhs : ∑ j' : Fin rZ,
      col HX HZ obs (Sum.inl (meas HX HZ 1 (false, .inr j))) (.inl (false, .inr j')) = 1 := by
    rw [Finset.sum_eq_single j]
    · rw [col_readout_one_inl]; simp
    · intro j' _ hj'
      rw [col_readout_one_inl]; simp [Ne.symm hj']
    · intro h; exact absurd (mem_univ j) h
  have hphi_zero : ∀ μ ∈ S,
      ∑ j' : Fin rZ, col HX HZ obs μ (.inl (false, .inr j')) = 0 := by
    intro μ hμ
    obtain ⟨hint, hord⟩ := hS μ hμ
    rcases μ with m | ⟨t, ⟨b, k⟩, P⟩
    · obtain ⟨t, q, rfl⟩ := exists_meas_eq HX HZ m
      rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
      · exact False.elim ((hint q).1 rfl)
      · refine sum_eq_zero fun j' _ => ?_
        rw [col_readout_one_inl]
        by_cases hq : q = (false, .inr j')
        · subst hq
          rw [order_readout_control_Z] at hord; omega
        · simp [hq]
      · exact False.elim ((hint q).2 rfl)
    · rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
      · simp only [col_slice_zero_inl, symp_singlePauli_checkOp]
        split_ifs
        · exact heven k
        · simp
      · simp [col_slice_one_inl]
      · simp [col_slice_two_inl]
  have hphi_lhs : ∑ j' : Fin rZ, (∑ μ ∈ S, col HX HZ obs μ) (.inl (false, .inr j')) = 0 := by
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    exact sum_eq_zero hphi_zero
  rw [heq, hphi_rhs] at hphi_lhs
  exact one_ne_zero hphi_lhs

/-- **Arbitrary-sum irreducibility of the target-`X` weight-3 hyperedge over interior mechanisms**
(dual of `not_mem_span_interior_order_le_two_control_Z`): when every column of `HX` has even
weight, the weight-3 readout hyperedge for target `X`-check `i` is not equal to the `F₂` sum of
any finite set of interior mechanisms of order `≤ 2`. -/
theorem not_mem_span_interior_order_le_two_target_X (heven : ∀ k : ι, ∑ i' : Fin rX, HX i' k = 0)
    (i : Fin rX) (S : Finset (Mech HX HZ))
    (hS : ∀ μ ∈ S, IsInterior HX HZ μ ∧ (hypergraph HX HZ obs).order μ ≤ 2) :
    ∑ μ ∈ S, col HX HZ obs μ ≠ col HX HZ obs (Sum.inl (meas HX HZ 1 (true, .inl i))) := by
  intro heq
  have hphi_rhs : ∑ i' : Fin rX,
      col HX HZ obs (Sum.inl (meas HX HZ 1 (true, .inl i))) (.inl (true, .inl i')) = 1 := by
    rw [Finset.sum_eq_single i]
    · rw [col_readout_one_inl]; simp
    · intro i' _ hi'
      rw [col_readout_one_inl]; simp [Ne.symm hi']
    · intro h; exact absurd (mem_univ i) h
  have hphi_zero : ∀ μ ∈ S,
      ∑ i' : Fin rX, col HX HZ obs μ (.inl (true, .inl i')) = 0 := by
    intro μ hμ
    obtain ⟨hint, hord⟩ := hS μ hμ
    rcases μ with m | ⟨t, ⟨b, k⟩, P⟩
    · obtain ⟨t, q, rfl⟩ := exists_meas_eq HX HZ m
      rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
      · exact False.elim ((hint q).1 rfl)
      · refine sum_eq_zero fun i' _ => ?_
        rw [col_readout_one_inl]
        by_cases hq : q = (true, .inl i')
        · subst hq
          rw [order_readout_target_X] at hord; omega
        · simp [hq]
      · exact False.elim ((hint q).2 rfl)
    · rcases Fin.eq_zero_or_one_or_two t with rfl | rfl | rfl
      · simp only [col_slice_zero_inl, symp_singlePauli_checkOp]
        split_ifs
        · exact heven k
        · simp
      · simp [col_slice_one_inl]
      · simp [col_slice_two_inl]
  have hphi_lhs : ∑ i' : Fin rX, (∑ μ ∈ S, col HX HZ obs μ) (.inl (true, .inl i')) = 0 := by
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    exact sum_eq_zero hphi_zero
  rw [heq, hphi_rhs] at hphi_lhs
  exact one_ne_zero hphi_lhs

/-! ### Theorem 4: Sharpness of the interior condition (3 open-time-boundary readout flips) -/

/-- In the 3-round window with open time boundaries at rounds `0` and `2`, the control-`Z`
weight-3 hyperedge decomposes as the sum of three order-1 boundary readout flips. -/
theorem boundary_readout_decomp_control_Z (j : Fin rZ) :
    col HX HZ obs (Sum.inl (meas HX HZ 0 (false, .inr j))) +
      col HX HZ obs (Sum.inl (meas HX HZ 2 (false, .inr j))) +
      col HX HZ obs (Sum.inl (meas HX HZ 2 (true, .inr j))) =
      col HX HZ obs (Sum.inl (meas HX HZ 1 (false, .inr j))) := by
  funext d
  simp only [Pi.add_apply, col_readout_zero, col_readout_two]
  rcases d with q | q
  · rw [col_readout_one_inl]; rcases q with ⟨b, i | j'⟩ <;> cases b <;> simp [eq_comm]
  · rw [col_readout_one_inr]; rcases q with ⟨b, i | j'⟩ <;> cases b <;> simp [cnotPre, eq_comm]

/-- Dual time-boundary decomposition for the target-`X` weight-3 hyperedge. -/
theorem boundary_readout_decomp_target_X (i : Fin rX) :
    col HX HZ obs (Sum.inl (meas HX HZ 0 (true, .inl i))) +
      col HX HZ obs (Sum.inl (meas HX HZ 2 (true, .inl i))) +
      col HX HZ obs (Sum.inl (meas HX HZ 2 (false, .inl i))) =
      col HX HZ obs (Sum.inl (meas HX HZ 1 (true, .inl i))) := by
  funext d
  simp only [Pi.add_apply, col_readout_zero, col_readout_two]
  rcases d with q | q
  · rw [col_readout_one_inl]; rcases q with ⟨b, i' | j⟩ <;> cases b <;> simp [eq_comm]
  · rw [col_readout_one_inr]; rcases q with ⟨b, i' | j⟩ <;> cases b <;> simp [cnotPre, eq_comm]

end TransversalCNOTDem

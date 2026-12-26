/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Dem
import FTQCLean.FT.Transversal
import FTQCLean.FT.Decoding.IntegerProgram

/-!
# The detector model of syndrome extraction around a transversal CNOT

Two blocks of a CSS code, with checks given by the rows of `HX` and `HZ`, undergo a round of
syndrome extraction, a second round, a transversal CNOT (block `false` controls block `true`) and a
third round. This is the setting of arXiv:2403.03272v2, §III (paragraph before "MWPM"), with the
rounds at times `t - 1`, `t` and `t + 1`, and of the CNOT detectors of arXiv:2406.17653v2, SI.

The detectors compare consecutive rounds. Between the first two rounds each check is compared with
itself. Across the CNOT, the check `X` on the control block and the check `Z` on the target block
are compared with the product of the two blocks' checks in the round before, because the CNOT maps
`X ⊗ 1 ↦ X ⊗ X` and `1 ⊗ Z ↦ Z ⊗ Z`. For example, the target `Z` detector is
`𝒵ₜ² 𝒵ₜ¹ 𝒵ₜ₊₁²` of arXiv:2403.03272v2.

## Main results

* `TransversalCNOTDem.circuit`, `TransversalCNOTDem.detectors`, `TransversalCNOTDem.faultModel`:
  the circuit, its detectors and its fault model. The decoding hypergraph
  `TransversalCNOTDem.hypergraph` is their detector error model `dem`.
* `TransversalCNOTDem.detectors_isDeterministic`: without faults every detector is deterministic,
  for every initial stabilizer code.
* `TransversalCNOTDem.hyperedge_readout_control_Z`, `order_readout_control_Z`: a measurement error
  on a `Z` check of the control block in the round just before the CNOT flips exactly three
  detectors (arXiv:2403.03272v2, §III: "A measurement error on `𝒵ₜ¹` will thus flip three checks").
  `hyperedge_readout_target_X` is the analogue for an `X` check of the target block.
* `TransversalCNOTDem.mem_hyperedge_data_X_control`: an `X` error on a control qubit just before
  the CNOT flips the `Z` detectors after the CNOT in both blocks (arXiv:2403.03272v2, Fig. 1(b)).

**Scope restriction (ideal syndrome extraction):** each round measures every check by one Pauli
product measurement. The sources extract syndromes with ancilla circuits. The fault model has
readout flips and single-qubit Pauli errors at three time slices; the sources use a full circuit
noise model. The sources treat surface codes; here the code is any CSS code.
-/

open Finset Matrix

namespace FlatCircuit

variable {ι : Type*}

/-- A measurement in the left part of `c₁ ++ c₂` is the corresponding measurement of `c₁`. -/
theorem measPauli_measStep_append_left (c₁ c₂ : FlatCircuit ι) (m : Fin (numMeas (c₁ ++ c₂)))
    (m₁ : Fin (numMeas c₁)) (h : m.val = m₁.val) :
    measPauli (c₁ ++ c₂) m = measPauli c₁ m₁ ∧
      (measStep (c₁ ++ c₂) m).val = (measStep c₁ m₁).val := by
  induction c₁ with
  | nil => exact Fin.elim0 m₁
  | cons instr c₁ ih =>
    cases instr with
    | gate g =>
      obtain ⟨h1, h2⟩ := ih m m₁ h
      exact ⟨h1, congrArg (· + 1) h2⟩
    | mpp P =>
      obtain ⟨k, hk⟩ := m
      obtain ⟨k₁, hk₁⟩ := m₁
      simp only at h
      subst h
      rcases k with _ | k
      · exact ⟨rfl, rfl⟩
      · obtain ⟨h1, h2⟩ := ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ⟨k, Nat.lt_of_succ_lt_succ hk₁⟩ rfl
        exact ⟨h1, congrArg (· + 1) h2⟩

/-- A measurement in the right part of `c₁ ++ c₂` is the corresponding measurement of `c₂`,
shifted by the length of `c₁`. -/
theorem measPauli_measStep_append_right (c₁ c₂ : FlatCircuit ι) (m : Fin (numMeas (c₁ ++ c₂)))
    (m₂ : Fin (numMeas c₂)) (h : m.val = numMeas c₁ + m₂.val) :
    measPauli (c₁ ++ c₂) m = measPauli c₂ m₂ ∧
      (measStep (c₁ ++ c₂) m).val = c₁.length + (measStep c₂ m₂).val := by
  induction c₁ with
  | nil =>
    obtain rfl : m = m₂ := Fin.ext (by simpa using h)
    exact ⟨rfl, by simp⟩
  | cons instr c₁ ih =>
    cases instr with
    | gate g =>
      obtain ⟨h1, h2⟩ := ih m h
      refine ⟨h1, ?_⟩
      change (measStep (c₁ ++ c₂) m).val + 1 = c₁.length + 1 + _
      omega
    | mpp P =>
      obtain ⟨k, hk⟩ := m
      simp only [numMeas_cons_mpp] at h
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : k' < numMeas (c₁ ++ c₂) := Nat.lt_of_succ_lt_succ hk
      obtain ⟨h1, h2⟩ := ih ⟨k', hk'⟩ (by simp only at h ⊢; omega)
      refine ⟨h1, ?_⟩
      change (measStep (c₁ ++ c₂) ⟨k', hk'⟩).val + 1 = c₁.length + 1 + _
      omega

@[simp] theorem numMeas_map_gate (l : List (CliffordGate ι)) :
    numMeas (l.map CircuitInstr.gate) = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih => simpa using ih

variable [Fintype ι] [DecidableEq ι]

theorem cliffordPrefix_append_of_le (c₁ c₂ : FlatCircuit ι) {t : ℕ} (ht : t ≤ c₁.length) :
    cliffordPrefix (c₁ ++ c₂) t = cliffordPrefix c₁ t := by
  unfold cliffordPrefix
  rw [List.take_append_of_le_length ht]

theorem cliffordPrefix_length_add (c₁ c₂ : FlatCircuit ι) (t : ℕ) :
    cliffordPrefix (c₁ ++ c₂) (c₁.length + t) = cliffordPrefix c₂ t * cliffordAut c₁ := by
  unfold cliffordPrefix
  rw [List.take_length_add_append, cliffordAut_append]

/-- A circuit of gates acts by the product of its gates, the first gate rightmost. -/
theorem cliffordAut_map_gate (l : List (CliffordGate ι)) :
    cliffordAut (l.map CircuitInstr.gate) = (l.reverse.map CliffordGate.toPauliAut).prod := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [ih]

/-- The back-propagation of one measurement. -/
theorem backPropSymp_single (c : FlatCircuit ι) (m : Fin c.numMeas) :
    c.backPropSymp (Pi.single m 1) =
      ((c.cliffordPrefix (c.measStep m).val)⁻¹ (c.measPauli m)).toSymp := by
  rw [backPropSymp, Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
  simp

end FlatCircuit

namespace TransversalCNOTDem

open FlatCircuit Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {rX rZ : ℕ}

/-- The checks of the two blocks: a block and an `X` or a `Z` check of the code. -/
abbrev CheckIdx (rX rZ : ℕ) := Bool × (Fin rX ⊕ Fin rZ)

/-- The vector `v` placed on block `b` of the two blocks. -/
def blockVec (b : Bool) (v : ι → F2) : Bool × ι → F2 :=
  fun p => if p.1 = b then v p.2 else 0

/-- The check operator `q` of the two blocks. -/
def checkOp (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2) :
    CheckIdx rX rZ → Pauli (Bool × ι)
  | (b, .inl i) => Pauli.ofX (blockVec b (HX i))
  | (b, .inr j) => Pauli.ofZ (blockVec b (HZ j))

/-- The number of checks of the two blocks, the number of measurements in one round. -/
def numChecks (rX rZ : ℕ) : ℕ := Fintype.card (CheckIdx rX rZ)

/-- The order in which a round measures the checks. -/
noncomputable def checkOrder (rX rZ : ℕ) : CheckIdx rX rZ ≃ Fin (numChecks rX rZ) :=
  Fintype.equivFin _

/-- One round of syndrome extraction: every check measured once. -/
noncomputable def round (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2) :
    FlatCircuit (Bool × ι) :=
  (List.ofFn fun k => checkOp HX HZ ((checkOrder rX rZ).symm k)).map CircuitInstr.mpp

/-- The transversal CNOT layer, block `false` controlling block `true`. -/
noncomputable def cnotLayer (ι : Type*) [Fintype ι] [DecidableEq ι] :
    List (CliffordGate (Bool × ι)) :=
  (Finset.univ : Finset ι).toList.reverse.map fun i =>
    CliffordGate.CNOT (false, i) (true, i) (by simp)

/-- Syndrome extraction, syndrome extraction, transversal CNOT, syndrome extraction
(arXiv:2403.03272v2, §III, times `t - 1`, `t`, `t + 1`). -/
noncomputable def circuit (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2) :
    FlatCircuit (Bool × ι) :=
  round HX HZ ++ (round HX HZ ++ ((cnotLayer ι).map CircuitInstr.gate ++ round HX HZ))

variable (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem length_round : (round HX HZ).length = numChecks rX rZ := by
  rw [round, List.length_map, List.length_ofFn]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem numMeas_round : numMeas (round HX HZ) = numChecks rX rZ := by
  rw [round, numMeas_map_mpp, List.length_ofFn]

omit [DecidableEq ι] in
theorem cliffordPrefix_round [DecidableEq ι] (t : ℕ) : cliffordPrefix (round HX HZ) t = 1 := by
  rw [round, cliffordPrefix_map_mpp]

@[simp] theorem length_cnotLayer : (cnotLayer ι).length = Fintype.card ι := by
  simp [cnotLayer]

theorem numMeas_circuit : numMeas (circuit HX HZ) = 3 * numChecks rX rZ := by
  simp [circuit]
  ring

theorem cliffordAut_round : cliffordAut (round HX HZ) = 1 := by
  rw [round, cliffordAut_map_mpp]

omit [Fintype ι] [DecidableEq ι] in
private theorem noncommProd_eq_prod_toList {α β : Type*} [Monoid β] (s : Finset α) (f : α → β)
    (comm) : s.noncommProd f comm = (s.toList.map f).prod := by
  classical
  have key : ∀ (t : Finset α) (_ : t = s)
      (c : (t : Set α).Pairwise fun a b => Commute (f a) (f b)),
      t.noncommProd f c = s.noncommProd f comm := by
    rintro t rfl c
    rfl
  rw [← key s.toList.toFinset (Finset.toList_toFinset s)
      (by rw [Finset.toList_toFinset]; exact comm),
    Finset.noncommProd_toFinset _ _ _ (Finset.nodup_toList s)]

theorem cliffordAut_cnotLayer :
    cliffordAut ((cnotLayer ι).map CircuitInstr.gate) = PauliAut.transversalCNOT ι := by
  rw [cliffordAut_map_gate, PauliAut.transversalCNOT_eq_noncommProd, noncommProd_eq_prod_toList]
  simp only [cnotLayer, List.map_reverse, List.reverse_reverse, List.map_map]
  rfl

/-- The measurement of check `q` in round `t` (rounds `0`, `1`, `2` at times `t - 1`, `t`,
`t + 1` of arXiv:2403.03272v2, §III). -/
noncomputable def meas (t : Fin 3) (q : CheckIdx rX rZ) : Fin (numMeas (circuit HX HZ)) :=
  ⟨t.val * numChecks rX rZ + checkOrder rX rZ q, by
    rw [numMeas_circuit]
    have := (checkOrder rX rZ q).isLt
    fin_cases t <;> simp <;> omega⟩

theorem meas_inj {t t' : Fin 3} {q q' : CheckIdx rX rZ} :
    meas HX HZ t q = meas HX HZ t' q' ↔ t = t' ∧ q = q' := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    simp only [meas] at h'
    have hq := (checkOrder rX rZ q).isLt
    have hq' := (checkOrder rX rZ q').isLt
    have ht : t = t' := by
      fin_cases t <;> fin_cases t' <;> simp at h' ⊢ <;> omega
    subst ht
    refine ⟨rfl, (checkOrder rX rZ).injective (Fin.ext ?_)⟩
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype ι] [DecidableEq ι] in
theorem measPauli_round (k : Fin (numMeas (round HX HZ))) :
    measPauli (round HX HZ) k =
      checkOp HX HZ ((checkOrder rX rZ).symm ⟨k.val, by simpa using k.isLt⟩) :=
  (measPauli_map_mpp _ k).trans (by simp)

omit [Fintype ι] [DecidableEq ι] in
theorem measStep_round (k : Fin (numMeas (round HX HZ))) :
    (measStep (round HX HZ) k).val = k.val :=
  measStep_map_mpp _ k

/-- The measurement of check `q` within one round. -/
noncomputable def roundIdx (q : CheckIdx rX rZ) : Fin (numMeas (round HX HZ)) :=
  ⟨checkOrder rX rZ q, by simp⟩

omit [Fintype ι] [DecidableEq ι] in
theorem measPauli_roundIdx (q : CheckIdx rX rZ) :
    measPauli (round HX HZ) (roundIdx HX HZ q) = checkOp HX HZ q := by
  rw [measPauli_round]
  simp [roundIdx]

omit [Fintype ι] [DecidableEq ι] in
theorem measStep_roundIdx (q : CheckIdx rX rZ) :
    (measStep (round HX HZ) (roundIdx HX HZ q)).val = checkOrder rX rZ q :=
  measStep_round _ _ _

theorem measPauli_meas_zero (q : CheckIdx rX rZ) :
    measPauli (circuit HX HZ) (meas HX HZ 0 q) = checkOp HX HZ q ∧
      cliffordPrefix (circuit HX HZ) (measStep (circuit HX HZ) (meas HX HZ 0 q)).val = 1 := by
  have hq := (checkOrder rX rZ q).isLt
  obtain ⟨h1, h2⟩ := measPauli_measStep_append_left _ _ (meas HX HZ 0 q) (roundIdx HX HZ q)
    (by simp [meas, roundIdx])
  refine ⟨h1.trans (measPauli_roundIdx _ _ _), ?_⟩
  rw [show (measStep (circuit HX HZ) (meas HX HZ 0 q)).val = checkOrder rX rZ q from
    h2.trans (measStep_roundIdx _ _ _)]
  exact (cliffordPrefix_append_of_le _ _ (by simp)).trans (cliffordPrefix_round _ _ _)

theorem measPauli_meas_one (q : CheckIdx rX rZ) :
    measPauli (circuit HX HZ) (meas HX HZ 1 q) = checkOp HX HZ q ∧
      cliffordPrefix (circuit HX HZ) (measStep (circuit HX HZ) (meas HX HZ 1 q)).val = 1 := by
  have hq := (checkOrder rX rZ q).isLt
  let m₁ : Fin (numMeas (round HX HZ ++ ((cnotLayer ι).map CircuitInstr.gate ++ round HX HZ))) :=
    ⟨checkOrder rX rZ q, by simp [numMeas_append]; omega⟩
  obtain ⟨h1, h2⟩ := measPauli_measStep_append_right _ _ (meas HX HZ 1 q) m₁ (by simp [meas, m₁])
  obtain ⟨h3, h4⟩ := measPauli_measStep_append_left _ _ m₁ (roundIdx HX HZ q) rfl
  refine ⟨h1.trans (h3.trans (measPauli_roundIdx _ _ _)), ?_⟩
  rw [show (measStep (circuit HX HZ) (meas HX HZ 1 q)).val =
      (round HX HZ).length + checkOrder rX rZ q from
      h2.trans (by rw [h4, measStep_roundIdx])]
  refine (cliffordPrefix_length_add _ _ _).trans ?_
  rw [cliffordPrefix_append_of_le _ _ (by simp), cliffordPrefix_round, cliffordAut_round,
    one_mul]

theorem measPauli_meas_two (q : CheckIdx rX rZ) :
    measPauli (circuit HX HZ) (meas HX HZ 2 q) = checkOp HX HZ q ∧
      cliffordPrefix (circuit HX HZ) (measStep (circuit HX HZ) (meas HX HZ 2 q)).val =
        PauliAut.transversalCNOT ι := by
  have hq := (checkOrder rX rZ q).isLt
  let m₁ : Fin (numMeas (round HX HZ ++ ((cnotLayer ι).map CircuitInstr.gate ++ round HX HZ))) :=
    ⟨numChecks rX rZ + checkOrder rX rZ q, by simp [numMeas_append]⟩
  let m₂ : Fin (numMeas ((cnotLayer ι).map CircuitInstr.gate ++ round HX HZ)) :=
    ⟨checkOrder rX rZ q, by simp [numMeas_append]⟩
  obtain ⟨h1, h2⟩ := measPauli_measStep_append_right _ _ (meas HX HZ 2 q) m₁
    (by simp [meas, m₁]; ring)
  obtain ⟨h3, h4⟩ := measPauli_measStep_append_right _ _ m₁ m₂ (by simp [m₁, m₂])
  obtain ⟨h5, h6⟩ := measPauli_measStep_append_right _ _ m₂ (roundIdx HX HZ q)
    (by simp [m₂, roundIdx])
  refine ⟨h1.trans (h3.trans (h5.trans (measPauli_roundIdx _ _ _))), ?_⟩
  rw [show (measStep (circuit HX HZ) (meas HX HZ 2 q)).val = (round HX HZ).length +
      ((round HX HZ).length + (((cnotLayer ι).map CircuitInstr.gate).length +
        checkOrder rX rZ q)) from h2.trans (by rw [h4, h6, measStep_roundIdx])]
  refine (cliffordPrefix_length_add _ _ _).trans ?_
  rw [cliffordPrefix_length_add, cliffordPrefix_length_add, cliffordPrefix_round,
    cliffordAut_round, cliffordAut_cnotLayer]
  simp

/-! ### Detectors -/

theorem backPropSymp_meas_zero (q : CheckIdx rX rZ) :
    (circuit HX HZ).backPropSymp (Pi.single (meas HX HZ 0 q) 1) = (checkOp HX HZ q).toSymp := by
  obtain ⟨h1, h2⟩ := measPauli_meas_zero HX HZ q
  rw [backPropSymp_single, h1, h2, inv_one, PauliAut.one_apply]

theorem backPropSymp_meas_one (q : CheckIdx rX rZ) :
    (circuit HX HZ).backPropSymp (Pi.single (meas HX HZ 1 q) 1) = (checkOp HX HZ q).toSymp := by
  obtain ⟨h1, h2⟩ := measPauli_meas_one HX HZ q
  rw [backPropSymp_single, h1, h2, inv_one, PauliAut.one_apply]

theorem backPropSymp_meas_two (q : CheckIdx rX rZ) :
    (circuit HX HZ).backPropSymp (Pi.single (meas HX HZ 2 q) 1) =
      (PauliAut.transversalCNOT ι (checkOp HX HZ q)).toSymp := by
  obtain ⟨h1, h2⟩ := measPauli_meas_two HX HZ q
  rw [backPropSymp_single, h1, h2, PauliAut.inv_transversalCNOT]

/-- The checks of the round before the CNOT whose product is compared with check `q` after it:
the CNOT maps the control `X` check to the product of the `X` checks of both blocks and the target
`Z` check to the product of the `Z` checks of both blocks (arXiv:2403.03272v2, §III). -/
def cnotPre : CheckIdx rX rZ → Finset (CheckIdx rX rZ)
  | (false, .inl i) => {(false, .inl i), (true, .inl i)}
  | (true, .inr j) => {(true, .inr j), (false, .inr j)}
  | q => {q}

omit [DecidableEq ι] in
theorem toSymp_transversalCNOT_checkOp [DecidableEq ι] (q : CheckIdx rX rZ) :
    (PauliAut.transversalCNOT ι (checkOp HX HZ q)).toSymp =
      ∑ q' ∈ cnotPre q, (checkOp HX HZ q').toSymp := by
  rcases q with ⟨b, i | j⟩ <;> cases b <;>
    · simp only [cnotPre, Finset.sum_insert, Finset.mem_singleton, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and, not_false_eq_true,
        Finset.sum_singleton, PauliAut.transversalCNOT_apply]
      funext s
      rcases s with ⟨b', k⟩ | ⟨b', k⟩ <;> cases b' <;>
        simp [checkOp, blockVec, Pauli.transversalCNOTFun, GenPauli.toSymp, Symp.mk]

theorem backPropSymp_sum {α : Type*} (s : Finset α) (w : α → Fin (circuit HX HZ).numMeas → F2) :
    (circuit HX HZ).backPropSymp (∑ a ∈ s, w a) = ∑ a ∈ s, (circuit HX HZ).backPropSymp (w a) := by
  simp only [backPropSymp, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- The measurements whose parity is detector `d`. A detector `Sum.inl q` compares check `q` in
the first two rounds; a detector `Sum.inr q` compares check `q` after the CNOT with the product of
the checks `cnotPre q` before it (arXiv:2403.03272v2, §III; arXiv:2406.17653v2, SI). -/
noncomputable def detRow :
    CheckIdx rX rZ ⊕ CheckIdx rX rZ → Fin (circuit HX HZ).numMeas → F2
  | .inl q => Pi.single (meas HX HZ 1 q) 1 + Pi.single (meas HX HZ 0 q) 1
  | .inr q => Pi.single (meas HX HZ 2 q) 1 + ∑ q' ∈ cnotPre q, Pi.single (meas HX HZ 1 q') 1

/-- The detectors of the circuit, with any logical observables `obs`. -/
noncomputable def detectors {O : Type*} [Fintype O]
    (obs : Matrix O (Fin (circuit HX HZ).numMeas) F2) :
    DetectorData (circuit HX HZ) (CheckIdx rX rZ ⊕ CheckIdx rX rZ) O :=
  ⟨Matrix.of (detRow HX HZ), obs⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem add_self_symp {κ : Type*} (v : Symp κ F2) : v + v = 0 := by
  rw [← two_smul F2, show (2 : F2) = 0 by decide, zero_smul]

theorem backPropSymp_detRow (d : CheckIdx rX rZ ⊕ CheckIdx rX rZ) :
    (circuit HX HZ).backPropSymp (detRow HX HZ d) = 0 := by
  rcases d with q | q
  · rw [detRow, backPropSymp_add, backPropSymp_meas_one, backPropSymp_meas_zero, add_self_symp]
  · rw [detRow, backPropSymp_add, backPropSymp_meas_two, backPropSymp_sum,
      toSymp_transversalCNOT_checkOp]
    simp only [backPropSymp_meas_one]
    exact add_self_symp _

/-- **Determinism without faults.** Every detector back-propagates to the identity, so it is
deterministic for every initial stabilizer state (arXiv:2403.03272v2, §III; arXiv:2406.17653v2,
SI). -/
theorem detectors_isDeterministic {O : Type*} [Fintype O]
    (obs : Matrix O (Fin (circuit HX HZ).numMeas) F2) (S : StabCode (Bool × ι)) :
    (detectors HX HZ obs).IsDeterministic S :=
  fun d => deterministicCheck_of_backPropSymp_eq_zero (backPropSymp_detRow HX HZ d) S

/-! ### Steps of the measurements -/

theorem measStep_meas_zero (q : CheckIdx rX rZ) :
    (measStep (circuit HX HZ) (meas HX HZ 0 q)).val = checkOrder rX rZ q :=
  (measPauli_measStep_append_left _ _ (meas HX HZ 0 q) (roundIdx HX HZ q)
    (by simp [meas, roundIdx])).2.trans (measStep_roundIdx _ _ _)

theorem measStep_meas_one (q : CheckIdx rX rZ) :
    (measStep (circuit HX HZ) (meas HX HZ 1 q)).val = numChecks rX rZ + checkOrder rX rZ q := by
  have hq := (checkOrder rX rZ q).isLt
  let m₁ : Fin (numMeas (round HX HZ ++ ((cnotLayer ι).map CircuitInstr.gate ++ round HX HZ))) :=
    ⟨checkOrder rX rZ q, by simp [numMeas_append]; omega⟩
  refine (measPauli_measStep_append_right _ _ (meas HX HZ 1 q) m₁ (by simp [meas, m₁])).2.trans ?_
  rw [(measPauli_measStep_append_left _ _ m₁ (roundIdx HX HZ q) rfl).2, measStep_roundIdx,
    length_round]

theorem measStep_meas_two (q : CheckIdx rX rZ) :
    (measStep (circuit HX HZ) (meas HX HZ 2 q)).val =
      numChecks rX rZ + (numChecks rX rZ + (Fintype.card ι + checkOrder rX rZ q)) := by
  have hq := (checkOrder rX rZ q).isLt
  let m₁ : Fin (numMeas (round HX HZ ++ ((cnotLayer ι).map CircuitInstr.gate ++ round HX HZ))) :=
    ⟨numChecks rX rZ + checkOrder rX rZ q, by simp [numMeas_append]⟩
  let m₂ : Fin (numMeas ((cnotLayer ι).map CircuitInstr.gate ++ round HX HZ)) :=
    ⟨checkOrder rX rZ q, by simp [numMeas_append]⟩
  refine (measPauli_measStep_append_right _ _ (meas HX HZ 2 q) m₁
    (by simp [meas, m₁]; ring)).2.trans ?_
  rw [(measPauli_measStep_append_right _ _ m₁ m₂ (by simp [m₁, m₂])).2,
    (measPauli_measStep_append_right _ _ m₂ (roundIdx HX HZ q) (by simp [m₂, roundIdx])).2,
    measStep_roundIdx, length_round, List.length_map, length_cnotLayer]

/-! ### The fault model and the decoding hypergraph -/

theorem length_circuit :
    (circuit HX HZ).length = 3 * numChecks rX rZ + Fintype.card ι := by
  simp [circuit]
  ring

/-- The three time slices of data errors: before the second round, just before the CNOT, and
just after it. -/
def sliceStep (t : Fin 3) : Fin ((circuit HX HZ).length + 1) :=
  ⟨![numChecks rX rZ, 2 * numChecks rX rZ, 2 * numChecks rX rZ + Fintype.card ι] t, by
    rw [length_circuit]
    fin_cases t <;> simp <;> omega⟩

/-- The fault mechanisms: a readout flip of a measurement, or a single-qubit Pauli error at a
slice. -/
abbrev Mech := Fin (circuit HX HZ).numMeas ⊕ (Fin 3 × (Bool × ι) × SinglePauliType)

/-- The fault model: a readout flip of any measurement, and a single-qubit Pauli error on any
qubit at any of the three slices (`sliceStep`). It is the restricted noise model of the module
docstring. -/
noncomputable def faultModel : FaultModel (circuit HX HZ) where
  Mech := Mech HX HZ
  step := Sum.elim (fun _ => 0) fun a => sliceStep HX HZ a.1
  pauli := Sum.elim (fun _ => 1) fun a => a.2.2.toPauli a.2.1
  roFlip := Sum.elim (fun m => Pi.single m 1) fun _ => 0

variable {O : Type*} [Fintype O] (obs : Matrix O (Fin (circuit HX HZ).numMeas) F2)

/-- The decoding hypergraph: one vertex per detector and one hyperedge per fault mechanism
(arXiv:2403.03272v2, §II). -/
noncomputable def hypergraph :
    DistProblem (CheckIdx rX rZ ⊕ CheckIdx rX rZ) O (Mech HX HZ) :=
  dem (circuit HX HZ) (detectors HX HZ obs) (faultModel HX HZ)

theorem hypergraph_H_apply (d : CheckIdx rX rZ ⊕ CheckIdx rX rZ) (μ : Mech HX HZ) :
    (hypergraph HX HZ obs).H d μ = (Matrix.of (detRow HX HZ) *ᵥ (faultModel HX HZ).flipVec μ) d :=
  rfl

theorem hypergraph_H_readout (d : CheckIdx rX rZ ⊕ CheckIdx rX rZ)
    (m : Fin (circuit HX HZ).numMeas) :
    (hypergraph HX HZ obs).H d (Sum.inl m) = detRow HX HZ d m := by
  rw [hypergraph_H_apply]
  simp [FaultModel.flipVec, faultModel, Matrix.mulVec, dotProduct_single]

theorem of_detRow_mulVec (v : Fin (circuit HX HZ).numMeas → F2)
    (d : CheckIdx rX rZ ⊕ CheckIdx rX rZ) :
    (Matrix.of (detRow HX HZ) *ᵥ v) d = detRow HX HZ d ⬝ᵥ v :=
  rfl

theorem detRow_inl_meas_one (q q₀ : CheckIdx rX rZ) :
    detRow HX HZ (.inl q) (meas HX HZ 1 q₀) = if q₀ = q then 1 else 0 := by
  simp [detRow, Pi.single_apply, meas_inj]

theorem detRow_inr_meas_one (q q₀ : CheckIdx rX rZ) :
    detRow HX HZ (.inr q) (meas HX HZ 1 q₀) = if q₀ ∈ cnotPre q then 1 else 0 := by
  simp [detRow, Pi.single_apply, meas_inj, Finset.sum_apply]

/-- **The weight-3 hyperedge.** A measurement error on a `Z` check of the control block in the
round just before the CNOT flips exactly three detectors: the comparison with the round before,
the comparison of the same check across the CNOT, and the target-block comparison across the CNOT,
which contains the control check (arXiv:2403.03272v2, §III: "A measurement error on `𝒵ₜ¹` will
thus flip three checks"). -/
theorem hyperedge_readout_control_Z (j : Fin rZ) :
    (hypergraph HX HZ obs).hyperedge (Sum.inl (meas HX HZ 1 (false, .inr j))) =
      {.inl (false, .inr j), .inr (false, .inr j), .inr (true, .inr j)} := by
  ext d
  rw [DistProblem.mem_hyperedge, hypergraph_H_readout]
  rcases d with q | q
  · rw [detRow_inl_meas_one]
    rcases q with ⟨b, i | j'⟩ <;> cases b <;> simp [eq_comm]
  · rw [detRow_inr_meas_one]
    rcases q with ⟨b, i | j'⟩ <;> cases b <;> simp [cnotPre, eq_comm]

/-- The hyperedge of `hyperedge_readout_control_Z` has order three. -/
theorem order_readout_control_Z (j : Fin rZ) :
    (hypergraph HX HZ obs).order (Sum.inl (meas HX HZ 1 (false, .inr j))) = 3 := by
  rw [DistProblem.order, hyperedge_readout_control_Z]
  simp

/-- The analogous weight-3 hyperedge for an `X` check of the target block. -/
theorem hyperedge_readout_target_X (i : Fin rX) :
    (hypergraph HX HZ obs).hyperedge (Sum.inl (meas HX HZ 1 (true, .inl i))) =
      {.inl (true, .inl i), .inr (true, .inl i), .inr (false, .inl i)} := by
  ext d
  rw [DistProblem.mem_hyperedge, hypergraph_H_readout]
  rcases d with q | q
  · rw [detRow_inl_meas_one]
    rcases q with ⟨b, i' | j⟩ <;> cases b <;> simp [eq_comm]
  · rw [detRow_inr_meas_one]
    rcases q with ⟨b, i' | j⟩ <;> cases b <;> simp [cnotPre, eq_comm]

/-! ### Data errors at the CNOT -/

theorem cliffordPrefix_sliceStep_one :
    cliffordPrefix (circuit HX HZ) (sliceStep HX HZ 1).val = 1 := by
  have h : (sliceStep HX HZ 1).val = (round HX HZ).length + ((round HX HZ).length + 0) := by
    simp [sliceStep]
    ring
  rw [h]
  refine (cliffordPrefix_length_add _ _ _).trans ?_
  rw [cliffordPrefix_length_add, cliffordPrefix_zero, cliffordAut_round]
  simp

theorem pauliFlipVec_sliceStep_one_meas_zero (E : Pauli (Bool × ι)) (q : CheckIdx rX rZ) :
    (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 1) E (meas HX HZ 0 q) = 0 := by
  have hq := (checkOrder rX rZ q).isLt
  have h : ¬ (sliceStep HX HZ 1).val ≤ (measStep (circuit HX HZ) (meas HX HZ 0 q)).val := by
    rw [measStep_meas_zero]
    simp [sliceStep]
    omega
  simp only [pauliFlipVec, h, ↓reduceIte]

theorem pauliFlipVec_sliceStep_one_meas_one (E : Pauli (Bool × ι)) (q : CheckIdx rX rZ) :
    (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 1) E (meas HX HZ 1 q) = 0 := by
  have hq := (checkOrder rX rZ q).isLt
  have h : ¬ (sliceStep HX HZ 1).val ≤ (measStep (circuit HX HZ) (meas HX HZ 1 q)).val := by
    rw [measStep_meas_one]
    simp [sliceStep]
    omega
  simp only [pauliFlipVec, h, ↓reduceIte]

/-- An error just before the CNOT is seen by the last round after propagation through it. -/
theorem pauliFlipVec_sliceStep_one_meas_two (E : Pauli (Bool × ι)) (q : CheckIdx rX rZ) :
    (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 1) E (meas HX HZ 2 q) =
      Symp.form (PauliAut.transversalCNOT ι E).toSymp (checkOp HX HZ q).toSymp := by
  have h : (sliceStep HX HZ 1).val ≤ (measStep (circuit HX HZ) (meas HX HZ 2 q)).val := by
    rw [measStep_meas_two]
    simp [sliceStep]
    omega
  simp only [pauliFlipVec, h, ↓reduceIte]
  rw [cliffordBetween, (measPauli_meas_two HX HZ q).2, (measPauli_meas_two HX HZ q).1,
    cliffordPrefix_sliceStep_one, inv_one, mul_one]

/-- **Copied errors.** An `X` error on qubit `k` of the control block just before the CNOT flips
exactly the `Z` detectors across the CNOT, in both blocks, whose check contains `k`: the CNOT
copies it to the target block (arXiv:2403.03272v2, Fig. 1(b) and §II: "These transferred errors
flip the same stabilizers on both logical qubits after the CNOT"). -/
theorem mem_hyperedge_data_X_control (k : ι) (d : CheckIdx rX rZ ⊕ CheckIdx rX rZ) :
    d ∈ (hypergraph HX HZ obs).hyperedge (Sum.inr (1, (false, k), .X)) ↔
      ∃ b j, d = .inr (b, .inr j) ∧ HZ j k = 1 := by
  rw [DistProblem.mem_hyperedge, hypergraph_H_apply]
  have hv : (faultModel HX HZ).flipVec (Sum.inr (1, (false, k), .X)) =
      (circuit HX HZ).pauliFlipVec (sliceStep HX HZ 1) (Pauli.X (false, k)) := by
    simp [FaultModel.flipVec, faultModel, SinglePauliType.toPauli]
  rw [hv]
  rcases d with q | q
  · rw [of_detRow_mulVec, detRow, add_dotProduct, single_dotProduct, single_dotProduct,
      pauliFlipVec_sliceStep_one_meas_zero, pauliFlipVec_sliceStep_one_meas_one]
    simp
  · rw [of_detRow_mulVec, detRow, add_dotProduct, sum_dotProduct, single_dotProduct]
    simp only [single_dotProduct, one_mul, pauliFlipVec_sliceStep_one_meas_one,
      Finset.sum_const_zero, add_zero, pauliFlipVec_sliceStep_one_meas_two]
    rcases q with ⟨b, i | j⟩ <;> cases b <;>
      simp [checkOp, blockVec, Pauli.transversalCNOTFun, GenPauli.toSymp, Symp.form_mk,
        dotProduct, Fintype.sum_prod_type, Pi.single_apply]

end TransversalCNOTDem

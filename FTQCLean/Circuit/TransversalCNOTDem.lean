/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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
  the circuit, its detectors and its fault model. The decoding hypergraph is
  `dem (circuit HX HZ) (detectors HX HZ obs) (faultModel HX HZ)`.
* `TransversalCNOTDem.detectors_isDeterministic`: without faults every detector is deterministic,
  for every initial stabilizer code.
* `TransversalCNOTDem.hyperedge_readout_control_Z`, `order_readout_control_Z`: a measurement error
  on a `Z` check of the control block in the round just before the CNOT flips exactly three
  detectors (arXiv:2403.03272v2, §III: "A measurement error on `𝒵ₜ¹` will thus flip three checks").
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

end TransversalCNOTDem
end TransversalCNOTDem

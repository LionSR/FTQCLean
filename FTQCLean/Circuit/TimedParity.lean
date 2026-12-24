/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Timed

/-!
# Parities of repeated measurements in timed circuits

A qubit of a timed circuit (`Circuit/Timed.lean`) can be measured in several steps, for example the
ancilla of a check that is measured in every round and never reset (`1009.3686`, Fig. 1). A parity
of the outcomes then needs a weight for every step: `u n q` is the weight of the outcome of the
qubit `q` in step `n`. The parities `parityMask u` of `Semantics/CheckRegion.lean` are those whose
weight does not depend on the step.

The regions of such parities obey the same pull-back rule `TimedOp.Pull`, with the weight of the
present step (`TimedCircuit.IsStepRegion`), and all statements about regions remain true.

## Main definitions

* `FlatCircuit.posMask v c`: the parity in which the measurement at the position `i` of the flat
  circuit has the weight `v i`.
* `TimedCircuit.stepMask u`: the parity with the weight `u n` in step `n`.
* `TimedCircuit.IsStepRegion φ u R`: the family `R` of regions of the parity `u`.
* `TimedCircuit.reportFlip n b q`: the outcome of the measurement of the qubit `q` in step `n`.

## Main statements

* `TimedCircuit.isStepRegion_const`, `TimedCircuit.stepMask_const`: weights that do not depend on
  the step give the regions and parities of `Circuit/Timed.lean`.
* `TimedCircuit.IsStepRegion.stepMask_dotProduct_pauliFlipVec`: a fault flips the parity iff it
  anticommutes with the region at its time.
* `TimedCircuit.stepMask_dotProduct_reportFlip`: a wrong report of one outcome flips the parity iff
  the outcome belongs to it.
* `TimedCircuit.IsStepRegion.cleanDetObsProb_eq`: the noiseless law.
-/

open Matrix Finset FlatCircuit QuantumCircuit

namespace FlatCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The parity of the outcomes in which a measurement of `X` or `Z` on the qubit `q` at the position
`i` of the circuit is included if `v i q = 1`. -/
def posMask (v : ℕ → ι → F2) (c : FlatCircuit ι) : Fin c.numMeas → F2 :=
  fun m => v (c.measStep m) ⬝ᵥ ((c.measPauli m).x + (c.measPauli m).z)

omit [DecidableEq ι] in
theorem posMask_const (u : ι → F2) (c : FlatCircuit ι) :
    posMask (fun _ => u) c = parityMask u c := rfl

/-- **A fault flips a parity iff it anticommutes with the operator of the parity** at the time of
the fault. -/
theorem posMask_dotProduct_pauliFlipVec (v : ℕ → ι → F2) (c : FlatCircuit ι)
    (s : Fin (c.length + 1)) (E : Pauli ι) :
    posMask v c ⬝ᵥ c.pauliFlipVec s E = Symp.form E.toSymp
      (backPropPauli (c.drop s) (posMask (fun i => v (i + s)) (c.drop s))).toSymp := by
  induction c generalizing E v with
  | nil =>
    refine (Fin.sum_univ_zero _).trans ?_
    obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) _ _
    change 0 = Symp.form E.toSymp (1 : Pauli ι).toSymp
    simp
  | cons instr c ih =>
    rcases instr with g | P
    · refine Fin.cases ?_ (fun s => ?_) s
      · refine (Finset.sum_congr rfl fun m _ => congrArg _
          (pauliFlipVec_cons_gate_zero g c E m)).trans ((ih (fun i => v (i + 1)) 0 _).trans ?_)
        change Symp.form (g.toPauliAut E).toSymp
            (backPropPauli c (posMask (fun i => v (i + 1)) c)).toSymp = Symp.form E.toSymp
              (g.toPauliAut⁻¹ (backPropPauli c (posMask (fun i => v (i + 1)) c))).toSymp
        rw [← PauliAut.form_toSymp_apply g.toPauliAut E, PauliAut.apply_inv_apply]
      · exact (Finset.sum_congr rfl fun m _ => congrArg _
          (pauliFlipVec_cons_gate_succ g c s E m)).trans (ih (fun i => v (i + 1)) s E)
    · refine Fin.cases ?_ (fun s => ?_) s
      · have h0 : pauliFlipVec (.mpp P :: c) 0 E (0 : Fin (numMeas c + 1)) =
            Symp.form E.toSymp P.toSymp := by
          simp [pauliFlipVec, measStep_cons_mpp_zero, measPauli_cons_mpp_zero]
        have h1 := ih (fun i => v (i + 1)) 0 E
        change ∑ m : Fin (numMeas c + 1), _ = Symp.form E.toSymp
          ((if v 0 ⬝ᵥ (P.x + P.z) = 1 then P else 1) *
            backPropPauli c (posMask (fun i => v (i + 1)) c)).toSymp
        change ∑ m, posMask (fun i => v (i + 1)) c m * _ = _ at h1
        rw [Fin.sum_univ_succ, h0]
        simp only [pauliFlipVec_cons_mpp_zero_succ]
        change v 0 ⬝ᵥ (P.x + P.z) * _ + ∑ m, posMask (fun i => v (i + 1)) c m * _ = _
        rw [h1, GenPauli.toSymp_mul, map_add]
        congr 1
        rcases F2.eq_zero_or_eq_one (v 0 ⬝ᵥ (P.x + P.z)) with h | h <;> simp [h]
      · have h0 : pauliFlipVec (.mpp P :: c) s.succ E (0 : Fin (numMeas c + 1)) = 0 := by
          simp [pauliFlipVec]
        change ∑ m : Fin (numMeas c + 1), _ = _
        rw [Fin.sum_univ_succ, h0, mul_zero, zero_add]
        simp only [pauliFlipVec_cons_mpp_succ_succ]
        exact ih (fun i => v (i + 1)) s E

/-- The parity `v` **has the region** `r` in the frame `φ` at the start of `c`: it commutes with all
measurements, and it is the measurement of `framed φ r` on the input. -/
structure HasRegionAt (v : ℕ → ι → F2) (c : FlatCircuit ι) (φ : ι → CheckBasis) (r : ι → F2) :
    Prop where
  /-- The operator of the parity at the start of the circuit. -/
  backProp : backPropPauli c (posMask v c) = Pauli.framed φ r
  /-- The operator of the parity commutes with every measurement. -/
  comm : IsCommutingCheck c (posMask v c)

variable {v : ℕ → ι → F2} {c : FlatCircuit ι} {φ φ' : ι → CheckBasis} {r r' : ι → F2}

theorem HasRegionAt.had (h : HasRegionAt (fun i => v (i + 1)) c φ' r) {q : ι}
    (hq : φ q = φ' q → r q = 0) (hφ : ∀ i ≠ q, φ i = φ' i) :
    HasRegionAt v (.gate (.H q) :: c) φ r :=
  ⟨(congrArg (fun P => (PauliAut.hadamard q)⁻¹ P) h.backProp).trans
    (hadamard_inv_framed hq hφ), h.comm⟩

theorem HasRegionAt.cnot (h : HasRegionAt (fun i => v (i + 1)) c φ r') {a t : ι} (hat : a ≠ t)
    (hφ : φ a = φ t) (ha : r a = r' a + if φ a = .Z then r' t else 0)
    (ht : r t = r' t + if φ a = .Z then 0 else r' a) (hr : ∀ i, i ≠ a → i ≠ t → r i = r' i) :
    HasRegionAt v (.gate (.CNOT a t hat) :: c) φ r :=
  ⟨(congrArg (fun P => (PauliAut.cnot a t hat)⁻¹ P) h.backProp).trans
    (cnot_inv_framed hat hφ ha ht hr), h.comm⟩

theorem HasRegionAt.mpp (h : HasRegionAt (fun i => v (i + 1)) c φ r') {b : CheckBasis} {q : ι}
    (hq : φ q ≠ b → v 0 q = 0 ∧ r' q = 0) (hrq : r q = r' q + v 0 q) (hr : ∀ i ≠ q, r i = r' i) :
    HasRegionAt v (.mpp (b.op q) :: c) φ r := by
  have hu : v 0 ⬝ᵥ ((b.op q).x + (b.op q).z) = v 0 q := by
    cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ]
  refine ⟨?_, ?_, h.comm⟩
  · change (if v 0 ⬝ᵥ ((b.op q).x + (b.op q).z) = 1 then b.op q else 1) *
      backPropPauli c (posMask (fun i => v (i + 1)) c) = _
    rw [h.backProp, hu]
    rcases F2.eq_zero_or_eq_one (v 0 q) with h0 | h0
    · have : r = r' := funext fun i => by
        by_cases hi : i = q
        · rw [hi, hrq, h0, add_zero]
        · exact hr i hi
      simp [h0, this]
    have hb : φ q = b := by
      by_contra hb
      exact absurd ((hq hb).1.symm.trans h0) (by decide)
    rw [ite_eq_left h0]
    ext i
    · by_cases hi : i = q
      · subst hi
        cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
          Pauli.framed, hb, hrq, h0, add_comm]
      · cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
          Pauli.framed, hi, hr i hi]
    · by_cases hi : i = q
      · subst hi
        cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
          Pauli.framed, hb, hrq, h0, add_comm]
      · cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
          Pauli.framed, hi, hr i hi]
    · cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
        Pauli.framed, hb]
  · change Symp.form (backPropSymp c (posMask (fun i => v (i + 1)) c)) (b.op q).toSymp = 0
    rw [← toSymp_backPropPauli, h.backProp, Symp.form_apply]
    by_cases hb : φ q = b
    · cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
        Pauli.framed, hb, GenPauli.toSymp]
    · have h1 := (hq hb).2
      cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
        Pauli.framed, h1, GenPauli.toSymp]

end FlatCircuit

section Region

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The pull-back through one operation. -/
theorem TimedOp.Pull.hasRegionAt {u : ι → F2} {φ φ' : ι → CheckBasis} {r r' : ι → F2}
    {op : TimedOp ι} (h : op.Pull u φ φ' r r') (hne : ∀ c t, op = .cnot c t → c ≠ t)
    (hout : ∀ q ∉ op.support, φ q = φ' q ∧ r q = r' q) {v : ℕ → ι → F2}
    (hv : ∀ i < op.instrs.length, v i = u) {c : FlatCircuit ι}
    (hc : HasRegionAt (fun i => v (i + op.instrs.length)) c φ' r') :
    HasRegionAt v (op.instrs ++ c) φ r := by
  have hsame : ∀ q, (φ q = φ' q ∧ r q = r' q) → (∀ i ≠ q, φ i = φ' i ∧ r i = r' i) →
      φ = φ' ∧ r = r' := fun q hq h => by
    constructor <;> funext i <;> by_cases hi : i = q
    · exact hi ▸ hq.1
    · exact (h i hi).1
    · exact hi ▸ hq.2
    · exact (h i hi).2
  cases op with
  | prep b q | idle q =>
    obtain ⟨rfl, rfl⟩ := hsame q h fun i hi => hout i (by simpa [support] using hi)
    exact hc
  | had q =>
    have hr : r = r' := funext fun i => by
      by_cases hi : i = q
      · exact hi ▸ h.2
      · exact (hout i (by simpa [support] using hi)).2
    subst hr
    exact HasRegionAt.had hc h.1 fun i hi => (hout i (by simpa [support] using hi)).1
  | cnot a t =>
    have hat := hne a t rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hφ : φ = φ' := funext fun i => by
      by_cases hi : i = a
      · exact hi ▸ h1
      by_cases hi' : i = t
      · exact hi' ▸ h2
      exact (hout i (by simp [support, hi, hi'])).1
    subst hφ
    simp only [instrs, hat, ne_eq, not_false_eq_true, dite_true] at hc ⊢
    exact HasRegionAt.cnot hc hat h3 h4 h5 fun i hi hi' => (hout i (by simp [support, hi, hi'])).2
  | meas b q =>
    obtain ⟨h1, h2, h3⟩ := h
    have hφ : φ = φ' := funext fun i => by
      by_cases hi : i = q
      · exact hi ▸ h1
      · exact (hout i (by simpa [support] using hi)).1
    subst hφ
    obtain rfl := hv 0 (by simp [instrs])
    exact HasRegionAt.mpp hc h3 h2 fun i hi => (hout i (by simpa [support] using hi)).2

open Classical in
/-- The pull-back through a list of operations on disjoint qubits. -/
theorem FlatCircuit.HasRegionAt.flatMap_instrs {u : ι → F2} {φ φ' : ι → CheckBasis}
    {r r' : ι → F2} {l : List (TimedOp ι)} (hl : l.Nodup)
    (hdis : ∀ op ∈ l, ∀ op' ∈ l, op ≠ op' → Disjoint op.support op'.support)
    (hne : ∀ c t, .cnot c t ∈ l → c ≠ t) (h : ∀ op ∈ l, op.Pull u φ φ' r r') {v : ℕ → ι → F2}
    (hv : ∀ i < (l.flatMap TimedOp.instrs).length, v i = u) {c : FlatCircuit ι}
    (hc : HasRegionAt (fun i => v (i + (l.flatMap TimedOp.instrs).length)) c φ' r') :
    HasRegionAt v (l.flatMap TimedOp.instrs ++ c)
      (fun q => if ∃ op ∈ l, q ∈ op.support then φ q else φ' q)
      (fun q => if ∃ op ∈ l, q ∈ op.support then r q else r' q) := by
  induction l generalizing v with
  | nil => simpa using hc
  | cons op l ih =>
    obtain ⟨hop, hl⟩ := List.nodup_cons.1 hl
    simp only [List.flatMap_cons, List.length_append] at hv hc
    have h1 := ih hl (fun a ha b hb => hdis a (by simp [ha]) b (by simp [hb]))
      (fun c t h => hne c t (by simp [h])) (fun op h' => h op (by simp [h']))
      (v := fun i => v (i + op.instrs.length)) (fun i hi => hv _ (by omega))
      (by simpa only [Nat.add_assoc, Nat.add_comm op.instrs.length] using hc)
    have hout : ∀ q ∈ op.support, ¬ ∃ op' ∈ l, q ∈ op'.support := by
      rintro q hq ⟨op', hop', hq'⟩
      exact disjoint_left.1 (hdis op (by simp) op' (by simp [hop'])
        fun h => hop (h ▸ hop')) hq hq'
    rw [List.flatMap_cons, List.append_assoc]
    refine TimedOp.Pull.hasRegionAt ((h op (by simp)).congr fun q hq => ?_)
      (fun a t h => hne a t (by simp [h])) (fun q hq => ?_) (fun i hi => hv i (by omega)) h1
    · have h2 : ∃ op' ∈ op :: l, q ∈ op'.support := ⟨op, by simp, hq⟩
      simp only [ite_eq_left h2, ite_eq_right (hout q hq), and_self]
    · simp only [List.mem_cons, exists_eq_or_imp, hq, false_or, and_self]

namespace TimedCircuit

variable (C : TimedCircuit ι)

/-! ### The step of a position -/

omit [Fintype ι] in
theorem pos_succ {n : ℕ} (hn : n < C.N) :
    (C.pos (n + 1) : ℕ) = C.pos n + ((C.ops n).toList.flatMap TimedOp.instrs).length := by
  have h1 := congrArg List.length (C.tail_of_lt hn)
  have h2 := (C.tail_suffix_flat hn.le).length_le
  simp only [pos, List.length_append] at h1 ⊢
  omega

omit [Fintype ι] in
theorem pos_mono {n n' : ℕ} (h : n ≤ n') (hn : n' ≤ C.N) : (C.pos n : ℕ) ≤ C.pos n' := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [C.pos_succ (by omega)]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- The step of the instruction at the position `i` of the flat circuit. -/
noncomputable def stepAt (i : ℕ) : ℕ := ((range C.N).filter fun k => (C.pos (k + 1) : ℕ) ≤ i).card

omit [Fintype ι] in
theorem stepAt_eq {n i : ℕ} (hn : n < C.N) (h1 : (C.pos n : ℕ) ≤ i)
    (h2 : i < C.pos (n + 1)) : C.stepAt i = n := by
  have : (range C.N).filter (fun k => (C.pos (k + 1) : ℕ) ≤ i) = range n := by
    ext k
    simp only [mem_filter, mem_range]
    refine ⟨fun ⟨hk, h⟩ => ?_, fun hk => ⟨by omega, (C.pos_mono hk hn.le).trans h1⟩⟩
    by_contra hkn
    have := C.pos_mono (n := n + 1) (n' := k + 1) (by omega) (by omega)
    omega
  rw [stepAt, this, card_range]

/-- **The parity with the weight `u n q`** for the outcome of the qubit `q` in step `n`. -/
noncomputable def stepMask (u : ℕ → ι → F2) : Fin C.flat.numMeas → F2 :=
  posMask (fun i => u (C.stepAt i)) C.flat

theorem stepMask_const (u : ι → F2) : C.stepMask (fun _ => u) = parityMask u C.flat := rfl

/-! ### Regions -/

variable {C} {φ : ℕ → ι → CheckBasis} {u : ℕ → ι → F2} {R : ℕ → ι → F2}

variable (C) in
/-- **A family of regions** of a parity whose weights depend on the step: `R n` is the region of the
parity `u` at the start of step `n`, in the frame `φ n`. It is empty at the end and changes in every
step by the rule `TimedOp.Pull`. -/
structure IsStepRegion (φ : ℕ → ι → CheckBasis) (u R : ℕ → ι → F2) : Prop where
  /-- At the end of the circuit the region is empty. -/
  last : R C.N = 0
  /-- The pull-back through an operation. -/
  pull : ∀ n < C.N, ∀ op ∈ C.ops n, op.Pull (u n) (φ n) (φ (n + 1)) (R n) (R (n + 1))
  /-- Nothing changes on a qubit without operation. -/
  stay : ∀ n < C.N, ∀ q, (∀ op ∈ C.ops n, q ∉ op.support) →
    φ n q = φ (n + 1) q ∧ R n q = R (n + 1) q

omit [Fintype ι] in
/-- For weights that do not depend on the step these are the families of `Circuit/Timed.lean`. -/
theorem isStepRegion_const {u : ι → F2} : C.IsStepRegion φ (fun _ => u) R ↔ C.IsRegion φ u R :=
  ⟨fun h => ⟨h.last, h.pull, h.stay⟩, fun h => ⟨h.last, h.pull, h.stay⟩⟩

/-- **The region at the start of step `n`** is `R n`. -/
theorem IsStepRegion.hasRegionAt_tail (h : C.IsStepRegion φ u R) {n : ℕ} (hn : n ≤ C.N) :
    HasRegionAt (fun i => u (C.stepAt (i + C.pos n))) (C.tail n) (φ n) (R n) := by
  classical
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [C.tail_of_le le_rfl, h.last]
    exact ⟨(Pauli.framed_zero _).symm, trivial⟩
  | of_succ n hn ih =>
    have hp := C.pos_succ hn
    have h1 := HasRegionAt.flatMap_instrs (u := u n) (v := fun i => u (C.stepAt (i + C.pos n)))
      (C.ops n).nodup_toList
      (fun a ha b hb => C.disjoint n a (mem_toList.1 ha) b (mem_toList.1 hb))
      (fun c t h => C.cnot_ne n c t (mem_toList.1 h))
      (fun op hop => h.pull n hn op (mem_toList.1 hop))
      (fun i hi => by rw [C.stepAt_eq hn (Nat.le_add_left _ _) (by omega)])
      (by simpa only [hp, Nat.add_assoc, Nat.add_comm (C.pos n : ℕ)] using ih)
    rw [C.tail_of_lt hn]
    convert h1 using 1 <;> funext q <;> split_ifs with hq
    · rfl
    · exact (h.stay n hn q fun op hop hq' => hq ⟨op, mem_toList.2 hop, hq'⟩).1
    · rfl
    · exact (h.stay n hn q fun op hop hq' => hq ⟨op, mem_toList.2 hop, hq'⟩).2

/-- **A fault before step `n` flips the parity `u` iff it anticommutes with the region `R n`.** -/
theorem IsStepRegion.stepMask_dotProduct_pauliFlipVec (h : C.IsStepRegion φ u R) {n : ℕ}
    (hn : n ≤ C.N) (E : Pauli ι) : C.stepMask u ⬝ᵥ C.flat.pauliFlipVec (C.pos n) E =
      ∑ q, (φ n q).flips (E.x q, E.z q) * R n q := by
  rw [stepMask, posMask_dotProduct_pauliFlipVec, C.drop_pos hn, (h.hasRegionAt_tail hn).backProp,
    Pauli.form_toSymp_framed]

omit [Fintype ι] in
/-- Regions with the same frames can be added. -/
theorem IsStepRegion.sum_smul {κ : Type*} [Fintype κ] [Nonempty κ] (s : κ → F2)
    {u : κ → ℕ → ι → F2} {R : κ → ℕ → ι → F2} (h : ∀ k, C.IsStepRegion φ (u k) (R k)) :
    C.IsStepRegion φ (fun n => ∑ k, s k • u k n) (fun n => ∑ k, s k • R k n) where
  last := sum_eq_zero fun k _ => by rw [(h k).last, smul_zero]
  pull n hn op hop := TimedOp.Pull.sum_smul s fun k => (h k).pull n hn op hop
  stay n hn q hq := by
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    refine ⟨((h k₀).stay n hn q hq).1, ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, ((h _).stay n hn q hq).2]

/-- **The noiseless law of a timed circuit with repeated measurements.** Let the qubits start in the
basis states given by `b`, and let the regions at the start of all detectors and observables lie on
qubits whose frame agrees with `b`. Then all detectors and observables are `0` with certainty. -/
theorem IsStepRegion.cleanDetObsProb_eq {D O : Type} [Fintype D] [Fintype O] [DecidableEq D]
    [DecidableEq O] [Nonempty O] (δ : DetectorData C.flat D O) {ud : D → ℕ → ι → F2}
    {uo : O → ℕ → ι → F2} (hd : ∀ d, δ.det d = C.stepMask (ud d))
    (ho : ∀ o, δ.obs o = C.stepMask (uo o)) {Rd : D → ℕ → ι → F2} {Ro : O → ℕ → ι → F2}
    (hRd : ∀ d, C.IsStepRegion φ (ud d) (Rd d)) (hRo : ∀ o, C.IsStepRegion φ (uo o) (Ro o))
    {b : ι → CheckBasis} (hbd : ∀ d q, Rd d 0 q ≠ 0 → φ 0 q = b q)
    (hbo : ∀ o q, Ro o 0 q ≠ 0 → φ 0 q = b q) (x : (D → F2) × (O → F2)) :
    cleanDetObsProb C.flat δ (vecMulVec (productKet b) (star (productKet b))) x =
      if x = (0, 0) then 1 else 0 := by
  have hreg : ∀ s : D ⊕ O → F2, HasRegionAt
      (fun i => ∑ k, s k • Sum.elim ud uo k (C.stepAt i)) C.flat (φ 0)
      (∑ k, s k • Sum.elim Rd Ro k 0) := fun s => by
    have h := (IsStepRegion.sum_smul s (u := Sum.elim ud uo) (R := Sum.elim Rd Ro)
      (by rintro (d | o); exacts [hRd d, hRo o])).hasRegionAt_tail (Nat.zero_le _)
    have h0 : (C.pos 0 : ℕ) = 0 := Nat.sub_self _
    simp only [h0, Nat.add_zero] at h
    exact h
  have hmask : ∀ s : D ⊕ O → F2, s ᵥ* Matrix.fromRows δ.det δ.obs =
      posMask (fun i => ∑ k, s k • Sum.elim ud uo k (C.stepAt i)) C.flat := by
    intro s
    funext m
    have hrow : ∀ i, Matrix.fromRows δ.det δ.obs i m = C.stepMask (Sum.elim ud uo i) m := by
      rintro (d | o)
      · exact congrFun (hd d) m
      · exact congrFun (ho o) m
    simp only [vecMul, dotProduct, hrow]
    simp only [stepMask, posMask, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  refine cleanDetObsProb_eq_ite C.measHermitian_flat δ (fun s => ?_) (fun s => ?_) x
  · rw [hmask]
    exact (hreg s).comm
  · rw [hmask, (hreg s).backProp]
    refine trace_framed_mul_productKet fun q hq => ?_
    by_contra hne
    refine hq ?_
    rw [Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [Pi.smul_apply]
    rcases i with d | o
    · rw [show (Sum.elim Rd Ro (.inl d) 0 : ι → F2) q = 0 from
        not_not.1 (mt (hbd d q) hne), smul_zero]
    · rw [show (Sum.elim Rd Ro (.inr o) 0 : ι → F2) q = 0 from
        not_not.1 (mt (hbo o q) hne), smul_zero]

/-! ### Wrong reports -/

omit [Fintype ι] in
/-- Every measurement of a step has an outcome in the record. -/
theorem exists_measurement {n : ℕ} (hn : n < C.N) {b : CheckBasis} {q : ι}
    (h : .meas b q ∈ C.ops n) :
    ∃ m, C.stepAt (C.flat.measStep m) = n ∧ C.flat.measPauli m = b.op q := by
  have h1 : CircuitInstr.mpp (b.op q) ∈ (C.ops n).toList.flatMap TimedOp.instrs :=
    List.mem_flatMap.2 ⟨_, mem_toList.2 h, by simp [TimedOp.instrs]⟩
  obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.1 h1
  have hp := C.pos_succ hn
  have hlen : (C.pos n : ℕ) + j < C.flat.length := by
    have := (C.pos (n + 1)).isLt
    omega
  have h2 : C.flat[(C.pos n : ℕ) + j] = .mpp (b.op q) := by
    have h3 : (C.flat.drop (C.pos n))[j]'(by rw [List.length_drop]; omega) = .mpp (b.op q) := by
      simp only [C.drop_pos hn.le, C.tail_of_lt hn, List.getElem_append_left hj, hj']
    rwa [List.getElem_drop] at h3
  obtain ⟨m, hm⟩ := exists_measStep_eq C.flat (k := ⟨_, hlen⟩) h2
  refine ⟨m, ?_, ?_⟩
  · rw [hm.1]
    exact C.stepAt_eq hn (Nat.le_add_right _ _) (by simp only; omega)
  · exact hm.2

variable (C)

open Classical in
/-- The outcome of the measurement of the qubit `q` in the basis `b` in step `n`, as a vector: the
effect of a wrong report. It is zero if there is no such measurement. -/
noncomputable def reportFlip (n : ℕ) (b : CheckBasis) (q : ι) : Fin C.flat.numMeas → F2 :=
  if h : ∃ m, C.stepAt (C.flat.measStep m) = n ∧ C.flat.measPauli m = b.op q then
    Pi.single h.choose 1 else 0

variable {C}

/-- **A wrong report flips a parity iff the outcome belongs to the parity.** -/
theorem stepMask_dotProduct_reportFlip (u : ℕ → ι → F2) {n : ℕ} (hn : n < C.N) {b : CheckBasis}
    {q : ι} (h : .meas b q ∈ C.ops n) : C.stepMask u ⬝ᵥ C.reportFlip n b q = u n q := by
  have hex := exists_measurement hn h
  rw [reportFlip, dite_eq_left hex, dotProduct_single, mul_one]
  simp only [stepMask, posMask, hex.choose_spec.1, hex.choose_spec.2]
  cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ]

end TimedCircuit

end Region

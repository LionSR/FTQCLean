/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Semantics.ParityLaw

/-!
# Detecting regions of parities of measurement outcomes

A detector of a syndrome-extraction circuit is a parity of outcomes. Pulled back to an earlier time,
it is a Pauli operator, its *detecting region*; a fault flips the detector exactly when it
anticommutes with the region at its time (Delfosse–Paetznick `2304.05943v2`, Proposition 1). The
region is `backPropPauli` of the rest of the circuit.

In the circuits of CSS codes the region is, on every qubit, `1` or one fixed Pauli operator `X` or
`Z`. We describe it by the *frame* `φ`, which assigns a basis to every qubit, and by the set `r` of
qubits on which it acts: `framed φ r`. A Hadamard gate changes the frame of its qubit, and a `CNOT`
gate acts on two qubits with the same frame.

A parity is given by `u : ι → F2`: it contains the outcome of the qubit `q` if `u q = 1`.

## Main definitions

* `CheckBasis`: the bases `X` and `Z`.
* `FlatCircuit.parityMask u c`: the outcomes in the parity.
* `Pauli.framed φ r`: the operator that acts on the qubits of `r` by the operator of the frame.
* `FlatCircuit.HasRegion u c φ r`: the parity commutes with the measurements of `c`, and its region
  at the start of `c` is `framed φ r`.
* `QuantumCircuit.productKet b`: the product of the states `|0⟩` and `|+⟩`.

## Main statements

* `FlatCircuit.parityMask_dotProduct_pauliFlipVec`: a fault flips the parity iff it anticommutes
  with the region.
* `FlatCircuit.cleanDetObsProb_eq_ite`: if the regions of all sums of the detectors and observables
  have expectation `1` in the input state, all detectors and observables are `0` with certainty.
-/

open Matrix FTQCLean.Semantics QuantumCircuit

/-- The bases of preparations and measurements. -/
inductive CheckBasis where
  /-- The eigenbasis `|+⟩`, `|-⟩` of `X`. -/
  | X
  /-- The eigenbasis `|0⟩`, `|1⟩` of `Z`. -/
  | Z
  deriving DecidableEq, Fintype

namespace CheckBasis

/-- The Pauli operator of a basis on the qubit `q`. -/
def op {ι : Type*} [DecidableEq ι] (b : CheckBasis) (q : ι) : Pauli ι :=
  match b with
  | X => Pauli.X q
  | Z => Pauli.Z q

theorem isHermitian_op {ι : Type*} [Fintype ι] [DecidableEq ι] (b : CheckBasis) (q : ι) :
    (b.op q : Pauli ι).IsHermitian := by
  cases b
  · exact Pauli.isHermitian_X q
  · exact Pauli.isHermitian_Z q

/-- The product of the operators of a basis on the qubits of `v`. -/
def ofVec {ι : Type*} (b : CheckBasis) (v : ι → F2) : Pauli ι :=
  match b with
  | X => Pauli.ofX v
  | Z => Pauli.ofZ v

theorem ofVec_add {ι : Type*} [Fintype ι] (b : CheckBasis) (u v : ι → F2) :
    b.ofVec (u + v) = b.ofVec u * b.ofVec v := by
  cases b
  · exact GenPauli.ofX_add u v
  · exact GenPauli.ofZ_add u v

/-- The component `(x, z)` of an error that anticommutes with the operator of the basis. -/
def flips (b : CheckBasis) (e : F2 × F2) : F2 :=
  match b with
  | X => e.2
  | Z => e.1

/-- The error `(x, z)` that exchanges the two states of the basis. -/
def flipError : CheckBasis → F2 × F2
  | X => (0, 1)
  | Z => (1, 0)

end CheckBasis

namespace Pauli

variable {ι : Type*}

/-- The Pauli operator that acts on the qubits of `r` by the operator of the frame `φ`. -/
def framed (φ : ι → CheckBasis) (r : ι → F2) : Pauli ι :=
  ⟨fun q => if φ q = .X then r q else 0, fun q => if φ q = .Z then r q else 0, 0⟩

theorem framed_x_mul_z (φ : ι → CheckBasis) (r : ι → F2) (q : ι) :
    (framed φ r).x q * (framed φ r).z q = 0 := by
  simp only [framed]
  cases φ q <;> simp

@[simp] theorem framed_zero (φ : ι → CheckBasis) : framed φ 0 = 1 := by
  ext <;> simp [framed]

variable [Fintype ι]

/-- An error anticommutes with a framed operator iff the number of qubits of `r` on which it flips
the basis of the frame is odd. -/
theorem form_toSymp_framed (E : Pauli ι) (φ : ι → CheckBasis) (r : ι → F2) :
    Symp.form E.toSymp (framed φ r).toSymp = ∑ q, (φ q).flips (E.x q, E.z q) * r q := by
  rw [Symp.form_apply]
  simp only [GenPauli.toSymp, Symp.x_mk, Symp.z_mk, framed, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  cases φ q <;> simp [CheckBasis.flips]

end Pauli

namespace FlatCircuit

section Flip

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The outcomes in the parity given by `u`: a measurement of `X` or `Z` on the qubit `q` is
included if `u q = 1`. -/
def parityMask (u : ι → F2) (c : FlatCircuit ι) : Fin c.numMeas → F2 :=
  fun m => u ⬝ᵥ ((c.measPauli m).x + (c.measPauli m).z)

theorem cliffordBetween_cons_zero (instr : CircuitInstr ι) (c : FlatCircuit ι) (t : ℕ) :
    cliffordBetween (instr :: c) 0 (t + 1) = cliffordBetween c 0 t * instr.toPauliAut := by
  simp [cliffordPrefix]

theorem cliffordBetween_cons_succ (instr : CircuitInstr ι) (c : FlatCircuit ι) (s t : ℕ) :
    cliffordBetween (instr :: c) (s + 1) (t + 1) = cliffordBetween c s t := by
  simp [cliffordBetween, cliffordPrefix, mul_assoc]

/-- The flip of a later measurement by a fault in front of the first instruction. -/
theorem flip_cons_zero (instr : CircuitInstr ι) (c : FlatCircuit ι) (E Q : Pauli ι) (t : ℕ) :
    (if 0 ≤ t + 1 then Symp.form (cliffordBetween (instr :: c) 0 (t + 1) E).toSymp Q.toSymp
      else 0) =
    if 0 ≤ t then Symp.form (cliffordBetween c 0 t (instr.toPauliAut E)).toSymp Q.toSymp
      else 0 := by
  rw [cliffordBetween_cons_zero, PauliAut.mul_apply]
  simp only [Nat.zero_le, ite_true]

/-- The flip of a later measurement by a fault behind the first instruction. -/
theorem flip_cons_succ (instr : CircuitInstr ι) (c : FlatCircuit ι) (E Q : Pauli ι) (s t : ℕ) :
    (if s + 1 ≤ t + 1 then
      Symp.form (cliffordBetween (instr :: c) (s + 1) (t + 1) E).toSymp Q.toSymp else 0) =
    if s ≤ t then Symp.form (cliffordBetween c s t E).toSymp Q.toSymp else 0 := by
  rw [cliffordBetween_cons_succ]
  simp only [Nat.add_le_add_iff_right]

theorem pauliFlipVec_cons_gate_zero (g : CliffordGate ι) (c : FlatCircuit ι) (E : Pauli ι)
    (m : Fin c.numMeas) :
    pauliFlipVec (.gate g :: c) 0 E m = pauliFlipVec c 0 (g.toPauliAut E) m :=
  flip_cons_zero (.gate g) c E (c.measPauli m) (c.measStep m).val

theorem pauliFlipVec_cons_gate_succ (g : CliffordGate ι) (c : FlatCircuit ι)
    (s : Fin (c.length + 1)) (E : Pauli ι) (m : Fin c.numMeas) :
    pauliFlipVec (.gate g :: c) s.succ E m = pauliFlipVec c s E m :=
  flip_cons_succ (.gate g) c E (c.measPauli m) s.val (c.measStep m).val

theorem pauliFlipVec_cons_mpp_zero_succ (P : Pauli ι) (c : FlatCircuit ι) (E : Pauli ι)
    (m : Fin c.numMeas) :
    pauliFlipVec (.mpp P :: c) 0 E m.succ = pauliFlipVec c 0 E m :=
  flip_cons_zero (.mpp P) c E (c.measPauli m) (c.measStep m).val

theorem pauliFlipVec_cons_mpp_succ_succ (P : Pauli ι) (c : FlatCircuit ι)
    (s : Fin (c.length + 1)) (E : Pauli ι) (m : Fin c.numMeas) :
    pauliFlipVec (.mpp P :: c) s.succ E m.succ = pauliFlipVec c s E m :=
  flip_cons_succ (.mpp P) c E (c.measPauli m) s.val (c.measStep m).val

/-- **A fault flips a parity iff it anticommutes with the detecting region** at the time of the
fault. -/
theorem parityMask_dotProduct_pauliFlipVec (u : ι → F2) (c : FlatCircuit ι)
    (s : Fin (c.length + 1)) (E : Pauli ι) :
    parityMask u c ⬝ᵥ c.pauliFlipVec s E =
      Symp.form E.toSymp (backPropPauli (c.drop s) (parityMask u (c.drop s))).toSymp := by
  induction c generalizing E with
  | nil =>
    refine (Fin.sum_univ_zero _).trans ?_
    obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) _ _
    change 0 = Symp.form E.toSymp (1 : Pauli ι).toSymp
    simp
  | cons instr c ih =>
    rcases instr with g | P
    · refine Fin.cases ?_ (fun s => ?_) s
      · refine (Finset.sum_congr rfl fun m _ => congrArg _
          (pauliFlipVec_cons_gate_zero g c E m)).trans ((ih 0 _).trans ?_)
        change Symp.form (g.toPauliAut E).toSymp (backPropPauli c (parityMask u c)).toSymp =
          Symp.form E.toSymp (g.toPauliAut⁻¹ (backPropPauli c (parityMask u c))).toSymp
        rw [← PauliAut.form_toSymp_apply g.toPauliAut E, PauliAut.apply_inv_apply]
      · exact (Finset.sum_congr rfl fun m _ => congrArg _
          (pauliFlipVec_cons_gate_succ g c s E m)).trans (ih s E)
    · refine Fin.cases ?_ (fun s => ?_) s
      · have h0 : pauliFlipVec (.mpp P :: c) 0 E (0 : Fin (numMeas c + 1)) =
            Symp.form E.toSymp P.toSymp := by
          simp [pauliFlipVec, measStep_cons_mpp_zero, measPauli_cons_mpp_zero]
        have h1 := ih 0 E
        change ∑ m : Fin (numMeas c + 1), _ = Symp.form E.toSymp
          ((if u ⬝ᵥ (P.x + P.z) = 1 then P else 1) * backPropPauli c (parityMask u c)).toSymp
        change ∑ m, parityMask u c m * _ = _ at h1
        rw [Fin.sum_univ_succ, h0]
        simp only [pauliFlipVec_cons_mpp_zero_succ]
        change u ⬝ᵥ (P.x + P.z) * _ + ∑ m, parityMask u c m * _ = _
        rw [h1, GenPauli.toSymp_mul, map_add]
        congr 1
        rcases F2.eq_zero_or_eq_one (u ⬝ᵥ (P.x + P.z)) with h | h <;> simp [h]
      · have h0 : pauliFlipVec (.mpp P :: c) s.succ E (0 : Fin (numMeas c + 1)) = 0 := by
          simp [pauliFlipVec]
        change ∑ m : Fin (numMeas c + 1), _ = _
        rw [Fin.sum_univ_succ, h0, mul_zero, zero_add]
        simp only [pauliFlipVec_cons_mpp_succ_succ]
        exact ih s E

end Flip

/-! ### Pull-back of framed operators -/

section Pull

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem hadamard_inv_framed {φ φ' : Q → CheckBasis} {r : Q → F2} {q : Q}
    (hq : φ q = φ' q → r q = 0) (hφ : ∀ i ≠ q, φ i = φ' i) :
    (PauliAut.hadamard q)⁻¹ (Pauli.framed φ' r) = Pauli.framed φ r := by
  have e : PauliAut.hadamard q (Pauli.framed φ r) = Pauli.framed φ' r := by
    have hz := Pauli.framed_x_mul_z φ r q
    rw [PauliAut.hadamard_apply, Pauli.hadamardFun, hz]
    ext i
    · by_cases hi : i = q
      · subst hi
        simp only [Function.update_self, Pauli.framed]
        cases h : φ i <;> cases h' : φ' i <;> simp_all
      · simp [Pauli.framed, hi, hφ i hi]
    · by_cases hi : i = q
      · subst hi
        simp only [Function.update_self, Pauli.framed]
        cases h : φ i <;> cases h' : φ' i <;> simp_all
      · simp [Pauli.framed, hi, hφ i hi]
    · simp [Pauli.framed]
  rw [← e, PauliAut.inv_apply_apply]

/-- The region of a `CNOT` gate on two qubits with the same frame: the control picks up the target
in the frame `Z`, the target picks up the control in the frame `X`. -/
theorem cnot_inv_framed {φ : Q → CheckBasis} {r r' : Q → F2} {a t : Q} (hat : a ≠ t)
    (hφ : φ a = φ t) (ha : r a = r' a + if φ a = .Z then r' t else 0)
    (ht : r t = r' t + if φ a = .Z then 0 else r' a) (hr : ∀ i, i ≠ a → i ≠ t → r i = r' i) :
    (PauliAut.cnot a t hat)⁻¹ (Pauli.framed φ r') = Pauli.framed φ r := by
  have h2 : ∀ x : F2, x + x = 0 := by decide
  have e : PauliAut.cnot a t hat (Pauli.framed φ r) = Pauli.framed φ r' := by
    rw [PauliAut.cnot_apply, Pauli.cnotFun]
    ext i
    · by_cases hi : i = t
      · subst hi
        simp only [Function.update_self, Pauli.framed, hφ, ha, ht]
        cases φ i <;> simp [add_assoc, h2]
      · by_cases hi' : i = a
        · subst hi'
          simp only [Function.update_of_ne hi, Pauli.framed, ha]
          cases φ i <;> simp
        · simp [Pauli.framed, hi, hr i hi' hi]
    · by_cases hi : i = a
      · subst hi
        simp only [Function.update_self, Pauli.framed, ← hφ, ha, ht]
        cases φ i <;> simp [add_assoc, h2]
      · by_cases hi' : i = t
        · subst hi'
          simp only [Function.update_of_ne hi, Pauli.framed, ht, hφ]
          cases φ i <;> simp
        · simp [Pauli.framed, hi, hr i hi hi']
    · rfl
  rw [← e, PauliAut.inv_apply_apply]

/-- A parity `u` **has the region** `r` in the frame `φ` at the start of `c`: it commutes with all
measurements, and it is the measurement of `framed φ r` on the input. -/
structure HasRegion (u : Q → F2) (c : FlatCircuit Q) (φ : Q → CheckBasis) (r : Q → F2) : Prop where
  /-- The operator of the parity at the start of the circuit. -/
  backProp : backPropPauli c (parityMask u c) = Pauli.framed φ r
  /-- The operator of the parity commutes with every measurement. -/
  comm : IsCommutingCheck c (parityMask u c)

variable {u : Q → F2} {c : FlatCircuit Q} {φ φ' : Q → CheckBasis} {r r' : Q → F2}

theorem hasRegion_nil (u : Q → F2) (φ : Q → CheckBasis) : HasRegion u [] φ 0 :=
  ⟨(Pauli.framed_zero φ).symm, trivial⟩

theorem HasRegion.had (h : HasRegion u c φ' r) {q : Q} (hq : φ q = φ' q → r q = 0)
    (hφ : ∀ i ≠ q, φ i = φ' i) : HasRegion u (.gate (.H q) :: c) φ r :=
  ⟨(congrArg (fun P => (PauliAut.hadamard q)⁻¹ P) h.backProp).trans
    (hadamard_inv_framed hq hφ), h.comm⟩

theorem HasRegion.cnot (h : HasRegion u c φ r') {a t : Q} (hat : a ≠ t) (hφ : φ a = φ t)
    (ha : r a = r' a + if φ a = .Z then r' t else 0)
    (ht : r t = r' t + if φ a = .Z then 0 else r' a) (hr : ∀ i, i ≠ a → i ≠ t → r i = r' i) :
    HasRegion u (.gate (.CNOT a t hat) :: c) φ r :=
  ⟨(congrArg (fun P => (PauliAut.cnot a t hat)⁻¹ P) h.backProp).trans
    (cnot_inv_framed hat hφ ha ht hr), h.comm⟩

theorem HasRegion.mpp (h : HasRegion u c φ r') {b : CheckBasis} {q : Q}
    (hq : φ q ≠ b → u q = 0 ∧ r' q = 0) (hrq : r q = r' q + u q) (hr : ∀ i ≠ q, r i = r' i) :
    HasRegion u (.mpp (b.op q) :: c) φ r := by
  have hu : u ⬝ᵥ ((b.op q).x + (b.op q).z) = u q := by
    cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ]
  refine ⟨?_, ?_, h.comm⟩
  · change (if u ⬝ᵥ ((b.op q).x + (b.op q).z) = 1 then b.op q else 1) *
      backPropPauli c (parityMask u c) = _
    rw [h.backProp, hu]
    by_cases hb : φ q = b
    · rcases F2.eq_zero_or_eq_one (u q) with h0 | h0
      · have : r = r' := funext fun i => by
          by_cases hi : i = q
          · rw [hi, hrq, h0, add_zero]
          · exact hr i hi
        simp [h0, this]
      · rw [ite_eq_left h0]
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
    · obtain ⟨h0, h1⟩ := hq hb
      have : r = r' := funext fun i => by
        by_cases hi : i = q
        · rw [hi, hrq, h0, add_zero]
        · exact hr i hi
      simp [h0, this]
  · change Symp.form (backPropSymp c (parityMask u c)) (b.op q).toSymp = 0
    rw [← toSymp_backPropPauli, h.backProp, Symp.form_apply]
    by_cases hb : φ q = b
    · cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
        Pauli.framed, hb, GenPauli.toSymp]
    · have h1 := (hq hb).2
      cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
        Pauli.framed, h1, GenPauli.toSymp]

end Pull

/-! ### The noiseless law -/

section Law

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- **If every sum of the detectors and observables has expectation `1` in the input state, all
detectors and observables of the noiseless circuit are `0`** with certainty. -/
theorem cleanDetObsProb_eq_ite {c : FlatCircuit Q} (hc : MeasHermitian c) (δ : DetectorData c D O)
    {ρ : Matrix (Q → F2) (Q → F2) ℂ}
    (hcomm : ∀ s : D ⊕ O → F2, IsCommutingCheck c (s ᵥ* Matrix.fromRows δ.det δ.obs))
    (htr : ∀ s : D ⊕ O → F2,
      (Pauli.toMatrix (backPropPauli c (s ᵥ* Matrix.fromRows δ.det δ.obs)) * ρ).trace = 1)
    (x : (D → F2) × (O → F2)) :
    cleanDetObsProb c δ ρ x = if x = (0, 0) then 1 else 0 := by
  let δ' : DetectorData c Empty (D ⊕ O) :=
    { det := fun d => d.elim, obs := Matrix.fromRows δ.det δ.obs }
  have h := sum_cleanDetObsProb_eq c hc δ' hcomm ρ (Sum.elim x.1 x.2)
  simp only [δ', htr, mul_one] at h
  rw [F2.sum_neg_one_pow_dotProduct, Fintype.sum_unique] at h
  have h2 : cleanDetObsProb c δ ρ x = cleanDetObsProb c δ' ρ (default, Sum.elim x.1 x.2) := by
    unfold cleanDetObsProb Circuit.outcomeProb
    refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    obtain ⟨d, o⟩ := x
    simp only [cleanDetObsReadout, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨Subsingleton.elim _ _, ?_⟩
      funext i
      rcases i with i | i <;> rfl
    · rintro ⟨-, h⟩
      exact ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩
  refine h2.trans (h.trans ?_)
  have h3 : Sum.elim x.1 x.2 = 0 ↔ x = (0, 0) := by
    obtain ⟨d, o⟩ := x
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
      fun h => by rw [h.1, h.2]; funext i; rcases i with i | i <;> rfl⟩
  by_cases hx : x = (0, 0)
  · rw [ite_eq_left (h3.2 hx), ite_eq_left hx, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
    rfl
  · rw [ite_eq_right (mt h3.1 hx), ite_eq_right hx, mul_zero]
    rfl

end Law

end FlatCircuit

namespace QuantumCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The product state** in which the qubit `q` is `|0⟩` if `b q = Z` and `|+⟩` if `b q = X`. -/
noncomputable def productKet (b : Q → CheckBasis) : (Q → F2) → ℂ :=
  fun x => ∏ q, if b q = .Z then (if x q = 0 then 1 else 0) else ((√2)⁻¹ : ℝ)

theorem star_productKet_dotProduct (b : Q → CheckBasis) :
    star (productKet b) ⬝ᵥ productKet b = 1 := by
  have h : ∀ x, star (productKet b) x * productKet b x =
      ∏ q, if b q = .Z then (if x q = 0 then (1 : ℂ) else 0) else 1 / 2 := by
    intro x
    rw [Pi.star_apply, productKet, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    split_ifs
    · simp
    · simp
    · rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
  simp only [dotProduct, h]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum
    (f := fun q (a : F2) => if b q = .Z then (if a = 0 then (1 : ℂ) else 0) else 1 / 2)]
  refine Finset.prod_eq_one fun q _ => ?_
  rw [show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  split_ifs <;> norm_num at *

/-- A framed operator fixes the product state if its frame agrees with the state on its qubits. -/
theorem toMatrix_framed_mulVec_productKet {b φ : Q → CheckBasis} {r : Q → F2}
    (h : ∀ q, r q ≠ 0 → φ q = b q) :
    Pauli.toMatrix (Pauli.framed φ r) *ᵥ productKet b = productKet b := by
  have h2 : ∀ x : F2, x + x = 0 := by decide
  funext t
  set P := Pauli.framed φ r with hP
  have hshift : productKet b (t + P.x) = productKet b t := by
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases hb : b q = .Z
    · have : P.x q = 0 := by
        simp only [hP, Pauli.framed]
        by_cases hr : r q = 0
        · simp [hr]
        · simp [h q hr, hb]
      simp [this]
    · simp [hb]
  have hsum : (Pauli.toMatrix P *ᵥ productKet b) t =
      Pauli.toMatrix P t (t + P.x) * productKet b (t + P.x) := by
    refine Finset.sum_eq_single (t + P.x) (fun s _ hs => ?_) (by simp)
    have h0 : Pauli.toMatrix P t s = 0 := by
      rw [Pauli.toMatrix_apply, ite_eq_right]
      rintro rfl
      exact hs (funext fun q => by simp [add_assoc, h2])
    exact mul_eq_zero_of_left h0 _
  have hx : t = t + P.x + P.x := funext fun q => by simp [add_assoc, h2]
  rw [hsum, Pauli.toMatrix_apply, ite_eq_left hx, hshift]
  by_cases ht : productKet b t = 0
  · rw [ht, mul_zero]
  · have hz : P.z ⬝ᵥ (t + P.x) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [Pi.add_apply, mul_add, mul_comm (P.z q) (P.x q), hP, Pauli.framed_x_mul_z, add_zero]
      simp only [Pauli.framed]
      by_cases hr : r q = 0
      · simp [hr]
      rw [h q hr]
      split_ifs with hb
      · have h1 := Finset.prod_ne_zero_iff.1 ht q (Finset.mem_univ q)
        rw [ite_eq_left hb] at h1
        have : t q = 0 := by
          by_contra h0
          exact h1 (ite_eq_right h0)
        rw [this, mul_zero]
      · rw [zero_mul]
    rw [hz]
    simp [hP, Pauli.framed]

theorem trace_framed_mul_productKet {b φ : Q → CheckBasis} {r : Q → F2}
    (h : ∀ q, r q ≠ 0 → φ q = b q) :
    (Pauli.toMatrix (Pauli.framed φ r) *
      vecMulVec (productKet b) (star (productKet b))).trace = 1 := by
  rw [mul_vecMulVec, trace_vecMulVec, toMatrix_framed_mulVec_productKet h, dotProduct_comm]
  exact star_productKet_dotProduct b

end QuantumCircuit

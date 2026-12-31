/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.Checker
import FTQCLean.Semantics.CircuitBridge

/-!
# Circuits of pulses, controlled-`Z` gates and measurements, and a check of their detectors

The circuits of experiments with neutral atoms consist of rotations `Y(± π / 2)` and `Y(π)` of
single atoms, controlled-`Z` gates and measurements in the `Z` basis. This file defines such
circuits as lists of operations on the qubits `0, …, n - 1`, and gives a fast computation that
checks all detectors of a circuit at once.

A detector is a set of measurements whose total parity does not depend on the random outcomes. The
computation pulls the product of the measured operators back through the circuit to its start. It
does this for up to `K` detectors at the same time: the `X` parts of the operators at all qubits are
the bits of one natural number, the bit `K q + k` for the qubit `q` and the detector `k`, and the
`Z` parts are the bits of a second one. The signs are the bits of a third number.

Source: the detectors of a circuit are those of `2103.02202`, Section 2; the pulses are those of the
circuits of `2506.20661`, Extended Data Fig. 6c.

## Main definitions

* `PulseOp`, `PulseOp.toCircuit`: the operations and their circuit of Clifford gates and
  measurements.
* `PulseOp.rowVec`: the row of a parity matrix for a list of measurements.
* `PulseOp.PackedRows`, `PulseOp.pullBack`: the packed operators and the computation.

## Main results

* `PulseOp.toPauliAut_sqrtY`, `PulseOp.toPauliAut_sqrtYDag`: the action of the rotations by
  `± π / 2` on Pauli operators.
* `PulseOp.pullBack_sound`: **the computation is correct**.
-/

open Matrix FlatCircuit Finset FTQCLean.Cert

/-- An operation of a circuit for neutral atoms. The qubits are natural numbers. -/
inductive PulseOp
  /-- The rotation `Y(π / 2)` of the qubit `q`. -/
  | sqrtY (q : ℕ) : PulseOp
  /-- The rotation `Y(- π / 2)` of the qubit `q`. -/
  | sqrtYDag (q : ℕ) : PulseOp
  /-- The rotation `Y(π)` of the qubit `q`. -/
  | y (q : ℕ) : PulseOp
  /-- The controlled-`Z` gate on the qubits `a` and `b`. -/
  | cz (a b : ℕ) : PulseOp
  /-- The measurement of the qubit `q` in the `Z` basis. -/
  | meas (q : ℕ) : PulseOp
  deriving DecidableEq

namespace PulseOp

/-! ### The circuit -/

section Circuit

variable (n : ℕ) [NeZero n]

/-- The circuit of a list of operations on `n` qubits. The rotation `Y(π / 2)` is the Hadamard gate
followed by `X`, and `Y(- π / 2)` is the Hadamard gate followed by `Z`. -/
def toCircuit : List PulseOp → FlatCircuit (Fin n)
  | [] => []
  | sqrtY q :: L => .gate (.H (Fin.ofNat n q)) :: .gate (.pauli (Pauli.X (Fin.ofNat n q))) ::
      toCircuit L
  | sqrtYDag q :: L => .gate (.H (Fin.ofNat n q)) :: .gate (.pauli (Pauli.Z (Fin.ofNat n q))) ::
      toCircuit L
  | y q :: L => .gate (.pauli (Pauli.Y (Fin.ofNat n q))) :: toCircuit L
  | cz a b :: L => if h : Fin.ofNat n a ≠ Fin.ofNat n b then .gate (.CZ _ _ h) :: toCircuit L
      else toCircuit L
  | meas q :: L => .mpp (Pauli.Z (Fin.ofNat n q)) :: toCircuit L

/-- The rotation `Y(π / 2)` maps `X` to `- Z` and `Z` to `X`. -/
theorem toPauliAut_sqrtY {n : ℕ} (a : Fin n) :
    CliffordCircuit.apply [.H a, .pauli (Pauli.X a)] (Pauli.X a) = -Pauli.Z a ∧
      CliffordCircuit.apply [.H a, .pauli (Pauli.X a)] (Pauli.Z a) = Pauli.X a := by
  constructor
  · change PauliAut.inner (Pauli.X a) (PauliAut.hadamard a (Pauli.X a)) = _
    rw [PauliAut.hadamard_X, PauliAut.inner_apply_of_not_commute]
    simp [Pauli.commute_iff, Symp.form_apply]
  · change PauliAut.inner (Pauli.X a) (PauliAut.hadamard a (Pauli.Z a)) = _
    rw [PauliAut.hadamard_Z, PauliAut.inner_apply_of_commute (Commute.refl _)]

/-- The rotation `Y(- π / 2)` maps `X` to `Z` and `Z` to `- X`. -/
theorem toPauliAut_sqrtYDag {n : ℕ} (a : Fin n) :
    CliffordCircuit.apply [.H a, .pauli (Pauli.Z a)] (Pauli.X a) = Pauli.Z a ∧
      CliffordCircuit.apply [.H a, .pauli (Pauli.Z a)] (Pauli.Z a) = -Pauli.X a := by
  constructor
  · change PauliAut.inner (Pauli.Z a) (PauliAut.hadamard a (Pauli.X a)) = _
    rw [PauliAut.hadamard_X, PauliAut.inner_apply_of_commute (Commute.refl _)]
  · change PauliAut.inner (Pauli.Z a) (PauliAut.hadamard a (Pauli.Z a)) = _
    rw [PauliAut.hadamard_Z, PauliAut.inner_apply_of_not_commute]
    simp [Pauli.commute_iff, Symp.form_apply]

end Circuit

/-- The number of measurements of an operation. -/
def numMeas : PulseOp → ℕ
  | meas _ => 1
  | _ => 0

/-- The row of a parity matrix that belongs to the list `l` of measurements, for a circuit whose
first measurement has the number `j`. -/
def rowVec {n : ℕ} (c : FlatCircuit (Fin n)) (j : ℕ) (l : List ℕ) :
    Fin (FlatCircuit.numMeas c) → F2 :=
  fun m => if j + m.val ∈ l then 1 else 0

/-! ### The computation -/

/-- `K` Pauli operators on many qubits, packed into natural numbers: whether all checks have been
successful, the signs, the `X` parts and the `Z` parts. -/
structure PackedRows where
  /-- Whether all checks have been successful. -/
  ok : Bool
  /-- The signs: the bit `k` belongs to the operator `k`. -/
  sign : ℕ
  /-- The `X` parts: the bit `K q + k` belongs to the operator `k` at the qubit `q`. -/
  xs : ℕ
  /-- The `Z` parts: the bit `K q + k` belongs to the operator `k` at the qubit `q`. -/
  zs : ℕ

/-- The bits of all `K` operators at the qubit `q`. -/
def col (K A q : ℕ) : ℕ := (A >>> (K * q)) % 2 ^ K

/-- Add the bits `v` of the `K` operators at the qubit `q`. -/
def addCol (K A q v : ℕ) : ℕ := A ^^^ (v <<< (K * q))

/-- The packed matrix with the single row `l` at position `k`. -/
def packRow (K k : ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: l => (1 <<< (K * m + k)) ||| packRow K k l

/-- The packed matrix with the given rows, starting with the row `k`. -/
def packFrom (K : ℕ) : ℕ → List (List ℕ) → ℕ
  | _, [] => 0
  | k, l :: rows => packRow K k l ||| packFrom K (k + 1) rows

/-- Pull `K` operators back through one operation. The number `R` is the packed parity matrix, and
`j` is the number of the next measurement. -/
def stepBack (n K R j : ℕ) : PulseOp → PackedRows → PackedRows
  | sqrtY q, s =>
      ⟨s.ok && Nat.blt q n, s.sign ^^^ (col K s.zs q ^^^ (col K s.xs q &&& col K s.zs q)),
        addCol K s.xs q (col K s.xs q ^^^ col K s.zs q),
        addCol K s.zs q (col K s.xs q ^^^ col K s.zs q)⟩
  | sqrtYDag q, s =>
      ⟨s.ok && Nat.blt q n, s.sign ^^^ (col K s.xs q ^^^ (col K s.xs q &&& col K s.zs q)),
        addCol K s.xs q (col K s.xs q ^^^ col K s.zs q),
        addCol K s.zs q (col K s.xs q ^^^ col K s.zs q)⟩
  | y q, s => ⟨s.ok && Nat.blt q n, s.sign ^^^ (col K s.xs q ^^^ col K s.zs q), s.xs, s.zs⟩
  | cz a b, s =>
      ⟨s.ok && (Nat.blt a n && (Nat.blt b n && !Nat.beq a b)),
        s.sign ^^^ (col K s.xs a &&& col K s.xs b), s.xs,
        addCol K (addCol K s.zs a (col K s.xs b)) b (col K s.xs a)⟩
  | meas q, s =>
      ⟨s.ok && (Nat.blt q n && Nat.beq (col K s.xs q) 0), s.sign, s.xs,
        addCol K s.zs q (col K R j)⟩

/-- Pull the `K` products of measured operators back to the start of a circuit. -/
def pullBack (n K R : ℕ) : ℕ → List PulseOp → PackedRows
  | _, [] => ⟨true, 0, 0, 0⟩
  | j, g :: L => stepBack n K R j g (pullBack n K R (j + g.numMeas) L)

/-! ### Correctness -/

section Bits

variable {K : ℕ}

theorem bitAt_col {A q k : ℕ} (hk : k < K) :
    F2.ofNatBit (col K A q) k = F2.ofNatBit A (K * q + k) := by
  simp only [F2.ofNatBit, col, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hk, decide_true,
    Bool.true_and]

theorem col_lt (A q : ℕ) : col K A q < 2 ^ K := Nat.mod_lt _ (by positivity)

theorem bitAt_addCol {A q v q' k : ℕ} (hk : k < K) (hv : v < 2 ^ K) :
    F2.ofNatBit (addCol K A q v) (K * q' + k) =
      F2.ofNatBit A (K * q' + k) + if q' = q then F2.ofNatBit v k else 0 := by
  rw [addCol, F2.ofNatBit_xor]
  congr 1
  simp only [F2.ofNatBit, Nat.testBit_shiftLeft]
  rcases lt_trichotomy q' q with h | h | h
  · have h1 : K * q' + k < K * q :=
      calc K * q' + k < K * q' + K := by omega
        _ = K * (q' + 1) := by ring
        _ ≤ K * q := Nat.mul_le_mul_left _ h
    simp [h.ne, Nat.not_le.2 h1]
  · subst h
    simp
  · have h1 : K * q + K ≤ K * q' + k :=
      calc K * q + K = K * (q + 1) := by ring
        _ ≤ K * q' := Nat.mul_le_mul_left _ h
        _ ≤ _ := Nat.le_add_right _ _
    have h2 : v.testBit (K * q' + k - K * q) = false :=
      Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    simp [h.ne', h2]

theorem testBit_packRow {k k' m : ℕ} (hk : k < K) (hk' : k' < K) :
    ∀ l : List ℕ, (packRow K k l).testBit (K * m + k') = (decide (k = k') && decide (m ∈ l))
  | [] => by simp [packRow]
  | a :: l => by
    have h : K * a + k = K * m + k' ↔ m = a ∧ k = k' := by
      constructor
      · intro h
        have h1 := congrArg (· / K) h
        have h2 := congrArg (· % K) h
        simp only [Nat.mul_add_div (Nat.zero_lt_of_lt hk), Nat.div_eq_of_lt hk,
          Nat.div_eq_of_lt hk', add_zero] at h1
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h2
        exact ⟨h1.symm, h2⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    rw [packRow, Nat.testBit_or, testBit_packRow hk hk' l, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    rw [h]
    tauto

theorem testBit_packFrom {k' m : ℕ} (hk' : k' < K) :
    ∀ (rows : List (List ℕ)) (k : ℕ), k + rows.length ≤ K → k ≤ k' →
      (packFrom K k rows).testBit (K * m + k') = decide (m ∈ rows.getD (k' - k) [])
  | [], k, _, _ => by simp [packFrom]
  | l :: rows, k, hK, hk => by
    rw [List.length_cons] at hK
    rw [packFrom, Nat.testBit_or, testBit_packRow (by omega) hk']
    rcases hk.eq_or_lt with rfl | hlt
    · have h0 : ∀ (rows : List (List ℕ)) (i : ℕ), k < i → i + rows.length ≤ K →
          (packFrom K i rows).testBit (K * m + k) = false := by
        intro rows
        induction rows with
        | nil => simp [packFrom]
        | cons a rows ih =>
          intro i hi hiK
          rw [List.length_cons] at hiK
          rw [packFrom, Nat.testBit_or, testBit_packRow (by omega) hk',
            ih (i + 1) (by omega) (by omega)]
          simp [hi.ne']
      rw [h0 rows (k + 1) (by omega) (by omega)]
      simp
    · rw [testBit_packFrom hk' rows (k + 1) (by omega) hlt]
      obtain ⟨i, rfl⟩ : ∃ i, k' = k + 1 + i := ⟨k' - (k + 1), by omega⟩
      have h1 : k + 1 + i - k = i + 1 := by omega
      rw [h1, List.getD_cons_succ]
      simp [show k ≠ k + 1 + i by omega]

end Bits

section Sound

variable {n : ℕ} [NeZero n] {K : ℕ}

/-- The Pauli operator number `k` of a packed family. -/
def PackedRows.pauli (n K : ℕ) (s : PackedRows) (k : ℕ) : Pauli (Fin n) :=
  ⟨fun q => F2.ofNatBit s.xs (K * q.val + k), fun q => F2.ofNatBit s.zs (K * q.val + k),
    F2.toPhase (F2.ofNatBit s.sign k)⟩

omit [NeZero n] in
theorem toPauliAut_inv_apply {φ : PauliAut (Fin n)} {P Q : Pauli (Fin n)} (h : φ P = Q) :
    φ⁻¹ Q = P := by
  rw [← h, PauliAut.inv_apply_apply]

omit [NeZero n] in
/-- Conjugation by a Pauli operator changes the sign of the operators that anticommute with it. -/
theorem inner_inv_apply (Q P : Pauli (Fin n)) :
    (PauliAut.inner Q)⁻¹ P = Pauli.signed (Symp.form Q.toSymp P.toSymp) P := by
  refine toPauliAut_inv_apply ?_
  rcases F2.eq_zero_or_eq_one (Symp.form Q.toSymp P.toSymp) with h | h
  · rw [h, Pauli.signed_zero, PauliAut.inner_apply_of_form_eq_zero h]
  · rw [h, Pauli.signed_one, PauliAut.inner_apply_of_not_commute, neg_neg]
    rw [Pauli.commute_iff]
    change ¬ Symp.form Q.toSymp P.toSymp = 0
    rw [h]
    exact one_ne_zero

/-- The operators that the computation has to find: the parity `l` of the measurements of the
circuit `c` commutes with all measurements, and the product of its measured operators is `P` at the
start of the circuit. -/
def IsPulledBack (c : FlatCircuit (Fin n)) (j : ℕ) (l : List ℕ) (P : Pauli (Fin n)) : Prop :=
  IsCommutingCheck c (rowVec c j l) ∧ backPropPauli c (rowVec c j l) = P

omit [NeZero n] in
theorem IsPulledBack.gate {c : FlatCircuit (Fin n)} {j : ℕ} {l : List ℕ} {P : Pauli (Fin n)}
    (h : IsPulledBack c j l P) (g : CliffordGate (Fin n)) :
    IsPulledBack (.gate g :: c) j l (g.toPauliAut⁻¹ P) :=
  ⟨h.1, congrArg _ h.2⟩

omit [NeZero n] in
theorem IsPulledBack.mpp {c : FlatCircuit (Fin n)} {j : ℕ} {l : List ℕ} {P : Pauli (Fin n)}
    (h : IsPulledBack c (j + 1) l P) {q : Fin n} (hq : P.x q = 0) :
    IsPulledBack (.mpp (Pauli.Z q) :: c) j l ((if j ∈ l then Pauli.Z q else 1) * P) := by
  have hrow : (fun m : Fin (FlatCircuit.numMeas c) =>
      rowVec (.mpp (Pauli.Z q) :: c) j l m.succ) = rowVec c (j + 1) l := by
    funext m
    simp only [rowVec, Fin.val_succ, show j + (m.val + 1) = j + 1 + m.val by omega]
  constructor
  · refine ⟨?_, ?_⟩
    · rw [hrow, ← toSymp_backPropPauli, h.2]
      simpa [Symp.form_apply] using hq
    · rw [hrow]
      exact h.1
  · change (if (if j + 0 ∈ l then (1 : F2) else 0) = 1 then Pauli.Z q else 1) *
      backPropPauli c (fun m => rowVec (.mpp (Pauli.Z q) :: c) j l m.succ) = _
    rw [hrow, h.2, add_zero]
    by_cases hj : j ∈ l <;> simp [hj]

omit [NeZero n] in
theorem hadamard_inv_apply (j : Fin n) (P : Pauli (Fin n)) :
    (PauliAut.hadamard j)⁻¹ P = Pauli.hadamardFun j P :=
  toPauliAut_inv_apply (Pauli.hadamardFun_hadamardFun j P)

omit [NeZero n] in
theorem cz_inv_apply {a b : Fin n} (h : a ≠ b) (P : Pauli (Fin n)) :
    (PauliAut.cz a b h)⁻¹ P = Pauli.czFun a b P :=
  toPauliAut_inv_apply (Pauli.czFun_czFun h P)

omit [NeZero n] in
/-- The packed operators after a rotation by `± π / 2`. -/
theorem pauli_rotation {s : PackedRows} (a : Fin n) {k v : ℕ} (hk : k < K) (ok : Bool) :
    PackedRows.pauli n K ⟨ok, s.sign ^^^ (v ^^^ (col K s.xs a &&& col K s.zs a)),
        addCol K s.xs a (col K s.xs a ^^^ col K s.zs a),
        addCol K s.zs a (col K s.xs a ^^^ col K s.zs a)⟩ k =
      Pauli.hadamardFun a (Pauli.signed (F2.ofNatBit v k) (s.pauli n K k)) := by
  have hv : col K s.xs a ^^^ col K s.zs a < 2 ^ K := Nat.xor_lt_two_pow (col_lt _ _) (col_lt _ _)
  have h2 : ∀ a b : F2, a + (a + b) = b := by decide
  have h3 : ∀ a b : F2, b + (a + b) = a := by decide
  ext i
  · by_cases hi : i = a
    · subst hi
      simp [PackedRows.pauli, Pauli.hadamardFun, Pauli.signed, bitAt_addCol hk hv, F2.ofNatBit_xor,
        bitAt_col hk, h2]
    · simp [PackedRows.pauli, Pauli.hadamardFun, Pauli.signed, bitAt_addCol hk hv, hi,
        Fin.val_inj]
  · by_cases hi : i = a
    · subst hi
      simp [PackedRows.pauli, Pauli.hadamardFun, Pauli.signed, bitAt_addCol hk hv, F2.ofNatBit_xor,
        bitAt_col hk, h3]
    · simp [PackedRows.pauli, Pauli.hadamardFun, Pauli.signed, bitAt_addCol hk hv, hi,
        Fin.val_inj]
  · simp [PackedRows.pauli, Pauli.hadamardFun, Pauli.signed, F2.ofNatBit_xor, bitAt_land,
      bitAt_col hk,
      map_add, add_assoc]

variable {R : ℕ} {rows : List (List ℕ)}

/-- **The computation is correct for one operation.** -/
theorem stepBack_sound {k : ℕ} (hk : k < K)
    (hR : ∀ m, F2.ofNatBit R (K * m + k) = if m ∈ rows.getD k [] then 1 else 0) {L : List PulseOp}
    {j : ℕ} {s : PackedRows} (g : PulseOp)
    (h : IsPulledBack (toCircuit n L) (j + g.numMeas) (rows.getD k []) (s.pauli n K k))
    (hok : (stepBack n K R j g s).ok = true) :
    IsPulledBack (toCircuit n (g :: L)) j (rows.getD k [])
      ((stepBack n K R j g s).pauli n K k) := by
  have hof : ∀ a : Fin n, Fin.ofNat n a.val = a := fun a => Fin.ofNat_val_eq_self a
  cases g with
  | sqrtY q =>
    have hq : q < n := by simpa [stepBack] using (Bool.and_eq_true_iff.1 hok).2
    obtain ⟨a, rfl⟩ : ∃ a : Fin n, a.val = q := ⟨⟨q, hq⟩, rfl⟩
    have h1 := (h.gate (.pauli (Pauli.X a))).gate (.H a)
    have h2 : (stepBack n K R j (sqrtY a) s).pauli n K k =
        (PauliAut.hadamard a)⁻¹ ((PauliAut.inner (Pauli.X a))⁻¹ (s.pauli n K k)) := by
      refine (pauli_rotation a hk _).trans ?_
      rw [hadamard_inv_apply, inner_inv_apply]
      congr 2
      simp [Symp.form_apply, PackedRows.pauli, bitAt_col hk]
    rw [h2, toCircuit, hof]
    exact h1
  | sqrtYDag q =>
    have hq : q < n := by simpa [stepBack] using (Bool.and_eq_true_iff.1 hok).2
    obtain ⟨a, rfl⟩ : ∃ a : Fin n, a.val = q := ⟨⟨q, hq⟩, rfl⟩
    have h1 := (h.gate (.pauli (Pauli.Z a))).gate (.H a)
    have h2 : (stepBack n K R j (sqrtYDag a) s).pauli n K k =
        (PauliAut.hadamard a)⁻¹ ((PauliAut.inner (Pauli.Z a))⁻¹ (s.pauli n K k)) := by
      refine (pauli_rotation a hk _).trans ?_
      rw [hadamard_inv_apply, inner_inv_apply]
      congr 2
      simp [Symp.form_apply, PackedRows.pauli, bitAt_col hk]
    rw [h2, toCircuit, hof]
    exact h1
  | y q =>
    have hq : q < n := by simpa [stepBack] using (Bool.and_eq_true_iff.1 hok).2
    obtain ⟨a, rfl⟩ : ∃ a : Fin n, a.val = q := ⟨⟨q, hq⟩, rfl⟩
    have h1 := h.gate (.pauli (Pauli.Y a))
    have h2 : (stepBack n K R j (y a) s).pauli n K k =
        (PauliAut.inner (Pauli.Y a))⁻¹ (s.pauli n K k) := by
      rw [inner_inv_apply]
      have h3 : Symp.form (Pauli.Y a).toSymp (s.pauli n K k).toSymp =
          F2.ofNatBit (col K s.xs a ^^^ col K s.zs a) k := by
        simp [Symp.form_apply, PackedRows.pauli, F2.ofNatBit_xor, bitAt_col hk, Pauli.Y,
          sub_eq_add_neg]
      rw [h3]
      ext i
      · rfl
      · rfl
      · simp [stepBack, PackedRows.pauli, Pauli.signed, F2.ofNatBit_xor, map_add]
    rw [h2, toCircuit, hof]
    exact h1
  | cz q r =>
    have hab := (Bool.and_eq_true_iff.1 hok).2
    simp only [Bool.and_eq_true, Nat.blt_eq] at hab
    obtain ⟨ha, hb, hne⟩ := hab
    obtain ⟨a, rfl⟩ : ∃ a : Fin n, a.val = q := ⟨⟨q, ha⟩, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin n, b.val = r := ⟨⟨r, hb⟩, rfl⟩
    have hne' : a ≠ b := by
      rintro rfl
      simp at hne
    have hc : toCircuit n (cz a b :: L) = .gate (.CZ a b hne') :: toCircuit n L := by
      rw [toCircuit]
      simp only [hof, dite_eq_left hne']
    have h2 : (stepBack n K R j (cz a b) s).pauli n K k =
        (PauliAut.cz a b hne')⁻¹ (s.pauli n K k) := by
      rw [cz_inv_apply]
      ext i
      · rfl
      · simp only [stepBack, PackedRows.pauli, Pauli.czFun, bitAt_addCol hk (col_lt _ _),
          bitAt_col hk, Fin.val_inj, Function.update_apply]
        by_cases h1 : i = a
        · subst h1
          simp [hne']
        · by_cases h2 : i = b
          · subst h2
            simp [hne'.symm]
          · simp [h1, h2]
      · simp [stepBack, PackedRows.pauli, Pauli.czFun, F2.ofNatBit_xor, bitAt_land, bitAt_col hk,
          map_add]
    rw [hc, h2]
    exact h.gate (.CZ a b hne')
  | meas q =>
    have hq' := (Bool.and_eq_true_iff.1 hok).2
    simp only [Bool.and_eq_true, Nat.blt_eq] at hq'
    obtain ⟨hq, h0⟩ := hq'
    replace h0 := Nat.eq_of_beq_eq_true h0
    obtain ⟨a, rfl⟩ : ∃ a : Fin n, a.val = q := ⟨⟨q, hq⟩, rfl⟩
    have hx : (s.pauli n K k).x a = 0 := by
      change F2.ofNatBit s.xs (K * a.val + k) = 0
      rw [← bitAt_col hk, h0, F2.ofNatBit_zero]
    have h2 : (stepBack n K R j (meas a) s).pauli n K k =
        (if j ∈ rows.getD k [] then Pauli.Z a else 1) * s.pauli n K k := by
      by_cases hj : j ∈ rows.getD k []
      · rw [ite_eq_left hj]
        ext i
        · simp [stepBack, PackedRows.pauli]
        · simp only [stepBack, PackedRows.pauli, bitAt_addCol hk (col_lt _ _), bitAt_col hk, hR,
            ite_eq_left hj, Fin.val_inj, GenPauli.mul_z, Pi.add_apply]
          by_cases hi : i = a
          · subst hi
            simp [add_comm]
          · simp [hi]
        · simpa [stepBack, PackedRows.pauli] using hx
      · rw [ite_eq_right hj, one_mul]
        ext i
        · rfl
        · simp only [stepBack, PackedRows.pauli, bitAt_addCol hk (col_lt _ _), bitAt_col hk, hR,
            ite_eq_right hj, ite_self, add_zero]
        · rfl
    rw [h2, toCircuit, hof]
    exact h.mpp hx

/-- **The computation is correct**: if all checks have been successful, then every row of the parity
matrix commutes with all measurements, and the product of its measured operators at the start of the
circuit is the computed operator. -/
theorem pullBack_sound {k : ℕ} (hk : k < K)
    (hR : ∀ m, F2.ofNatBit R (K * m + k) = if m ∈ rows.getD k [] then 1 else 0) :
    ∀ (L : List PulseOp) (j : ℕ), (pullBack n K R j L).ok = true →
      IsPulledBack (toCircuit n L) j (rows.getD k []) ((pullBack n K R j L).pauli n K k)
  | [], j, _ => by
    refine ⟨trivial, ?_⟩
    ext i <;> simp [pullBack, PackedRows.pauli, toCircuit, backPropPauli]
  | g :: L, j, h => by
    have h1 : (pullBack n K R (j + g.numMeas) L).ok = true := by
      cases g <;> exact (Bool.and_eq_true_iff.1 h).1
    exact stepBack_sound hk hR g (pullBack_sound hk hR L _ h1) h

end Sound

end PulseOp

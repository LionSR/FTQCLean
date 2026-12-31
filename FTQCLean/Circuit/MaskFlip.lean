/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Dem
import FTQCLean.Cert.Checker

/-!
# Fault propagation through a flat circuit computed on bit masks

A flat stabilizer circuit on the qubits `Fin n` whose measured operators are given by bit masks
(`MaskFlip.MInstr`) is turned into a `FlatCircuit (Fin n)` (`MaskFlip.toFlat`). The flip vector of
a Pauli fault (`FlatCircuit.pauliFlipVec`) is then computed by propagating the pair of masks of
its `x` and `z` parts through the gates, and recording at each later measurement the commutation
bit with the measured operator (`MaskFlip.flips`). The two agree
(`MaskFlip.pauliFlipVec_eq_bitAt`): bit `m` of `flips` is the flip of measurement `m`. Detector and
observable rows given by masks are evaluated by `FTQCLean.Cert.dotNat`
(`MaskFlip.maskMatrix_mulVec_eq_zero_iff`).

Every definition here recurses structurally on lists and natural numbers, so that a finite fault
enumeration on a concrete circuit reduces in the kernel (`decide +kernel`).

Initial-state determinism of a parity check reduces to the faults `X_q` and `Z_q` at the start of
the circuit (`MaskFlip.backPropSymp_eq_zero_of_forall`), by the duality
`FlatCircuit.dotProduct_pauliFlipVec_eq_form_backProp`.

Sources: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.3
(Table 6.1, propagation of Pauli errors through Clifford gates); Delfosse–Paetznick,
arXiv:2304.05943, Proposition 1 (flips of the record by Pauli faults).
-/

open Finset Matrix FTQCLean.Cert

namespace MaskFlip

variable {n : ℕ}

/-- `2 ^ k` if `b`, else `0`: the mask toggling bit `k` when `b` holds. -/
def flipIf (b : Bool) (k : ℕ) : ℕ := if b then 2 ^ k else 0

theorem bitAt_flipIf (b : Bool) (k j : ℕ) :
    F2.ofNatBit (flipIf b k) j = if b = true ∧ k = j then 1 else 0 := by
  cases b <;> simp [flipIf, bitAt_two_pow]

/-- The symplectic vector with `x` part the mask `s.1` and `z` part the mask `s.2`. -/
def sympOf (n : ℕ) (s : ℕ × ℕ) : Symp (Fin n) F2 :=
  Symp.mk (vecOfMask n s.1) (vecOfMask n s.2)

/-- The propagation of the masks of a Pauli error through one elementary Clifford gate
(Gottesman, Table 6.1): `H` exchanges the bits at `j`, `S` adds the `x` bit to the `z` bit, the
controlled-NOT adds the control `x` bit to the target and the target `z` bit to the control, the
controlled-`Z` adds each `x` bit to the other `z` bit, and a Pauli gate leaves the masks fixed. -/
def gateStep : CliffordGate (Fin n) → ℕ × ℕ → ℕ × ℕ
  | .H j, s => (s.1 ^^^ flipIf (s.1.testBit j != s.2.testBit j) j,
      s.2 ^^^ flipIf (s.1.testBit j != s.2.testBit j) j)
  | .S j, s => (s.1, s.2 ^^^ flipIf (s.1.testBit j) j)
  | .CNOT c t _, s => (s.1 ^^^ flipIf (s.1.testBit c) t, s.2 ^^^ flipIf (s.2.testBit t) c)
  | .CZ a b _, s => (s.1, s.2 ^^^ flipIf (s.1.testBit b) a ^^^ flipIf (s.1.testBit a) b)
  | .pauli _, s => s

theorem vecOfMask_xor_flipIf (x : ℕ) (b : Bool) (k : Fin n) (j : Fin n) :
    vecOfMask n (x ^^^ flipIf b k) j = vecOfMask n x j + if b = true ∧ k = j then 1 else 0 := by
  simp only [vecOfMask, bitAt_xor, bitAt_flipIf, Fin.val_inj]

theorem vecOfMask_apply (x : ℕ) (j : Fin n) :
    vecOfMask n x j = if x.testBit j then 1 else 0 := rfl

/-- Gate propagation on masks agrees with the conjugation action on Pauli operators. -/
theorem toSymp_apply_gate (g : CliffordGate (Fin n)) {P : Pauli (Fin n)} {s : ℕ × ℕ}
    (hP : P.toSymp = sympOf n s) : (g.apply P).toSymp = sympOf n (gateStep g s) := by
  have hx : P.x = vecOfMask n s.1 := by
    have := congrArg Symp.x hP; simpa [GenPauli.toSymp, sympOf] using this
  have hz : P.z = vecOfMask n s.2 := by
    have := congrArg Symp.z hP; simpa [GenPauli.toSymp, sympOf] using this
  cases g with
  | H j =>
    simp only [CliffordGate.apply, Pauli.hadamardFun, GenPauli.toSymp, sympOf, gateStep,
      Symp.mk_inj]
    constructor <;> funext i <;> rw [vecOfMask_xor_flipIf] <;> by_cases h : i = j
    all_goals first
      | (subst h; simp only [Function.update_self, hx, hz, vecOfMask_apply, and_true]
         cases s.1.testBit i <;> cases s.2.testBit i <;> decide)
      | (rw [Function.update_of_ne h, ite_eq_right (by rintro ⟨_, rfl⟩; exact h rfl), add_zero, hx])
      | (rw [Function.update_of_ne h, ite_eq_right (by rintro ⟨_, rfl⟩; exact h rfl), add_zero, hz])
  | S j =>
    simp only [CliffordGate.apply, Pauli.phaseFun, GenPauli.toSymp, sympOf, gateStep,
      Symp.mk_inj]
    refine ⟨hx, ?_⟩
    funext i
    rw [vecOfMask_xor_flipIf]
    by_cases h : i = j
    · subst h
      simp only [Function.update_self, hx, hz, vecOfMask_apply, and_true]
    · rw [Function.update_of_ne h, ite_eq_right (by rintro ⟨_, rfl⟩; exact h rfl), add_zero, hz]
  | CNOT c t hct =>
    simp only [CliffordGate.apply, Pauli.cnotFun, GenPauli.toSymp, sympOf, gateStep,
      Symp.mk_inj]
    constructor <;> funext i <;> rw [vecOfMask_xor_flipIf]
    · by_cases h : i = t
      · subst h
        simp only [Function.update_self, hx, vecOfMask_apply, and_true]
      · rw [Function.update_of_ne h, ite_eq_right (by rintro ⟨_, rfl⟩; exact h rfl), add_zero, hx]
    · by_cases h : i = c
      · subst h
        simp only [Function.update_self, hz, vecOfMask_apply, and_true]
      · rw [Function.update_of_ne h, ite_eq_right (by rintro ⟨_, rfl⟩; exact h rfl), add_zero, hz]
  | CZ a b hab =>
    simp only [CliffordGate.apply, Pauli.czFun, GenPauli.toSymp, sympOf, gateStep,
      Symp.mk_inj]
    refine ⟨hx, ?_⟩
    funext i
    rw [vecOfMask_xor_flipIf, vecOfMask_xor_flipIf]
    simp only [Function.update_apply, hx, hz, vecOfMask_apply]
    by_cases hb : i = b
    · subst hb
      have h1 : a ≠ i := hab
      have h2 : i ≠ a := Ne.symm hab
      simp only [h1, h2, ite_true, and_true, and_false, ite_false, add_zero]
    · have h1 : b ≠ i := Ne.symm hb
      by_cases ha : i = a
      · subst ha
        simp only [hb, h1, ite_true, ite_false, and_true, and_false, add_zero]
      · have h2 : a ≠ i := Ne.symm ha
        simp only [hb, h1, ha, h2, ite_false, and_false, add_zero]
  | pauli Q =>
    simp only [CliffordGate.apply, gateStep, GenPauli.toSymp_mul, GenPauli.toSymp_inv, ← hP]
    abel

/-- An instruction of a flat circuit on `Fin n` whose measured operators are given by the masks of
their `x` and `z` parts. -/
inductive MInstr (n : ℕ) where
  /-- An elementary Clifford gate. -/
  | gate (g : CliffordGate (Fin n)) : MInstr n
  /-- The measurement of the Hermitian Pauli operator with `x` mask `x` and `z` mask `z`. -/
  | mpp (x z : ℕ) : MInstr n

/-- The Hermitian Pauli operator (`Pauli.herm`) with `x` mask `x` and `z` mask `z`. -/
def maskPauli (n : ℕ) (x z : ℕ) : Pauli (Fin n) := Pauli.herm (sympOf n (x, z))

@[simp] theorem toSymp_maskPauli (x z : ℕ) : (maskPauli n x z).toSymp = sympOf n (x, z) :=
  Pauli.toSymp_herm _

/-- The circuit instruction of a mask instruction. -/
def MInstr.toInstr : MInstr n → CircuitInstr (Fin n)
  | .gate g => .gate g
  | .mpp x z => .mpp (maskPauli n x z)

/-- The flat circuit of a list of mask instructions. -/
def toFlat (l : List (MInstr n)) : FlatCircuit (Fin n) := l.map MInstr.toInstr

/-- The commutation bit of the error with masks `s` and the measured operator with masks
`(mx, mz)`: `x · mz + mx · z` over `F2`. -/
def formBit (n : ℕ) (s : ℕ × ℕ) (mx mz : ℕ) : Bool := xor (dotNat n s.1 mz) (dotNat n mx s.2)

theorem form_eq_formBit (s : ℕ × ℕ) (mx mz : ℕ) :
    Symp.form (sympOf n s) (sympOf n (mx, mz)) = if formBit n s mx mz then 1 else 0 := by
  have hxor : ∀ a b : Bool,
      (if xor a b then (1 : F2) else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
    decide
  rw [Symp.form_eq_add, formBit, hxor, dotNat_eq_dotProduct, dotNat_eq_dotProduct]
  simp only [sympOf, Symp.x_mk, Symp.z_mk]
  rfl

/-- **The flip mask** of an error with masks `s` injected before step `t`: bit `m` is the flip of
the `m`-th measurement (`0` for measurements before step `t`). -/
def flips : List (MInstr n) → ℕ → ℕ × ℕ → ℕ
  | [], _, _ => 0
  | .gate g :: l, 0, s => flips l 0 (gateStep g s)
  | .gate _ :: l, t + 1, s => flips l t s
  | .mpp mx mz :: l, 0, s => Nat.bit (formBit n s mx mz) (flips l 0 s)
  | .mpp _ _ :: l, t + 1, s => Nat.bit false (flips l t s)

theorem bitAt_bit_zero (b : Bool) (r : ℕ) : F2.ofNatBit (Nat.bit b r) 0 = if b then 1 else 0 := by
  simp [F2.ofNatBit]

theorem bitAt_bit_succ (b : Bool) (r j : ℕ) :
    F2.ofNatBit (Nat.bit b r) (j + 1) = F2.ofNatBit r j := by
  simp [F2.ofNatBit, Nat.testBit_bit_succ]

section Between

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cliffordBetween_cons_succ (i : CircuitInstr ι) (c : FlatCircuit ι) (a b : ℕ) :
    FlatCircuit.cliffordBetween (i :: c) (a + 1) (b + 1) = c.cliffordBetween a b := by
  simp [FlatCircuit.cliffordBetween, FlatCircuit.cliffordPrefix, List.take_succ_cons,
    mul_assoc]

theorem cliffordBetween_cons_zero (i : CircuitInstr ι) (c : FlatCircuit ι) (b : ℕ) :
    FlatCircuit.cliffordBetween (i :: c) 0 (b + 1) = c.cliffordBetween 0 b * i.toPauliAut := by
  simp [FlatCircuit.cliffordPrefix, List.take_succ_cons]

end Between

/-- The flip of measurement `m` by an error `E` before step `t`, with `t` a natural number: the
defining expression of `FlatCircuit.pauliFlipVec`. -/
theorem flip_eq_bitAt (l : List (MInstr n)) (t : ℕ) (E : Pauli (Fin n)) (s : ℕ × ℕ)
    (hE : E.toSymp = sympOf n s) (m : Fin (toFlat l).numMeas) :
    (if t ≤ ((toFlat l).measStep m).val then
      Symp.form ((toFlat l).cliffordBetween t ((toFlat l).measStep m).val E).toSymp
        ((toFlat l).measPauli m).toSymp else 0) = F2.ofNatBit (flips l t s) m.val := by
  induction l generalizing t E s with
  | nil => exact m.elim0
  | cons i l ih =>
    cases i with
    | gate g =>
      cases t with
      | zero =>
        have := ih 0 (g.toPauliAut E) (gateStep g s)
          (by rw [CliffordGate.toPauliAut_apply]; exact toSymp_apply_gate g hE) m
        simp only [zero_le, ite_true] at this ⊢
        rw [flips, ← this]
        change Symp.form ((FlatCircuit.cliffordBetween (.gate g :: toFlat l) 0
          ((toFlat l).measStep m).val.succ) E).toSymp _ = _
        rw [Nat.succ_eq_add_one, cliffordBetween_cons_zero]
        rfl
      | succ t =>
        rw [flips, ← ih t E s hE m]
        change (if t + 1 ≤ ((toFlat l).measStep m).val + 1 then Symp.form
          ((FlatCircuit.cliffordBetween (.gate g :: toFlat l) (t + 1)
            (((toFlat l).measStep m).val + 1)) E).toSymp _ else 0) = _
        rw [cliffordBetween_cons_succ]
        simp only [Nat.add_le_add_iff_right]
        rfl
    | mpp mx mz =>
      refine Fin.cases ?_ (fun m' => ?_) m
      · cases t with
        | zero =>
          rw [flips]
          change (if (0 : ℕ) ≤ 0 then Symp.form ((1 : PauliAut (Fin n)) E).toSymp
            (maskPauli n mx mz).toSymp else 0) = F2.ofNatBit (Nat.bit (formBit n s mx mz) _) 0
          simp only [le_refl, ite_true, PauliAut.one_apply, hE, toSymp_maskPauli,
            form_eq_formBit, bitAt_bit_zero]
        | succ t =>
          rw [flips]
          change (if t + 1 ≤ 0 then _ else 0) = F2.ofNatBit (Nat.bit false _) 0
          rw [ite_eq_right (by omega), bitAt_bit_zero]
          rfl
      · cases t with
        | zero =>
          rw [flips]
          change (if 0 ≤ ((toFlat l).measStep m').val + 1 then Symp.form
            ((FlatCircuit.cliffordBetween (.mpp (maskPauli n mx mz) :: toFlat l) 0
              (((toFlat l).measStep m').val + 1)) E).toSymp ((toFlat l).measPauli m').toSymp
            else 0) = F2.ofNatBit (Nat.bit _ _) (m'.val + 1)
          rw [bitAt_bit_succ, ← ih 0 E s hE m', cliffordBetween_cons_zero]
          simp only [zero_le, ite_true, CircuitInstr.toPauliAut_mpp, mul_one]
        | succ t =>
          rw [flips]
          change (if t + 1 ≤ ((toFlat l).measStep m').val + 1 then Symp.form
            ((FlatCircuit.cliffordBetween (.mpp (maskPauli n mx mz) :: toFlat l) (t + 1)
              (((toFlat l).measStep m').val + 1)) E).toSymp ((toFlat l).measPauli m').toSymp
            else 0) = F2.ofNatBit (Nat.bit _ _) (m'.val + 1)
          rw [bitAt_bit_succ, ← ih t E s hE m', cliffordBetween_cons_succ]
          simp only [Nat.add_le_add_iff_right]

/-- **Flip vectors on masks**: the flip of measurement `m` by a Pauli fault `E` with masks `s`
before step `t` is bit `m` of `flips l t s` (Delfosse–Paetznick, arXiv:2304.05943,
Proposition 1, computed by Gottesman's Table 6.1). -/
theorem pauliFlipVec_eq_bitAt (l : List (MInstr n)) (t : Fin ((toFlat l).length + 1))
    (E : Pauli (Fin n)) (s : ℕ × ℕ) (hE : E.toSymp = sympOf n s) (m : Fin (toFlat l).numMeas) :
    (toFlat l).pauliFlipVec t E m = F2.ofNatBit (flips l t.val s) m.val :=
  flip_eq_bitAt l t.val E s hE m

/-- The matrix over `F2` with rows given by masks. -/
def maskMatrix {k : Type*} (N : ℕ) (rows : k → ℕ) : Matrix k (Fin N) F2 :=
  Matrix.of fun d m => F2.ofNatBit (rows d) m.val

theorem maskMatrix_mulVec_apply {k : Type*} (N : ℕ) (rows : k → ℕ) (f : ℕ) (d : k) :
    (maskMatrix N rows *ᵥ fun m : Fin N => F2.ofNatBit f m.val) d =
      if dotNat N (rows d) f then 1 else 0 := by
  rw [dotNat_eq_dotProduct]
  rfl

theorem maskMatrix_mulVec_eq_zero_iff {k : Type*} (N : ℕ) (rows : k → ℕ) (f : ℕ) :
    (maskMatrix N rows *ᵥ fun m : Fin N => F2.ofNatBit f m.val) = 0 ↔
      ∀ d, dotNat N (rows d) f = false := by
  constructor
  · intro h d
    have := congrFun h d
    rw [maskMatrix_mulVec_apply] at this
    cases hb : dotNat N (rows d) f
    · rfl
    · rw [hb] at this; simp at this
  · intro h
    funext d
    rw [maskMatrix_mulVec_apply, h d]
    rfl

/-- The masks `(2 ^ q, 0)` represent `X_q`. -/
theorem toSymp_X (q : Fin n) : (Pauli.X q : Pauli (Fin n)).toSymp = sympOf n (2 ^ q.val, 0) := by
  simp only [GenPauli.X_def, GenPauli.toSymp_ofX, sympOf, Symp.mk_inj]
  refine ⟨?_, ?_⟩ <;> funext j
  · simp [vecOfMask, bitAt_two_pow, Pi.single_apply, Fin.val_inj, eq_comm]
  · simp [vecOfMask]

/-- The masks `(0, 2 ^ q)` represent `Z_q`. -/
theorem toSymp_Z (q : Fin n) : (Pauli.Z q : Pauli (Fin n)).toSymp = sympOf n (0, 2 ^ q.val) := by
  simp only [GenPauli.Z_def, GenPauli.toSymp_ofZ, sympOf, Symp.mk_inj]
  refine ⟨?_, ?_⟩ <;> funext j
  · simp [vecOfMask]
  · simp [vecOfMask, bitAt_two_pow, Pi.single_apply, Fin.val_inj, eq_comm]

/-- The masks `(2 ^ q, 2 ^ q)` represent `Y_q`. -/
theorem toSymp_Y (q : Fin n) : (Pauli.Y q).toSymp = sympOf n (2 ^ q.val, 2 ^ q.val) := by
  simp only [Pauli.Y, GenPauli.toSymp, sympOf, Symp.mk_inj]
  refine ⟨?_, ?_⟩ <;> funext j <;>
    simp [vecOfMask, bitAt_two_pow, Pi.single_apply, Fin.val_inj, eq_comm]

theorem sympOf_xor (s s' : ℕ × ℕ) :
    sympOf n (s.1 ^^^ s'.1, s.2 ^^^ s'.2) = sympOf n s + sympOf n s' := by
  simp [sympOf, vecOfMask_xor]

@[simp] theorem vecOfMask_zero : vecOfMask n 0 = 0 := funext fun _ => bitAt_zero _

/-- The masks of the single-qubit Pauli `τ` on qubit `q`. -/
def spMask (q : Fin n) : SinglePauliType → ℕ × ℕ
  | .X => (2 ^ q.val, 0)
  | .Z => (0, 2 ^ q.val)
  | .Y => (2 ^ q.val, 2 ^ q.val)

theorem toSymp_toPauli (q : Fin n) (τ : SinglePauliType) :
    (τ.toPauli q).toSymp = sympOf n (spMask q τ) := by
  cases τ
  · exact toSymp_X q
  · exact toSymp_Z q
  · exact toSymp_Y q

/-- The single-qubit Pauli `τ` on `q`, or the identity for `none`. -/
def optPauli (q : Fin n) : Option SinglePauliType → Pauli (Fin n)
  | none => 1
  | some τ => τ.toPauli q

/-- The masks of `optPauli q a`. -/
def optMask (q : Fin n) : Option SinglePauliType → ℕ × ℕ
  | none => (0, 0)
  | some τ => spMask q τ

/-- The componentwise exclusive or of two pairs of masks (the product of Pauli operators). -/
def xorMask (s s' : ℕ × ℕ) : ℕ × ℕ := (s.1 ^^^ s'.1, s.2 ^^^ s'.2)

theorem toSymp_optPauli (q : Fin n) (a : Option SinglePauliType) :
    (optPauli q a).toSymp = sympOf n (optMask q a) := by
  cases a with
  | none => simp [optPauli, optMask, sympOf, vecOfMask_zero]
  | some τ => exact toSymp_toPauli q τ

/-- **Determinism from the input faults**: if no single fault `X_q` or `Z_q` at the start of the
circuit flips the parity check `w`, then `w` back-propagates to `0`, so it is deterministic for
every input state (`FlatCircuit.dotProduct_pauliFlipVec_eq_form_backProp`). -/
theorem backPropSymp_eq_zero_of_forall (c : FlatCircuit (Fin n)) (w : Fin c.numMeas → F2)
    (h : ∀ q : Fin n, w ⬝ᵥ c.pauliFlipVec 0 (Pauli.X q) = 0 ∧
      w ⬝ᵥ c.pauliFlipVec 0 (Pauli.Z q) = 0) : c.backPropSymp w = 0 := by
  rw [Symp.eq_zero_iff]
  constructor <;> funext q
  · have := (h q).2
    rw [FlatCircuit.dotProduct_pauliFlipVec_eq_form_backProp, GenPauli.Z_def,
      GenPauli.toSymp_ofZ, Symp.form_apply] at this
    simpa [single_dotProduct] using this
  · have := (h q).1
    rw [FlatCircuit.dotProduct_pauliFlipVec_eq_form_backProp, GenPauli.X_def,
      GenPauli.toSymp_ofX, Symp.form_apply] at this
    simpa [single_dotProduct] using this

end MaskFlip

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LogicalCheck.Cov
import FTQCLean.FT.Tower.Concrete.Sim

/-!
# A stabilizer simulation of CSS fragments on bit masks

The fragments of the concrete gadgets prepare `|0⟩` and `|+⟩`, apply controlled-NOTs and measure
`Z` and `X`; acting on encoded blocks of a CSS code, they keep every state a CSS stabilizer state.
This file follows such a fragment in the Heisenberg way of the Gottesman–Knill theorem
(Gottesman, Section 6.2.3 and Procedure 6.4): a list of signed Pauli operators of `X` type or of
`Z` type, each fixing the current state, is updated location by location.

The states are matrices `A : (Q → F2) → (P → F2) → ℂ`, read as vectors on the qubits `Q` of the
fragment and on *reference* qubits `P` (the columns, one for each logical qubit), so that a
logical operator intertwining the matrix with a Pauli operator on the logical qubits is a
stabilizer of this vector (the Choi–Jamiołkowski picture). The fragment acts on `Q` only.

A signed Pauli operator (`LogicalCheck.SP`) is stored as two bit masks, on `Q` and on `P`, and a
sign that is an affine function of the record of the fragment: a constant bit and a mask of
locations. The predicate `LogicalCheck.Holds` says that it fixes a matrix:

* `X` type with masks `m, m'` and sign `s`: `A (y + m) (x + m') = (-1)^s A y x`;
* `Z` type: `A y x ≠ 0 → m ⬝ y + m' ⬝ x = s`.

The update rules (`LogicalCheck.stepE`): a controlled-NOT conjugates the masks; the preparation
of `|+⟩` on a qubit fixed by `Z` and touched by no other operator of the list turns this `Z` into
`X`; a measurement of `Z` (or `X`) with outcome `b` keeps the operators commuting with it,
replaces the others by their products with one of them, and adds `(-1)^b Z` (or `X`) on the
measured qubit. Products of operators of the same type fix the state, and every operator fixes
the zero matrix, so the rules are sound for every record, including the records of probability
zero (`LogicalCheck.eng_sound`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.2.3
(measurement of a Pauli operator on a stabilizer state), Procedure 6.4 and Section 6.4.

## Main definitions

* `FTQCLean.Tower.LogicalCheck.SP`, `FTQCLean.Tower.LogicalCheck.Holds`.
* `FTQCLean.Tower.LogicalCheck.eng`: the simulation of a list of raw instructions.

## Main statements

* `FTQCLean.Tower.LogicalCheck.eng_sound`: soundness of the simulation.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower.LogicalCheck

open Concrete Noiseless FTQCLean.Semantics

/-! ### Signed Pauli operators on bit masks -/

/-- A signed Pauli operator of `X` type (`isX`) or `Z` type, with bit masks `mq` on the qubits of
the fragment and `mp` on the reference qubits, and the sign `(-1)^(sc + ∑_{i ∈ sr} t i)` for the
record `t`. -/
structure SP where
  /-- `X` type or `Z` type. -/
  isX : Bool
  /-- The mask on the qubits of the fragment. -/
  mq : ℕ
  /-- The mask on the reference qubits. -/
  mp : ℕ
  /-- The constant part of the sign. -/
  sc : Bool
  /-- The locations whose outcomes enter the sign. -/
  sr : ℕ
  deriving DecidableEq, Inhabited, Repr

/-- The product of two signed Pauli operators of the same type. -/
def SP.mul (a b : SP) : SP := ⟨a.isX, a.mq ^^^ b.mq, a.mp ^^^ b.mp, a.sc ^^ b.sc, a.sr ^^^ b.sr⟩

/-- The configuration of a bit mask. -/
def cfg {Q : Type} (N : Num Q) (m : ℕ) : Q → F2 := fun q => b2f (m.testBit (N.ι q))

theorem cfg_xor {Q : Type} (N : Num Q) (a b : ℕ) : cfg N (a ^^^ b) = cfg N a + cfg N b := by
  funext q; simp [cfg, Nat.testBit_xor]

@[simp] theorem cfg_zero {Q : Type} (N : Num Q) : cfg N 0 = 0 := by
  funext q; simp [cfg]

theorem cfg_setBit {Q : Type} (N : Num Q) (m j : ℕ) (v : Bool) (q : Q) :
    cfg N (setBit m j v) q = if N.ι q = j then b2f v else cfg N m q := by
  simp only [cfg, testBit_setBit]
  split_ifs <;> rfl

/-- The sign bit of a signed Pauli operator at the record `t`. -/
def sgn {n : ℕ} (a : SP) (t : Fin n → F2) : F2 :=
  b2f a.sc + ∑ i : Fin n, b2f (a.sr.testBit i) * t i

theorem sgn_mul {n : ℕ} (a b : SP) (t : Fin n → F2) : sgn (a.mul b) t = sgn a t + sgn b t := by
  simp only [sgn, SP.mul, b2f_xor, Nat.testBit_xor, add_mul, sum_add_distrib]
  ring

theorem sum_testBit_two_pow {n : ℕ} (k : ℕ) (hk : k < n) (t : Fin n → F2) :
    ∑ i : Fin n, b2f ((2 ^ k).testBit i) * t i = t ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro i _ hi
    rw [Nat.testBit_two_pow_of_ne (fun h => hi (Fin.ext h.symm)), b2f_false, zero_mul]
  · simp

/-- The sign `(-1)^b`. -/
def sgnC (b : F2) : ℂ := if b = 0 then 1 else -1

theorem F2.one_ne_zero' : (1 : F2) ≠ 0 := by decide

theorem F2.one_add_one : (1 : F2) + 1 = 0 := by decide

theorem F2.val_one' : ZMod.val (1 : F2) = 1 := rfl

@[simp] theorem sgnC_zero : sgnC 0 = 1 := by simp [sgnC]

@[simp] theorem sgnC_one : sgnC 1 = -1 := by simp [sgnC]

theorem neg_one_pow_val (a : F2) : (-1 : ℂ) ^ a.val = sgnC a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [sgnC]
  · simp [sgnC, F2.val_one']

theorem sgnC_add (a b : F2) : sgnC (a + b) = sgnC a * sgnC b := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [F2.one_add_one]

theorem sgnC_mul_self (a : F2) : sgnC a * sgnC a = 1 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

variable {Q P : Type} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
  (N : Num Q) (NP : Num P)

/-- A signed Pauli operator of `X` type fixes `A`. -/
def HoldsX (A : Matrix (Q → F2) (P → F2) ℂ) (m m' : ℕ) (s : F2) : Prop :=
  ∀ y x, A (y + cfg N m) (x + cfg NP m') = sgnC s * A y x

/-- A signed Pauli operator of `Z` type fixes `A`. -/
def HoldsZ (A : Matrix (Q → F2) (P → F2) ℂ) (m m' : ℕ) (s : F2) : Prop :=
  ∀ y x, A y x ≠ 0 → cfg N m ⬝ᵥ y + cfg NP m' ⬝ᵥ x = s

/-- **A signed Pauli operator fixes `A` at the record `t`.** -/
def Holds {n : ℕ} (A : Matrix (Q → F2) (P → F2) ℂ) (a : SP) (t : Fin n → F2) : Prop :=
  if a.isX then HoldsX N NP A a.mq a.mp (sgn a t) else HoldsZ N NP A a.mq a.mp (sgn a t)

variable {N NP}

theorem holds_zero {n : ℕ} (a : SP) (t : Fin n → F2) : Holds N NP 0 a t := by
  unfold Holds HoldsX HoldsZ
  split_ifs <;> simp

theorem holdsX_mul {A : Matrix (Q → F2) (P → F2) ℂ} {m m' s n n' r}
    (h1 : HoldsX N NP A m m' s) (h2 : HoldsX N NP A n n' r) :
    HoldsX N NP A (m ^^^ n) (m' ^^^ n') (s + r) := by
  intro y x
  rw [cfg_xor, cfg_xor, ← add_assoc, ← add_assoc, h2, h1, sgnC_add]
  ring

theorem holdsZ_mul {A : Matrix (Q → F2) (P → F2) ℂ} {m m' s n n' r}
    (h1 : HoldsZ N NP A m m' s) (h2 : HoldsZ N NP A n n' r) :
    HoldsZ N NP A (m ^^^ n) (m' ^^^ n') (s + r) := by
  intro y x hA
  rw [cfg_xor, cfg_xor, add_dotProduct, add_dotProduct, ← h1 y x hA, ← h2 y x hA]
  ring

theorem holds_mul {n : ℕ} {A : Matrix (Q → F2) (P → F2) ℂ} {a b : SP} {t : Fin n → F2}
    (ha : Holds N NP A a t) (hb : Holds N NP A b t) (hab : a.isX = b.isX) :
    Holds N NP A (a.mul b) t := by
  unfold Holds at *
  rw [sgn_mul]
  cases hx : a.isX
  · rw [hx] at ha; rw [← hab, hx] at hb
    simp only [SP.mul, hx, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
    exact holdsZ_mul ha hb
  · rw [hx] at ha; rw [← hab, hx] at hb
    simp only [SP.mul, hx, ↓reduceIte] at ha hb ⊢
    exact holdsX_mul ha hb

/-! ### Entries of the branch operators -/

section Entries

variable {Q : Type} [Fintype Q] [DecidableEq Q] {X : Type}

theorem cnot_mul_apply (c t : Q) (hct : c ≠ t) (B : Matrix (Q → F2) X ℂ) (y : Q → F2) (x : X) :
    (Clifford.cnot c t * B) y x = B (Function.update y t (y t + y c)) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update y t (y t + y c))]
  · simp only [Clifford.cnot, Matrix.of_apply]
    rw [ite_eq_left, one_mul]
    funext q
    by_cases hq : q = t
    · subst hq; simp [Function.update_of_ne hct, add_assoc, CharTwo.add_self_eq_zero]
    · simp [Function.update_of_ne hq]
  · intro τ _ hτ
    simp only [Clifford.cnot, Matrix.of_apply]
    rw [ite_eq_right, zero_mul]
    rintro rfl
    apply hτ
    funext q
    by_cases hq : q = t
    · subst hq
      simp [Function.update_of_ne hct, add_assoc, CharTwo.add_self_eq_zero]
    · simp [Function.update_of_ne hq]
  · simp

theorem measZ_mul_apply (q : Q) (b : F2) (B : Matrix (Q → F2) X ℂ) (y : Q → F2) (x : X) :
    (Pauli.measProj (Pauli.Z q) b * B) y x = if y q = b then B y x else 0 := by
  rw [Pauli.measProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    toMatrix_signed_eq_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [Pauli.toMatrix_Z_apply, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, neg_one_pow_val,
      neg_one_pow_val]
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one (y q) with h | h <;> rw [h] <;>
      simp <;> ring
  · intro τ _ hτ
    rw [Pauli.toMatrix_Z_apply, ite_eq_right (Ne.symm hτ), zero_mul]
  · simp

theorem add_single_add_single (q : Q) (y : Q → F2) :
    y + Pi.single q 1 + Pi.single q 1 = y := by
  simp [add_assoc, ← Pi.single_add, F2.one_add_one]

theorem measX_mul_apply (q : Q) (b : F2) (B : Matrix (Q → F2) X ℂ) (y : Q → F2) (x : X) :
    (Pauli.measProj (Pauli.X q) b * B) y x =
      (1 / 2 : ℂ) * (B y x + sgnC b * B (y + Pi.single q 1) x) := by
  rw [Pauli.measProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    toMatrix_signed_eq_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single (y + Pi.single q 1)]
  · rw [Pauli.toMatrix_X_apply, ite_eq_left (add_single_add_single q y).symm,
      smul_eq_mul, smul_eq_mul, one_mul, neg_one_pow_val]
  · intro τ _ hτ
    rw [Pauli.toMatrix_X_apply, ite_eq_right, zero_mul]
    rintro rfl
    exact hτ (add_single_add_single q τ).symm
  · simp

theorem hadamard_mul_apply (q : Q) (B : Matrix (Q → F2) X ℂ) (y : Q → F2) (x : X) :
    (Clifford.hadamard q * B) y x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (B (Function.update y q 0) x +
        sgnC (y q) * B (Function.update y q 1) x) := by
  rw [Matrix.mul_apply, Clifford.hadamard]
  rw [← Finset.sum_subset (s₁ := {Function.update y q 0, Function.update y q 1}) (subset_univ _)]
  · rw [Finset.sum_pair]
    · simp only [Qubit.onSite_apply, Function.update_self]
      rw [ite_eq_left (fun i hi => by rw [Function.update_of_ne hi]),
        ite_eq_left (fun i hi => by rw [Function.update_of_ne hi])]
      simp only [Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have : ∀ a : F2, (-1 : ℂ) ^ (a.val * (1 : F2).val) = sgnC a := by
        intro a
        rw [F2.val_one', mul_one, neg_one_pow_val]
      rw [this]
      simp only [ZMod.val_zero, mul_zero, pow_zero]
      ring
    · intro h
      have := congrFun h q
      simp at this
  · intro τ _ hτ
    rw [Qubit.onSite_apply, ite_eq_right, zero_mul]
    intro hagree
    apply hτ
    have : τ = Function.update y q (τ q) := by
      funext i
      by_cases hi : i = q
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact (hagree i hi).symm
    generalize τ q = a at this
    subst this
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

end Entries

/-! ### The simulation -/

/-- The mask `m` with the bit `t` replaced by the sum of the bits `t` and `c`. -/
def cnotM (c t m : ℕ) : ℕ := setBit m t (m.testBit t ^^ m.testBit c)

/-- The conjugation of a signed Pauli operator by a controlled-NOT. -/
def stepCnot (c t : ℕ) (a : SP) : SP :=
  if a.isX then { a with mq := cnotM c t a.mq } else { a with mq := cnotM t c a.mq }

/-- Anticommutation with the measured operator: `Z` (`zMeas`) or `X` on the qubit `q`. -/
def anti (zMeas : Bool) (q : ℕ) (a : SP) : Bool := (a.isX == zMeas) && a.mq.testBit q

/-- The measurement of `Z` (`zMeas`) or `X` on the qubit `q` at the location `i`. -/
def measStep (zMeas : Bool) (q i : ℕ) (S : List SP) : List SP :=
  let new : SP := ⟨!zMeas, 2 ^ q, 0, false, 2 ^ i⟩
  match S.find? (anti zMeas q) with
  | none => S ++ [new]
  | some g => S.filter (fun a => !anti zMeas q a) ++
      ((S.filter (anti zMeas q)).map fun a => a.mul g) ++ [new]

/-- The operator `Z` on a fresh qubit `q`. -/
def freshZ (q : ℕ) : SP := ⟨false, 2 ^ q, 0, false, 0⟩

/-- The preparation of `|+⟩` (or a Hadamard gate) on a qubit `q` fixed by `Z` and touched by no
other operator of the list. -/
def hStep (q : ℕ) (S : List SP) : Option (List SP) :=
  if S.contains (freshZ q) && S.all (fun a => a == freshZ q || !a.mq.testBit q) then
    some (S.map fun a => if a = freshZ q then { a with isX := true } else a)
  else none

/-- One location of the simulation. -/
def stepE (o : RawOp) (i : ℕ) (S : List SP) : Option (List SP) :=
  match o.kind with
  | .prep0 => some S
  | .wait => some S
  | .prepPlus => hStep o.q0 S
  | .H => hStep o.q0 S
  | .S => none
  | .cnot => some (S.map (stepCnot o.q0 o.q1))
  | .measZ => some (measStep true o.q0 i S)
  | .measX => some (measStep false o.q0 i S)

/-- **The simulation** of the first `k` instructions of a list from the operators `S`. -/
def eng (L : List RawOp) : ℕ → List SP → Option (List SP)
  | 0, S => some S
  | k + 1, S => (eng L k S).bind (stepE (L.getD k ⟨.wait, 0, 0⟩) k)

end FTQCLean.Tower.LogicalCheck

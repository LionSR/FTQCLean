/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import FTQCLean.Pauli.Symp

/-!
# The Pauli group

The Pauli group `P_n` on a finite set `ι` of qubits consists of the tensor products of `I`, `X`,
`Y` and `Z` with an overall phase `±1` or `±i`. An element is stored as the triple
`(x, z, k)` standing for the operator `i ^ k • X ^ x * Z ^ z`, where
`X ^ x = ⨂ j, X ^ (x j)` and `Z ^ z = ⨂ j, Z ^ (z j)`. With `Y = i X Z`, every element of the
Pauli group has exactly one such form.

The product is forced by `Z ^ z * X ^ x' = (-1) ^ (z · x') • X ^ x' * Z ^ z`:
`(x, z, k) * (x', z', k') = (x + x', z + z', k + k' + 2 (z · x'))`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.1, Definitions 3.1 and 3.2, p. 45, and Section 3.5, Definition 3.11 and
Proposition 3.14, p. 56.

## Main definitions

* `Pauli ι`: the Pauli group on the qubits `ι` (Gottesman, Definition 3.1), with its group
  structure.
* `Pauli.scalar k`: the phase `i ^ k`. The elements `-P` and `-1` are available through negation.
* `Pauli.ofX a`, `Pauli.ofZ b`: the operators `X ^ a` and `Z ^ b`; `Pauli.X j`, `Pauli.Y j`,
  `Pauli.Z j`: the one-qubit operators at the qubit `j`.
* `Pauli.toSymp`: the binary symplectic representation `P ↦ v_P = (x | z)`, which forgets the
  phase (Gottesman, Definitions 3.2 and 3.11), and its homomorphism form `Pauli.toSympHom`.

## Main statements

* `Pauli.mul_eq_scalar_mul_mul`: `P * Q = (-1) ^ (v_P ⊙ v_Q) • Q * P`.
* `Pauli.commute_iff`: two Pauli operators commute exactly when their symplectic form vanishes
  (Gottesman, Proposition 3.14).
* `Pauli.toSymp_eq_iff`: two Pauli operators have the same symplectic vector exactly when they
  differ by a phase.
-/

open Matrix

/-- The Pauli group on the qubits `ι` (Gottesman, Definition 3.1, p. 45). The triple
`(x, z, phase)` stands for the operator `i ^ phase • X ^ x * Z ^ z`. -/
@[ext]
structure Pauli (ι : Type*) where
  /-- The qubits on which the operator has a factor `X`. -/
  x : ι → F2
  /-- The qubits on which the operator has a factor `Z`. -/
  z : ι → F2
  /-- The exponent `k` of the overall phase `i ^ k`. -/
  phase : ZMod 4

namespace Pauli

variable {ι : Type*}

instance [DecidableEq ι] [Fintype ι] : DecidableEq (Pauli ι) := fun P Q =>
  decidable_of_iff (P.x = Q.x ∧ P.z = Q.z ∧ P.phase = Q.phase)
    ⟨fun h => Pauli.ext h.1 h.2.1 h.2.2, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- The Pauli group on `ι` is the product of its three components. -/
def equivProd : Pauli ι ≃ (ι → F2) × (ι → F2) × ZMod 4 where
  toFun P := (P.x, P.z, P.phase)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩

instance [DecidableEq ι] [Fintype ι] : Fintype (Pauli ι) :=
  Fintype.ofEquiv _ equivProd.symm

instance : One (Pauli ι) := ⟨⟨0, 0, 0⟩⟩

@[simp] theorem one_x : (1 : Pauli ι).x = 0 := rfl

@[simp] theorem one_z : (1 : Pauli ι).z = 0 := rfl

@[simp] theorem one_phase : (1 : Pauli ι).phase = 0 := rfl

/-- The negative `-P` of a Pauli operator: the product with the phase `i ^ 2 = -1`. -/
instance : Neg (Pauli ι) := ⟨fun P => ⟨P.x, P.z, P.phase + 2⟩⟩

@[simp] theorem neg_x (P : Pauli ι) : (-P).x = P.x := rfl

@[simp] theorem neg_z (P : Pauli ι) : (-P).z = P.z := rfl

@[simp] theorem neg_phase (P : Pauli ι) : (-P).phase = P.phase + 2 := rfl

section Group

variable [Fintype ι]

instance : Mul (Pauli ι) :=
  ⟨fun P Q => ⟨P.x + Q.x, P.z + Q.z, P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x)⟩⟩

instance : Inv (Pauli ι) :=
  ⟨fun P => ⟨P.x, P.z, -P.phase + F2.toPhase (P.x ⬝ᵥ P.z)⟩⟩

@[simp] theorem mul_x (P Q : Pauli ι) : (P * Q).x = P.x + Q.x := rfl

@[simp] theorem mul_z (P Q : Pauli ι) : (P * Q).z = P.z + Q.z := rfl

@[simp] theorem mul_phase (P Q : Pauli ι) :
    (P * Q).phase = P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) := rfl

@[simp] theorem inv_x (P : Pauli ι) : P⁻¹.x = P.x := rfl

@[simp] theorem inv_z (P : Pauli ι) : P⁻¹.z = P.z := rfl

@[simp] theorem inv_phase (P : Pauli ι) : P⁻¹.phase = -P.phase + F2.toPhase (P.x ⬝ᵥ P.z) := rfl

instance : Group (Pauli ι) where
  mul_assoc P Q R := by
    ext1
    · simp only [mul_x, add_assoc]
    · simp only [mul_z, add_assoc]
    · simp only [mul_phase, mul_x, mul_z, dotProduct_add, add_dotProduct, map_add]
      abel
  one_mul P := by
    ext1 <;> simp
  mul_one P := by
    ext1 <;> simp
  inv_mul_cancel P := by
    ext1
    · simp only [mul_x, inv_x, one_x]; exact F2.vec_add_self _
    · simp only [mul_z, inv_z, one_z]; exact F2.vec_add_self _
    · simp only [mul_phase, inv_phase, inv_z, one_phase, dotProduct_comm P.z P.x]
      have h := F2.toPhase_add_self (P.x ⬝ᵥ P.z)
      linear_combination h

end Group

/-! ### Phases -/

/-- The phase `i ^ k`, as an element of the Pauli group. -/
def scalar (k : ZMod 4) : Pauli ι := ⟨0, 0, k⟩

@[simp] theorem scalar_x (k : ZMod 4) : (scalar k : Pauli ι).x = 0 := rfl

@[simp] theorem scalar_z (k : ZMod 4) : (scalar k : Pauli ι).z = 0 := rfl

@[simp] theorem scalar_phase (k : ZMod 4) : (scalar k : Pauli ι).phase = k := rfl

theorem scalar_injective : Function.Injective (scalar : ZMod 4 → Pauli ι) :=
  fun _ _ h => congrArg Pauli.phase h

@[simp] theorem scalar_zero : (scalar 0 : Pauli ι) = 1 := rfl

theorem neg_one_eq_scalar : (-1 : Pauli ι) = scalar 2 := by
  ext1 <;> simp

/-- A Pauli operator is different from its negative. -/
theorem neg_ne_self (P : Pauli ι) : -P ≠ P := by
  intro h
  have h2 := congrArg Pauli.phase h
  rw [neg_phase, add_eq_left] at h2
  exact absurd h2 (by decide)

theorem neg_one_ne_one : (-1 : Pauli ι) ≠ 1 :=
  neg_ne_self 1

section Scalar

variable [Fintype ι]

theorem scalar_add (k l : ZMod 4) : (scalar (k + l) : Pauli ι) = scalar k * scalar l := by
  ext1 <;> simp

theorem scalar_mul_eq (k : ZMod 4) (P : Pauli ι) : scalar k * P = ⟨P.x, P.z, k + P.phase⟩ := by
  ext1 <;> simp

theorem mul_scalar_eq (P : Pauli ι) (k : ZMod 4) : P * scalar k = ⟨P.x, P.z, P.phase + k⟩ := by
  ext1 <;> simp

/-- Phases are central in the Pauli group. -/
theorem scalar_mul_comm (k : ZMod 4) (P : Pauli ι) : scalar k * P = P * scalar k := by
  rw [scalar_mul_eq, mul_scalar_eq, add_comm]

theorem scalar_inv (k : ZMod 4) : (scalar k : Pauli ι)⁻¹ = scalar (-k) := by
  ext1 <;> simp

/-- The phases, as a homomorphism from the cyclic group of order four. -/
def scalarHom : Multiplicative (ZMod 4) →* Pauli ι where
  toFun k := scalar k.toAdd
  map_one' := rfl
  map_mul' k l := scalar_add k.toAdd l.toAdd

instance : HasDistribNeg (Pauli ι) where
  neg_neg P := by
    ext1
    · rfl
    · rfl
    · simp only [neg_phase, add_assoc]
      rw [show (2 + 2 : ZMod 4) = 0 by decide, add_zero]
  neg_mul P Q := by
    ext1
    · rfl
    · rfl
    · simp only [neg_phase, mul_phase, neg_z]; abel
  mul_neg P Q := by
    ext1
    · rfl
    · rfl
    · simp only [neg_phase, mul_phase, neg_x]; abel

theorem neg_eq_scalar_mul (P : Pauli ι) : -P = scalar 2 * P := by
  rw [scalar_mul_eq, add_comm]; rfl

end Scalar

/-! ### Operators of `X` type and of `Z` type -/

/-- The operator `X ^ a = ⨂ j, X ^ (a j)`. -/
def ofX (a : ι → F2) : Pauli ι := ⟨a, 0, 0⟩

/-- The operator `Z ^ b = ⨂ j, Z ^ (b j)`. -/
def ofZ (b : ι → F2) : Pauli ι := ⟨0, b, 0⟩

@[simp] theorem ofX_x (a : ι → F2) : (ofX a).x = a := rfl

@[simp] theorem ofX_z (a : ι → F2) : (ofX a).z = 0 := rfl

@[simp] theorem ofX_phase (a : ι → F2) : (ofX a).phase = 0 := rfl

@[simp] theorem ofZ_x (b : ι → F2) : (ofZ b).x = 0 := rfl

@[simp] theorem ofZ_z (b : ι → F2) : (ofZ b).z = b := rfl

@[simp] theorem ofZ_phase (b : ι → F2) : (ofZ b).phase = 0 := rfl

@[simp] theorem ofX_zero : ofX (0 : ι → F2) = 1 := rfl

@[simp] theorem ofZ_zero : ofZ (0 : ι → F2) = 1 := rfl

section OfXZ

variable [Fintype ι]

theorem ofX_add (a a' : ι → F2) : ofX (a + a') = ofX a * ofX a' := by
  ext1 <;> simp

theorem ofZ_add (b b' : ι → F2) : ofZ (b + b') = ofZ b * ofZ b' := by
  ext1 <;> simp

/-- Every Pauli operator is `i ^ k • X ^ x * Z ^ z` for its three components. -/
theorem eq_scalar_mul_ofX_mul_ofZ (P : Pauli ι) : P = scalar P.phase * (ofX P.x * ofZ P.z) := by
  ext1 <;> simp

/-- `Z ^ b * X ^ a = (-1) ^ (b · a) • X ^ a * Z ^ b`. -/
theorem ofZ_mul_ofX (b a : ι → F2) :
    ofZ b * ofX a = scalar (F2.toPhase (b ⬝ᵥ a)) * (ofX a * ofZ b) := by
  ext1 <;> simp

end OfXZ

section OneQubit

variable [DecidableEq ι]

/-- The operator `X` at the qubit `j`, with the identity elsewhere. -/
def X (j : ι) : Pauli ι := ofX (Pi.single j 1)

/-- The operator `Z` at the qubit `j`, with the identity elsewhere. -/
def Z (j : ι) : Pauli ι := ofZ (Pi.single j 1)

/-- The operator `Y = i X Z` at the qubit `j`, with the identity elsewhere. -/
def Y (j : ι) : Pauli ι := ⟨Pi.single j 1, Pi.single j 1, 1⟩

theorem Y_eq [Fintype ι] (j : ι) : Y j = scalar 1 * (X j * Z j) := by
  ext1 <;> simp [X, Z, Y]

end OneQubit

/-! ### The binary symplectic representation -/

/-- The binary symplectic representation `v_P = (x | z)` of a Pauli operator, which forgets its
phase (Gottesman, Definitions 3.2 and 3.11, pp. 45 and 56). -/
def toSymp (P : Pauli ι) : Symp ι := Symp.mk P.x P.z

@[simp] theorem x_toSymp (P : Pauli ι) : Symp.x P.toSymp = P.x := rfl

@[simp] theorem z_toSymp (P : Pauli ι) : Symp.z P.toSymp = P.z := rfl

@[simp] theorem toSymp_scalar (k : ZMod 4) : (scalar k : Pauli ι).toSymp = 0 := Symp.mk_zero

/-- Every symplectic vector is the vector of a Pauli operator. -/
theorem toSymp_surjective : Function.Surjective (toSymp : Pauli ι → Symp ι) :=
  fun v => ⟨⟨Symp.x v, Symp.z v, 0⟩, Symp.mk_x_z v⟩

@[simp] theorem toSymp_one : (1 : Pauli ι).toSymp = 0 := Symp.mk_zero

@[simp] theorem toSymp_neg (P : Pauli ι) : (-P).toSymp = P.toSymp := rfl

/-- A Pauli operator has symplectic vector zero exactly when it is a phase. -/
theorem toSymp_eq_zero_iff {P : Pauli ι} : P.toSymp = 0 ↔ ∃ k, P = scalar k := by
  constructor
  · intro h
    exact ⟨P.phase, Pauli.ext (by simpa using congrArg Symp.x h)
      (by simpa using congrArg Symp.z h) rfl⟩
  · rintro ⟨k, rfl⟩
    exact toSymp_scalar k

section ToSymp

variable [Fintype ι]

@[simp] theorem toSymp_mul (P Q : Pauli ι) : (P * Q).toSymp = P.toSymp + Q.toSymp :=
  Symp.mk_add _ _ _ _

@[simp] theorem toSymp_inv (P : Pauli ι) : P⁻¹.toSymp = P.toSymp := rfl

/-- The binary symplectic representation as a group homomorphism onto the additive group of
`Symp ι` (Gottesman, Definition 3.11, p. 56). -/
def toSympHom : Pauli ι →* Multiplicative (Symp ι) where
  toFun P := Multiplicative.ofAdd P.toSymp
  map_one' := by rw [toSymp_one]; rfl
  map_mul' P Q := by rw [toSymp_mul]; rfl

/-- Two Pauli operators have the same symplectic vector exactly when they differ by a phase:
the quotient of the Pauli group by its phases is `Symp ι` (Gottesman, Definitions 3.2 and 3.11). -/
theorem toSymp_eq_iff {P Q : Pauli ι} : P.toSymp = Q.toSymp ↔ ∃ k, Q = scalar k * P := by
  constructor
  · intro h
    refine ⟨Q.phase - P.phase, ?_⟩
    rw [scalar_mul_eq]
    ext1
    · exact (congrArg Symp.x h).symm
    · exact (congrArg Symp.z h).symm
    · simp
  · rintro ⟨k, rfl⟩
    simp

/-! ### Commutation -/

/-- Two Pauli operators commute up to the sign given by the symplectic form of their vectors:
`P * Q = (-1) ^ (v_P ⊙ v_Q) • Q * P`. -/
theorem mul_eq_scalar_mul_mul (P Q : Pauli ι) :
    P * Q = scalar (F2.toPhase (Symp.form P.toSymp Q.toSymp)) * (Q * P) := by
  rw [scalar_mul_eq]
  ext1
  · simp only [mul_x, add_comm]
  · simp only [mul_z, add_comm]
  · simp only [mul_phase, Symp.form_apply, x_toSymp, z_toSymp, map_add,
      dotProduct_comm Q.z P.x, dotProduct_comm P.z Q.x]
    have h := F2.toPhase_add_self (P.x ⬝ᵥ Q.z)
    linear_combination -h

/-- Two Pauli operators commute exactly when the symplectic form of their vectors vanishes
(Gottesman, Proposition 3.14, p. 56). -/
theorem commute_iff {P Q : Pauli ι} : Commute P Q ↔ Symp.form P.toSymp Q.toSymp = 0 := by
  rw [commute_iff_eq, mul_eq_scalar_mul_mul P Q]
  constructor
  · intro h
    have h' := congrArg Pauli.phase (mul_right_cancel (h.trans (one_mul _).symm))
    simpa using h'
  · intro h
    rw [h, map_zero, scalar_zero, one_mul]

/-- Two Pauli operators anticommute exactly when the symplectic form of their vectors is one. -/
theorem mul_eq_neg_mul_iff {P Q : Pauli ι} :
    P * Q = -(Q * P) ↔ Symp.form P.toSymp Q.toSymp = 1 := by
  rw [mul_eq_scalar_mul_mul P Q, neg_eq_scalar_mul]
  constructor
  · intro h
    have h' := congrArg Pauli.phase (mul_right_cancel h)
    simp only [scalar_phase] at h'
    by_contra hne
    rw [(F2.eq_zero_or_eq_one _).resolve_right hne, map_zero] at h'
    exact absurd h' (by decide)
  · intro h
    rw [h, F2.toPhase_one]

/-- Two Pauli operators either commute or anticommute. -/
theorem commute_or_mul_eq_neg_mul (P Q : Pauli ι) : Commute P Q ∨ P * Q = -(Q * P) := by
  rw [commute_iff, mul_eq_neg_mul_iff]
  exact F2.eq_zero_or_eq_one _

end ToSymp

end Pauli

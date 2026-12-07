/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Symplectic.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Pauli groups as central extensions of the symplectic space

`GenPauli ι φ`, for an additive map `φ : K →+ A` from a commutative ring `K` to an abelian group
`A` of phases, is the group of formal operators `ω^k X^x Z^z` with `x z : ι → K` and `k : A`,
multiplied by the rule `Z^b X^a = ω^(φ (b · a)) X^a Z^b`:

`(x, z, k) * (x', z', k') = (x + x', z + z', k + k' + φ (z ⬝ᵥ x'))`.

All Pauli groups of the book are instances:

* qubits: `K = ZMod 2`, `A = ZMod 4` (powers of `i`), `φ a = 2a` (`Pauli`, in
  `FTQCSkel.Pauli.Qubit`);
* qudits of odd prime dimension `p`: `K = A = ZMod p`, `φ = id`;
* qudits of prime power dimension `q = p ^ m`: `K = GF(q)`, `φ` the trace to `ZMod p`, followed
  by `a ↦ 2a` into `ZMod 4` when `p = 2` (`FTQCSkel.Pauli.Qudit`).

Nothing in this file depends on the instance. The commutation of two elements is governed by the
symplectic form: `P * Q = ω^(φ (form P Q)) * (Q * P)`.

Source: Gottesman, Section 3.1 (Definitions 3.1, 3.2), Section 3.4.3 (Definition 3.11,
Proposition 3.14), Section 8.1 (Definitions 8.1, 8.3, eqs. (8.14)-(8.16)).

## Main definitions

* `GenPauli ι φ`: the structure with fields `x`, `z`, `phase`, and its group structure.
* `GenPauli.scalar`, `GenPauli.scalarHom`: the central phases.
* `GenPauli.ofX`, `GenPauli.ofZ`, `GenPauli.X`, `GenPauli.Z`: products of `X`'s and of `Z`'s, and
  the generators at one site.
* `GenPauli.toSymp`, `GenPauli.toSympHom`: the symplectic vector `(x | z)` of an element.
* `GenPauli.ofSymp`: the element `X^x Z^z` with trivial phase.

## Main statements

* `GenPauli.mul_eq_scalar_mul_mul`, `GenPauli.commute_iff`: commutation is governed by the
  symplectic form (Proposition 3.14 in general form).
* `GenPauli.toSymp_eq_iff`: two elements have the same symplectic vector exactly when they differ
  by a phase.
* `GenPauli.eq_scalar_mul_ofX_mul_ofZ`: the normal form.
-/

open Matrix

/-- The Pauli group on the sites `ι` with coefficients in `K` and phases in `A`, where the
phase picked up when a `Z` moves past an `X` is given by `φ : K →+ A`. The element with fields
`x`, `z`, `phase` stands for the operator `ω^phase X^x Z^z`. -/
@[ext]
structure GenPauli (ι : Type*) {K A : Type*} [AddZeroClass K] [AddZeroClass A] (φ : K →+ A) where
  /-- The exponents of `X`, one for each site. -/
  x : ι → K
  /-- The exponents of `Z`, one for each site. -/
  z : ι → K
  /-- The phase, written additively. -/
  phase : A

namespace GenPauli

variable {ι K A : Type*}

section Decidable

variable [AddZeroClass K] [AddZeroClass A] {φ : K →+ A}

instance [DecidableEq (ι → K)] [DecidableEq A] : DecidableEq (GenPauli ι φ) := fun P Q =>
  decidable_of_iff (P.x = Q.x ∧ P.z = Q.z ∧ P.phase = Q.phase)
    ⟨fun h => GenPauli.ext h.1 h.2.1 h.2.2, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

variable (ι φ) in
/-- An element of the Pauli group is a triple of an `x` part, a `z` part and a phase. -/
def equivProd : GenPauli ι φ ≃ (ι → K) × (ι → K) × A where
  toFun P := (P.x, P.z, P.phase)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype (ι → K)] [Fintype A] : Fintype (GenPauli ι φ) :=
  Fintype.ofEquiv _ (equivProd ι φ).symm

instance [Finite (ι → K)] [Finite A] : Finite (GenPauli ι φ) :=
  Finite.of_equiv _ (equivProd ι φ).symm

theorem card_eq [Fintype (ι → K)] [Fintype A] :
    Fintype.card (GenPauli ι φ) = Fintype.card (ι → K) ^ 2 * Fintype.card A := by
  rw [Fintype.card_congr (equivProd ι φ), Fintype.card_prod, Fintype.card_prod, sq, mul_assoc]

end Decidable

section Defs

variable [CommRing K] [AddCommGroup A] {φ : K →+ A}

instance : One (GenPauli ι φ) := ⟨⟨0, 0, 0⟩⟩

@[simp] theorem one_x : (1 : GenPauli ι φ).x = 0 := rfl

@[simp] theorem one_z : (1 : GenPauli ι φ).z = 0 := rfl

@[simp] theorem one_phase : (1 : GenPauli ι φ).phase = 0 := rfl

/-- The central element `ω^a`. -/
def scalar (a : A) : GenPauli ι φ := ⟨0, 0, a⟩

@[simp] theorem scalar_x (a : A) : (scalar a : GenPauli ι φ).x = 0 := rfl

@[simp] theorem scalar_z (a : A) : (scalar a : GenPauli ι φ).z = 0 := rfl

@[simp] theorem scalar_phase (a : A) : (scalar a : GenPauli ι φ).phase = a := rfl

@[simp] theorem scalar_zero : (scalar 0 : GenPauli ι φ) = 1 := rfl

theorem scalar_injective : Function.Injective (scalar : A → GenPauli ι φ) :=
  fun _ _ h => congrArg phase h

@[simp] theorem scalar_inj {a b : A} : (scalar a : GenPauli ι φ) = scalar b ↔ a = b :=
  scalar_injective.eq_iff

@[simp] theorem scalar_eq_one {a : A} : (scalar a : GenPauli ι φ) = 1 ↔ a = 0 :=
  scalar_inj (b := 0)

/-- The element `X^a` with trivial phase. -/
def ofX (a : ι → K) : GenPauli ι φ := ⟨a, 0, 0⟩

/-- The element `Z^b` with trivial phase. -/
def ofZ (b : ι → K) : GenPauli ι φ := ⟨0, b, 0⟩

@[simp] theorem ofX_x (a : ι → K) : (ofX a : GenPauli ι φ).x = a := rfl

@[simp] theorem ofX_z (a : ι → K) : (ofX a : GenPauli ι φ).z = 0 := rfl

@[simp] theorem ofX_phase (a : ι → K) : (ofX a : GenPauli ι φ).phase = 0 := rfl

@[simp] theorem ofZ_x (b : ι → K) : (ofZ b : GenPauli ι φ).x = 0 := rfl

@[simp] theorem ofZ_z (b : ι → K) : (ofZ b : GenPauli ι φ).z = b := rfl

@[simp] theorem ofZ_phase (b : ι → K) : (ofZ b : GenPauli ι φ).phase = 0 := rfl

@[simp] theorem ofX_zero : (ofX 0 : GenPauli ι φ) = 1 := rfl

@[simp] theorem ofZ_zero : (ofZ 0 : GenPauli ι φ) = 1 := rfl

/-- The symplectic vector `(x | z)` of an element of the Pauli group (Gottesman, Definition 3.11,
p. 56). -/
def toSymp (P : GenPauli ι φ) : Symp ι K := Symp.mk P.x P.z

@[simp] theorem x_toSymp (P : GenPauli ι φ) : Symp.x P.toSymp = P.x := rfl

@[simp] theorem z_toSymp (P : GenPauli ι φ) : Symp.z P.toSymp = P.z := rfl

@[simp] theorem toSymp_one : (1 : GenPauli ι φ).toSymp = 0 := Symp.mk_zero

@[simp] theorem toSymp_scalar (a : A) : (scalar a : GenPauli ι φ).toSymp = 0 := Symp.mk_zero

theorem toSymp_ofX (a : ι → K) : (ofX a : GenPauli ι φ).toSymp = Symp.mk a 0 := rfl

theorem toSymp_ofZ (b : ι → K) : (ofZ b : GenPauli ι φ).toSymp = Symp.mk 0 b := rfl

/-- The element `X^x Z^z` with trivial phase attached to a symplectic vector. This is a section
of `toSymp`; it is not a homomorphism. -/
def ofSymp (v : Symp ι K) : GenPauli ι φ := ⟨Symp.x v, Symp.z v, 0⟩

@[simp] theorem ofSymp_x (v : Symp ι K) : (ofSymp v : GenPauli ι φ).x = Symp.x v := rfl

@[simp] theorem ofSymp_z (v : Symp ι K) : (ofSymp v : GenPauli ι φ).z = Symp.z v := rfl

@[simp] theorem ofSymp_phase (v : Symp ι K) : (ofSymp v : GenPauli ι φ).phase = 0 := rfl

@[simp] theorem toSymp_ofSymp (v : Symp ι K) : (ofSymp v : GenPauli ι φ).toSymp = v :=
  Symp.mk_x_z v

theorem toSymp_surjective : Function.Surjective (toSymp : GenPauli ι φ → Symp ι K) :=
  fun v => ⟨ofSymp v, toSymp_ofSymp v⟩

/-- An element has symplectic vector zero exactly when it is a phase. -/
theorem toSymp_eq_zero_iff {P : GenPauli ι φ} : P.toSymp = 0 ↔ P = scalar P.phase := by
  rw [toSymp, Symp.mk_eq_zero]
  exact ⟨fun h => GenPauli.ext h.1 h.2 rfl, fun h => ⟨congrArg x h, congrArg z h⟩⟩

section Generators

variable [DecidableEq ι]

/-- The operator `X` on the site `j`. -/
def X (j : ι) : GenPauli ι φ := ofX (Pi.single j 1)

/-- The operator `Z` on the site `j`. -/
def Z (j : ι) : GenPauli ι φ := ofZ (Pi.single j 1)

theorem X_def (j : ι) : (X j : GenPauli ι φ) = ofX (Pi.single j 1) := rfl

theorem Z_def (j : ι) : (Z j : GenPauli ι φ) = ofZ (Pi.single j 1) := rfl

@[simp] theorem X_x (j : ι) : (X j : GenPauli ι φ).x = Pi.single j 1 := rfl

@[simp] theorem X_z (j : ι) : (X j : GenPauli ι φ).z = 0 := rfl

@[simp] theorem X_phase (j : ι) : (X j : GenPauli ι φ).phase = 0 := rfl

@[simp] theorem Z_x (j : ι) : (Z j : GenPauli ι φ).x = 0 := rfl

@[simp] theorem Z_z (j : ι) : (Z j : GenPauli ι φ).z = Pi.single j 1 := rfl

@[simp] theorem Z_phase (j : ι) : (Z j : GenPauli ι φ).phase = 0 := rfl

end Generators

end Defs

section Group

variable [Fintype ι] [CommRing K] [AddCommGroup A] {φ : K →+ A}

instance : Mul (GenPauli ι φ) :=
  ⟨fun P Q => ⟨P.x + Q.x, P.z + Q.z, P.phase + Q.phase + φ (P.z ⬝ᵥ Q.x)⟩⟩

instance : Inv (GenPauli ι φ) := ⟨fun P => ⟨-P.x, -P.z, -P.phase + φ (P.z ⬝ᵥ P.x)⟩⟩

@[simp] theorem mul_x (P Q : GenPauli ι φ) : (P * Q).x = P.x + Q.x := rfl

@[simp] theorem mul_z (P Q : GenPauli ι φ) : (P * Q).z = P.z + Q.z := rfl

/-- The phase of a product: the phases add, and moving the `Z`'s of the left factor past the
`X`'s of the right factor contributes `φ (z ⬝ᵥ x')`. -/
@[simp] theorem mul_phase (P Q : GenPauli ι φ) :
    (P * Q).phase = P.phase + Q.phase + φ (P.z ⬝ᵥ Q.x) := rfl

@[simp] theorem inv_x (P : GenPauli ι φ) : P⁻¹.x = -P.x := rfl

@[simp] theorem inv_z (P : GenPauli ι φ) : P⁻¹.z = -P.z := rfl

@[simp] theorem inv_phase (P : GenPauli ι φ) : P⁻¹.phase = -P.phase + φ (P.z ⬝ᵥ P.x) := rfl

instance : Group (GenPauli ι φ) where
  mul_assoc P Q R := by
    ext1
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · simp only [mul_phase, mul_x, mul_z, dotProduct_add, add_dotProduct, map_add]
      abel
  one_mul P := by ext1 <;> simp
  mul_one P := by ext1 <;> simp
  inv_mul_cancel P := by ext1 <;> simp

@[simp] theorem pow_x (P : GenPauli ι φ) (n : ℕ) : (P ^ n).x = n • P.x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_x, ih, succ_nsmul]

@[simp] theorem pow_z (P : GenPauli ι φ) (n : ℕ) : (P ^ n).z = n • P.z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_z, ih, succ_nsmul]

/-- The phase of a power: `n` times the phase plus `n (n - 1) / 2` times the phase `φ (z ⬝ᵥ x)`
of one reordering. -/
theorem pow_phase (P : GenPauli ι φ) (n : ℕ) :
    (P ^ n).phase = n • P.phase + n.choose 2 • φ (P.z ⬝ᵥ P.x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_phase, ih, pow_z, smul_dotProduct, map_nsmul, Nat.choose_succ_succ,
      Nat.choose_one_right, succ_nsmul, add_nsmul]
    abel

/-! ### Phases -/

theorem scalar_add (a b : A) : (scalar (a + b) : GenPauli ι φ) = scalar a * scalar b := by
  ext1 <;> simp

/-- Multiplying by a phase on the left adds to the phase. -/
theorem scalar_mul_eq (a : A) (P : GenPauli ι φ) : scalar a * P = ⟨P.x, P.z, a + P.phase⟩ := by
  ext1 <;> simp

/-- Multiplying by a phase on the right adds to the phase. -/
theorem mul_scalar_eq (P : GenPauli ι φ) (a : A) : P * scalar a = ⟨P.x, P.z, P.phase + a⟩ := by
  ext1 <;> simp

/-- Phases are central. -/
theorem scalar_mul_comm (a : A) (P : GenPauli ι φ) : scalar a * P = P * scalar a := by
  rw [scalar_mul_eq, mul_scalar_eq, add_comm]

theorem scalar_commute (a : A) (P : GenPauli ι φ) : Commute (scalar a) P :=
  scalar_mul_comm a P

@[simp] theorem scalar_inv (a : A) : (scalar a : GenPauli ι φ)⁻¹ = scalar (-a) := by
  ext1 <;> simp

@[simp] theorem scalar_pow (a : A) (n : ℕ) : (scalar a : GenPauli ι φ) ^ n = scalar (n • a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← scalar_add, succ_nsmul]

variable (ι φ) in
/-- The phases as a group homomorphism into the Pauli group. -/
def scalarHom : Multiplicative A →* GenPauli ι φ where
  toFun a := scalar a.toAdd
  map_one' := rfl
  map_mul' a b := scalar_add a.toAdd b.toAdd

@[simp] theorem scalarHom_apply (a : Multiplicative A) :
    scalarHom ι φ a = scalar a.toAdd := rfl

/-! ### Products of `X`'s and of `Z`'s -/

theorem ofX_add (a a' : ι → K) : (ofX (a + a') : GenPauli ι φ) = ofX a * ofX a' := by
  ext1 <;> simp

theorem ofZ_add (b b' : ι → K) : (ofZ (b + b') : GenPauli ι φ) = ofZ b * ofZ b' := by
  ext1 <;> simp

@[simp] theorem ofX_inv (a : ι → K) : (ofX a : GenPauli ι φ)⁻¹ = ofX (-a) := by
  ext1 <;> simp

@[simp] theorem ofZ_inv (b : ι → K) : (ofZ b : GenPauli ι φ)⁻¹ = ofZ (-b) := by
  ext1 <;> simp

/-- The normal form: every element is a phase times a product of `X`'s times a product of
`Z`'s. -/
theorem eq_scalar_mul_ofX_mul_ofZ (P : GenPauli ι φ) :
    P = scalar P.phase * ofX P.x * ofZ P.z := by
  ext1 <;> simp

/-- Moving `Z^b` past `X^a` costs the phase `φ (b ⬝ᵥ a)` (Gottesman, eq. (8.14), p. 127). -/
theorem ofZ_mul_ofX (a b : ι → K) :
    (ofZ b * ofX a : GenPauli ι φ) = scalar (φ (b ⬝ᵥ a)) * (ofX a * ofZ b) := by
  ext1 <;> simp

section Generators

variable [DecidableEq ι]

/-- `Z` and `X` on the same site: `Z X = ω X Z` with `ω = φ 1` (Gottesman, eq. (3.4), p. 45, for
qubits, where `ω = -1`; Definition 8.1, p. 126, for qudits). -/
theorem Z_mul_X_self (j : ι) :
    (Z j * X j : GenPauli ι φ) = scalar (φ 1) * (X j * Z j) := by
  rw [Z_def, X_def, ofZ_mul_ofX]; simp

/-- `Z` and `X` on different sites commute. -/
theorem Z_mul_X_of_ne {i j : ι} (hij : i ≠ j) : (Z i * X j : GenPauli ι φ) = X j * Z i := by
  rw [Z_def, X_def, ofZ_mul_ofX]; simp [hij]

end Generators

/-! ### The symplectic vector of an element -/

@[simp] theorem toSymp_mul (P Q : GenPauli ι φ) : (P * Q).toSymp = P.toSymp + Q.toSymp :=
  (Symp.mk_add _ _ _ _).symm

@[simp] theorem toSymp_inv (P : GenPauli ι φ) : P⁻¹.toSymp = -P.toSymp :=
  (Symp.mk_neg _ _).symm

@[simp] theorem toSymp_pow (P : GenPauli ι φ) (n : ℕ) : (P ^ n).toSymp = n • P.toSymp := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, toSymp_mul, ih, succ_nsmul]

variable (ι φ) in
/-- The symplectic vector as a group homomorphism to the additive group of the symplectic
space (Gottesman, Definition 3.11, p. 56). Its kernel is the group of phases. -/
def toSympHom : GenPauli ι φ →* Multiplicative (Symp ι K) where
  toFun P := Multiplicative.ofAdd P.toSymp
  map_one' := by rw [toSymp_one]; rfl
  map_mul' P Q := by rw [toSymp_mul]; rfl

@[simp] theorem toSympHom_apply (P : GenPauli ι φ) :
    toSympHom ι φ P = Multiplicative.ofAdd P.toSymp := rfl

theorem eq_scalar_mul_ofSymp (P : GenPauli ι φ) : P = scalar P.phase * ofSymp P.toSymp := by
  ext1 <;> simp

theorem ofSymp_add (v w : Symp ι K) :
    (ofSymp (v + w) : GenPauli ι φ) =
      scalar (-φ (Symp.z v ⬝ᵥ Symp.x w)) * (ofSymp v * ofSymp w) := by
  ext1 <;> simp

/-- Two elements have the same symplectic vector exactly when they differ by a phase. -/
theorem toSymp_eq_iff {P Q : GenPauli ι φ} : P.toSymp = Q.toSymp ↔ ∃ a, Q = scalar a * P := by
  constructor
  · intro h
    rw [toSymp, toSymp, Symp.mk_inj] at h
    refine ⟨Q.phase - P.phase, ?_⟩
    rw [scalar_mul_eq]
    ext1 <;> simp [h.1, h.2]
  · rintro ⟨a, rfl⟩
    simp

/-- The kernel of the symplectic vector map is the group of phases. -/
theorem ker_toSympHom : (toSympHom ι φ).ker = (scalarHom ι φ).range := by
  ext P
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, toSympHom_apply]
  constructor
  · intro h
    exact ⟨Multiplicative.ofAdd P.phase,
      (toSymp_eq_zero_iff.1 (Multiplicative.ofAdd.injective h)).symm⟩
  · rintro ⟨a, rfl⟩
    simp

/-! ### Commutation -/

/-- Exchanging two elements of the Pauli group costs the phase given by the symplectic form of
their vectors: `P Q = ω^(φ (form P Q)) Q P` (Gottesman, Proposition 3.14, p. 56, and
eqs. (8.15)-(8.16), p. 127). -/
theorem mul_eq_scalar_mul_mul (P Q : GenPauli ι φ) :
    P * Q = scalar (φ (Symp.form P.toSymp Q.toSymp)) * (Q * P) := by
  rw [scalar_mul_eq]
  ext1
  · exact add_comm _ _
  · exact add_comm _ _
  · simp only [mul_phase, Symp.form_apply, x_toSymp, z_toSymp, map_sub, dotProduct_comm P.x]
    abel

/-- Two elements commute exactly when the phase attached to the symplectic form of their
vectors vanishes (Gottesman, Proposition 3.14, p. 56, in general form). -/
theorem commute_iff {P Q : GenPauli ι φ} :
    Commute P Q ↔ φ (Symp.form P.toSymp Q.toSymp) = 0 := by
  rw [Commute, SemiconjBy, mul_eq_scalar_mul_mul P Q]
  constructor
  · intro h
    exact scalar_eq_one.1 (mul_right_cancel (h.trans (one_mul _).symm))
  · intro h
    rw [h, scalar_zero, one_mul]

/-- When `φ` is injective, two elements commute exactly when their symplectic vectors are
orthogonal. -/
theorem commute_iff_of_injective (hφ : Function.Injective φ) {P Q : GenPauli ι φ} :
    Commute P Q ↔ Symp.form P.toSymp Q.toSymp = 0 := by
  rw [commute_iff, map_eq_zero_iff φ hφ]

/-- Whether two elements commute depends only on their symplectic vectors. -/
theorem commute_congr {P P' Q Q' : GenPauli ι φ} (hP : P.toSymp = P'.toSymp)
    (hQ : Q.toSymp = Q'.toSymp) : Commute P Q ↔ Commute P' Q' := by
  rw [commute_iff, commute_iff, hP, hQ]



end Group

end GenPauli

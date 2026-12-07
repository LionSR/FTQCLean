/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.DeriveFintype

/-!
# The field with four elements, as a concrete type

`GF4` is the field `{0, 1, ω, ω²}` with `ω² = ω + 1`, written as pairs `re + im * ω` of
elements of `ZMod 2`. All its operations compute, equality is decidable and the type is a
`Fintype`, so that identities over `GF4`, and facts about explicit matrices over `GF4`, are
proved by `decide`. Mathlib's `GaloisField 2 2` is the same field but none of its operations
compute; `GF4.equivGaloisField` links the two.

The conjugation is the Frobenius map `a ↦ a ^ 2`, the trace to `ZMod 2` is `a ↦ a + a ^ 2`,
which is the coefficient of `ω`, and the trace-Hermitian form is `(a, b) ↦ tr (conj a * b)`.
An element `x + z * ω` corresponds to the one-qubit Pauli operator with binary symplectic
representation `(x | z)`: `0, 1, ω, ω²` are `I, X, Z, Y`, and the trace-Hermitian form is the
symplectic form.

Source: Gottesman, Section 4.4.1 (p. 70) and Section 5.2.3 to 5.2.4 (pp. 82 to 84).

## Main definitions

* `GF4`, `GF4.ω`, the `Field GF4` instance.
* `GF4.conj : GF4 →+* GF4`, `GF4.tr : GF4 →+ ZMod 2`, `GF4.traceHerm`.
* `GF4.xzEquiv : GF4 ≃+ ZMod 2 × ZMod 2`.
* `GF4.equivGaloisField : GF4 ≃ₐ[ZMod 2] GaloisField 2 2`.

## Main statements

* `GF4.traceHerm_mk`: the trace-Hermitian form is the symplectic form in coordinates.
* `GF4.trace_eq_tr`: `GF4.tr` is the field trace.
-/

/-- The field with four elements: `re + im * ω` with `ω ^ 2 = ω + 1`. -/
@[ext]
structure GF4 where
  /-- The coefficient of `1`. -/
  re : ZMod 2
  /-- The coefficient of `ω`. -/
  im : ZMod 2
  deriving DecidableEq, Fintype

namespace GF4

instance : Zero GF4 := ⟨⟨0, 0⟩⟩

instance : One GF4 := ⟨⟨1, 0⟩⟩

instance : Add GF4 := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩

instance : Neg GF4 := ⟨fun a => a⟩

instance : Mul GF4 :=
  ⟨fun a b => ⟨a.re * b.re + a.im * b.im, a.re * b.im + a.im * b.re + a.im * b.im⟩⟩

instance : Inv GF4 := ⟨fun a => a * a⟩

/-- The generator `ω` of the field with four elements, a root of `X ^ 2 + X + 1`. -/
def ω : GF4 := ⟨0, 1⟩

set_option maxRecDepth 4000 in
instance : Field GF4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_comm := by decide
  zero_mul := by decide
  mul_zero := by decide
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _
  nnratCast_def := fun _ => rfl
  ratCast_def := fun _ => rfl

instance : CharP GF4 2 := CharTwo.of_one_ne_zero_of_two_eq_zero (by decide) (by decide)

instance : Algebra (ZMod 2) GF4 := ZMod.algebra GF4 2

@[simp] theorem zero_re : (0 : GF4).re = 0 := rfl
@[simp] theorem zero_im : (0 : GF4).im = 0 := rfl
@[simp] theorem one_re : (1 : GF4).re = 1 := rfl
@[simp] theorem one_im : (1 : GF4).im = 0 := rfl
@[simp] theorem add_re (a b : GF4) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : GF4) : (a + b).im = a.im + b.im := rfl
@[simp] theorem neg_eq (a : GF4) : -a = a := rfl

theorem card : Fintype.card GF4 = 4 := by decide

theorem ω_sq : ω ^ 2 = ω + 1 := by decide

theorem ω_pow_three : ω ^ 3 = 1 := by decide

theorem pow_four (a : GF4) : a ^ 4 = a := by revert a; decide

theorem add_self (a : GF4) : a + a = 0 := by revert a; decide

/-- The four elements of the field. -/
theorem eq_zero_or_eq_one_or (a : GF4) : a = 0 ∨ a = 1 ∨ a = ω ∨ a = ω ^ 2 := by
  revert a; decide

/-- The nonzero elements of the field, as a list: this is the list of letters that the
enumeration of low-weight words over `GF4` uses. -/
def nonzeroList : List GF4 := [1, ω, ω ^ 2]

theorem mem_nonzeroList (a : GF4) : a ∈ nonzeroList ↔ a ≠ 0 := by revert a; decide

/-! ### Conjugation and trace -/

/-- The conjugation of the field with four elements: the Frobenius map `a ↦ a ^ 2`, which
exchanges `ω` and `ω ^ 2`. -/
def conj : GF4 →+* GF4 := frobenius GF4 2

theorem conj_apply (a : GF4) : conj a = a ^ 2 := rfl

@[simp] theorem conj_conj (a : GF4) : conj (conj a) = a := by revert a; decide

@[simp] theorem conj_ω : conj ω = ω ^ 2 := rfl

theorem conj_mk (x z : ZMod 2) : conj ⟨x, z⟩ = ⟨x + z, z⟩ := by revert x z; decide

/-- The trace from the field with four elements to the field with two elements,
`a ↦ a + a ^ 2`: the coefficient of `ω`. -/
def tr : GF4 →+ ZMod 2 where
  toFun a := a.im
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem tr_mk (x z : ZMod 2) : tr ⟨x, z⟩ = z := rfl

theorem mk_tr_zero (a : GF4) : (⟨tr a, 0⟩ : GF4) = a + conj a := by revert a; decide

theorem tr_conj (a : GF4) : tr (conj a) = tr a := by revert a; decide

theorem finrank_eq_two : Module.finrank (ZMod 2) GF4 = 2 := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := GF4)
  rw [card, ZMod.card] at h
  exact Nat.pow_right_injective (le_refl 2) (by simpa using h.symm)

/-- The structure map from the field with two elements sends `c` to `c + 0 * ω`. -/
theorem algebraMap_apply (c : ZMod 2) : algebraMap (ZMod 2) GF4 c = ⟨c, 0⟩ := by
  revert c; decide

/-- The map `GF4.tr` is the field trace of the extension of the field with two elements
(Gottesman, equation (5.15), p. 82). -/
theorem trace_eq_tr (a : GF4) : Algebra.trace (ZMod 2) GF4 a = tr a := by
  apply (algebraMap (ZMod 2) GF4).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_eq_two, algebraMap_apply, mk_tr_zero]
  simp [Finset.sum_range_succ, conj_apply]

/-- The trace-Hermitian form `(a, b) ↦ tr (conj a * b)` of the field with four elements, a
bilinear form over the field with two elements (Gottesman, Section 5.2.3, p. 82). -/
def traceHerm : LinearMap.BilinForm (ZMod 2) GF4 :=
  LinearMap.mk₂ (ZMod 2) (fun a b => tr (conj a * b))
    (fun a a' b => by simp [add_mul])
    (fun c a b => by rw [ZMod.map_smul, smul_mul_assoc, ZMod.map_smul])
    (fun a b b' => by simp [mul_add])
    (fun c a b => by rw [mul_smul_comm, ZMod.map_smul])

@[simp] theorem traceHerm_apply (a b : GF4) : traceHerm a b = tr (conj a * b) := rfl

/-- In the coordinates `x + z * ω`, the trace-Hermitian form is the symplectic form
`x * z' + x' * z` (Gottesman, Section 5.2.3, p. 82). -/
theorem traceHerm_mk (x z x' z' : ZMod 2) :
    traceHerm ⟨x, z⟩ ⟨x', z'⟩ = x * z' + x' * z := by
  revert x z x' z'; decide

theorem traceHerm_self (a : GF4) : traceHerm a a = 0 := by revert a; decide

theorem traceHerm_comm (a b : GF4) : traceHerm a b = traceHerm b a := by revert a b; decide

/-- The trace-Hermitian form is nondegenerate in each argument. -/
theorem eq_zero_of_traceHerm_eq_zero {a : GF4} (h : ∀ b, traceHerm a b = 0) : a = 0 := by
  revert a; decide

/-- A product `conj a * b` vanishes under the trace together with `conj a * (ω * b)` only if
it is zero: this is why a linear code over `GF4` is trace-Hermitian self-orthogonal exactly
when it is Hermitian self-orthogonal (Gottesman, Proposition 5.3, p. 83). -/
theorem eq_zero_of_tr_eq_zero_of_tr_ω_mul_eq_zero {c : GF4} (h1 : tr c = 0)
    (h2 : tr (ω * c) = 0) : c = 0 := by
  revert c; decide

/-! ### Coordinates -/

/-- The coordinates `(x, z)` of the element `x + z * ω`; under the correspondence with
one-qubit Pauli operators these are the `X` part and the `Z` part. -/
def xzEquiv : GF4 ≃+ ZMod 2 × ZMod 2 where
  toFun a := (a.re, a.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-! ### Link with Mathlib's Galois field -/

/-- The concrete field with four elements is Mathlib's `GaloisField 2 2`. -/
noncomputable def equivGaloisField : GF4 ≃ₐ[ZMod 2] GaloisField 2 2 :=
  GaloisField.algEquivGaloisFieldOfFintype 2 2 (by decide)

end GF4

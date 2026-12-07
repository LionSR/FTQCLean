/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Symplectic.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Prescribed values of a nondegenerate form on an independent family

For a nondegenerate bilinear form `B` on a finite-dimensional space and a linearly independent
family `v : m → V`, the linear conditions `B (v i) w = s i` have a solution `w` for every choice
of the values `s`, and over a finite field the number of solutions is `|V| / |K| ^ |m|`. For one
nonzero vector this says that `w ↦ B v w` takes each value of `K` equally often.

Source: Gottesman, Lemma 3.15 (p. 57) and its use in Proposition 3.16 and Theorem 3.11.

## Main statements

* `LinearMap.BilinForm.exists_forall_apply_eq`: existence of a solution.
* `LinearMap.BilinForm.card_forall_apply_eq`: the number of solutions over a finite field.
* `LinearMap.BilinForm.card_apply_eq`, `LinearMap.BilinForm.card_apply_ne_zero`: one nonzero
  vector pairs to a given value with a fraction `1 / |K|` of the space, hence nontrivially with a
  fraction `(|K| - 1) / |K|`.
-/

open Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}
  {m : Type*}

/-- A linear functional with prescribed values on a linearly independent family. -/
theorem exists_dual_apply_eq (v : m → V) (hv : LinearIndependent K v) (s : m → K) :
    ∃ f : Module.Dual K V, ∀ i, f (v i) = s i := by
  refine ⟨(Basis.sumExtend hv).constr K (Sum.elim s 0), fun i => ?_⟩
  have h : v i = Basis.sumExtend hv (Sum.inl i) := by simp [Basis.sumExtend]; rfl
  rw [h, Basis.constr_basis]
  rfl

/-- For a nondegenerate form on a finite-dimensional space and a linearly independent family
`v`, every choice of values `s` is realized: there is `w` with `B (v i) w = s i` for all `i`
(Gottesman, Lemma 3.15, p. 57, existence part, over any field). -/
theorem exists_forall_apply_eq [FiniteDimensional K V] (hB : B.Nondegenerate) (v : m → V)
    (hv : LinearIndependent K v) (s : m → K) : ∃ w, ∀ i, B (v i) w = s i := by
  obtain ⟨f, hf⟩ := exists_dual_apply_eq v hv s
  refine ⟨(B.flip.toDual hB.flip).symm f, fun i => ?_⟩
  rw [← hf i]
  exact BilinForm.apply_toDual_symm_apply (B := B.flip) (hB := hB.flip) f (v i)

/-- Over a finite field, the number of `w` with `B (v i) w = s i` for all `i`, for a linearly
independent family `v` indexed by `m`, is `|V| / |K| ^ |m|` (Gottesman, Lemma 3.15, p. 57,
counting part, in the symplectic space).

**Book erratum:** the book states the count `2 ^ (2n - m)` for elements of the Pauli group; that
is the number of solutions in the symplectic space, that is, of Pauli operators up to phase. In
the Pauli group with its four phases the count is four times larger. -/
theorem card_forall_apply_eq [Finite K] [FiniteDimensional K V] [Fintype m]
    (hB : B.Nondegenerate) (v : m → V) (hv : LinearIndependent K v) (s : m → K) :
    Nat.card {w : V // ∀ i, B (v i) w = s i} * Nat.card K ^ Fintype.card m = Nat.card V := by
  let f : V →+ (m → K) := (LinearMap.pi fun i => B (v i)).toAddMonoidHom
  have hf : Function.Surjective f := fun t => by
    obtain ⟨w, hw⟩ := exists_forall_apply_eq hB v hv t
    exact ⟨w, funext hw⟩
  have h1 : Nat.card {w : V // ∀ i, B (v i) w = s i} = Nat.card f.ker := by
    rw [← Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hf s)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w => by
      simp [f, funext_iff])
  rw [h1, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := m)]

/-- Over a finite field, pairing with a nonzero vector takes each value equally often. -/
theorem card_apply_eq [Finite K] [FiniteDimensional K V] (hB : B.Nondegenerate) {v : V}
    (hv : v ≠ 0) (c : K) : Nat.card {w : V // B v w = c} * Nat.card K = Nat.card V := by
  have h := card_forall_apply_eq hB (fun _ : Unit => v) (linearIndependent_unique_iff.2 hv)
    (fun _ => c)
  rwa [Fintype.card_unit, pow_one,
    Nat.card_congr (Equiv.subtypeEquivRight (q := fun w => B v w = c) fun w =>
      ⟨fun h => h (), fun h _ => h⟩)] at h

/-- Over a finite field with `q` elements, a nonzero vector pairs nontrivially with exactly the
fraction `(q - 1) / q` of the space; for `q = 2`, with exactly half of it. -/
theorem card_apply_ne_zero [Finite K] [FiniteDimensional K V] (hB : B.Nondegenerate) {v : V}
    (hv : v ≠ 0) :
    Nat.card {w : V // B v w ≠ 0} * Nat.card K + Nat.card V = Nat.card K * Nat.card V := by
  classical
  have : Finite V := Module.finite_of_finite K
  have h : Nat.card {w : V // B v w = 0} + Nat.card {w : V // B v w ≠ 0} = Nat.card V := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _)]
  calc _ = (Nat.card {w : V // B v w = 0} + Nat.card {w : V // B v w ≠ 0}) * Nat.card K := by
        rw [← card_apply_eq hB hv 0]; ring
    _ = _ := by rw [h, mul_comm]

end LinearMap.BilinForm

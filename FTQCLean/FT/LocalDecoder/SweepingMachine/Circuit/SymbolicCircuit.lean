/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.PeriodMemory

/-!
# The circuit of the memory with entries in an algebra

The circuit of `PeriodMemory.lean` (`periodKraus`), with an environment of dimension one, and with
the operators of the noise periods taken in a `ℂ`-algebra `R`, not necessarily commutative: the
ideal operations are scalar. For the bath of `WeylClassical.lean`, `R` is the group algebra of the
couplings, and the noise periods are polynomials in the Weyl operators.

* `map_symKraus_hom`: an algebra homomorphism `R → R'` gives the circuit over `R'`.

* `symKraus`: the operator for the records `rs`.
* `map_symKraus`: **an algebra homomorphism `R → ℂ` applied to the entries gives `periodKraus` for
  the images of the noise periods.**
-/

open Finset Matrix
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot prepK readK matchK memoryOperator dataOperator recordEquiv)

variable {L T : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]

/-- An ideal operation, with scalar entries. -/
noncomputable abbrev ideal {n m : Type} (C : Matrix n m ℂ) : Matrix (n × Unit) (m × Unit) R :=
  (onSystem Unit C).map (algebraMap ℂ R)

/-- The operators of a round, for operators of the periods with entries in `R`. -/
noncomputable def symRound (U : ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R)
    (D : Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R) (r : Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R :=
  D * (ideal (R := R) (readK r) * (U 5 * (U 4 * (ideal (R := R) (matchK L .west) * (U 3 *
    (ideal (R := R) (matchK L .south) * (U 2 * (ideal (R := R) (matchK L .north) *
      (U 1 * (ideal (R := R) (matchK L .east) * (U 0 * ideal (R := R) (prepK L))))))))))))

/-- The circuit, for operators of the periods with entries in `R`. -/
noncomputable def symMemory : ∀ {T : ℕ}, (Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R) →
    (Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R) →
    (Fin (T + 1) → Anc L → F2) →
      Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R
  | 0, _, _, rs => ideal (R := R) (dataOperator ((recordEquiv L).symm (rs 0)))
  | _ + 1, U, D, rs => symMemory (fun t => U t.succ) (fun t => D t.succ) (fun t => rs t.succ) *
      symRound (U 0) (D 0) (rs 0)

variable [NeZero L]

/-- The operator for the records `rs`: the circuit and the correction. -/
noncomputable def symKraus {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R)
    (rs : Fin (T + 1) → Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R :=
  ideal (R := R) (Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) * symMemory U D rs

variable (φ : R →ₐ[ℂ] ℂ)

omit [NeZero L] in
theorem map_mul_alg {a b c : Type} [Fintype b] (M : Matrix a b R) (N : Matrix b c R) :
    (M * N).map φ = M.map φ * N.map φ := by
  ext i j
  rw [map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  simp only [map_mul, map_apply]

omit [NeZero L] in
theorem map_ideal {n m : Type} (C : Matrix n m ℂ) :
    (ideal (R := R) C).map φ = onSystem Unit C := by
  ext i j
  simp only [map_apply, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

omit [NeZero L] in
theorem map_symRound (U : ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R)
    (D : Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R) (r : Anc L → F2) :
    (symRound U D r).map φ = periodRound (fun k => (U k).map φ) (D.map φ) r := by
  simp only [symRound, periodRound, map_mul_alg, map_ideal]

omit [NeZero L] in
theorem map_symMemory : ∀ {T : ℕ} (U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R)
    (rs : Fin (T + 1) → Anc L → F2),
    (symMemory U D rs).map φ = periodMemory (fun t k => (U t k).map φ) (fun t => (D t).map φ) rs
  | 0, _, _, rs => by simp only [symMemory, periodMemory, map_ideal]
  | _ + 1, U, D, rs => by
    rw [symMemory, periodMemory, map_mul_alg, map_symMemory, map_symRound]

theorem map_symKraus {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R)
    (rs : Fin (T + 1) → Anc L → F2) :
    (symKraus M ℓ U D rs).map φ =
      periodKraus M ℓ (fun t k => (U t k).map φ) (fun t => (D t).map φ) rs := by
  rw [symKraus, periodKraus, map_mul_alg, map_ideal, map_symMemory]

section Hom

variable {R' : Type*} [Ring R'] [Algebra ℂ R'] (ψ : R →ₐ[ℂ] R')

omit [NeZero L] in
theorem map_mul_hom {a b c : Type} [Fintype b] (M : Matrix a b R) (N : Matrix b c R) :
    (M * N).map ψ = M.map ψ * N.map ψ := by
  ext i j
  rw [map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  simp only [map_mul, map_apply]

omit [NeZero L] in
theorem map_ideal_hom {n m : Type} (C : Matrix n m ℂ) :
    (ideal (R := R) C).map ψ = ideal (R := R') C := by
  ext i j
  simp only [map_apply, AlgHom.commutes]

omit [NeZero L] in
theorem map_symRound_hom (U : ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R)
    (D : Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R) (r : Anc L → F2) :
    (symRound U D r).map ψ = symRound (fun k => (U k).map ψ) (D.map ψ) r := by
  simp only [symRound, map_mul_hom, map_ideal_hom]

omit [NeZero L] in
theorem map_symMemory_hom : ∀ {T : ℕ}
    (U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R)
    (rs : Fin (T + 1) → Anc L → F2),
    (symMemory U D rs).map ψ = symMemory (fun t k => (U t k).map ψ) (fun t => (D t).map ψ) rs
  | 0, _, _, rs => by simp only [symMemory, map_ideal_hom]
  | _ + 1, U, D, rs => by
    rw [symMemory, symMemory, map_mul_hom, map_symMemory_hom, map_symRound_hom]

/-- **An algebra homomorphism `R → R'` applied to the entries of the circuit** gives the circuit
for the images of the noise periods. -/
theorem map_symKraus_hom {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R)
    (rs : Fin (T + 1) → Anc L → F2) :
    (symKraus M ℓ U D rs).map ψ =
      symKraus M ℓ (fun t k => (U t k).map ψ) (fun t => (D t).map ψ) rs := by
  rw [symKraus, symKraus, map_mul_hom, map_ideal_hom, map_symMemory_hom]

end Hom

end LocalDecoder.Sweep.Circuit

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.SymbolicCircuit

/-!
# The circuit with entries in the operators of an environment

A matrix over the system with entries in the operators `Matrix E E ℂ` of an environment is a matrix
over the system and the environment (`flat`). The circuit of `SymbolicCircuit.lean` with entries
in `Matrix E E ℂ` is the circuit of `PeriodMemory.lean` with the environment `E`.

* `flat_mul`, `flat_ideal`: the flattening is multiplicative and maps ideal operations to
  `onSystem E`.
* `flat_symKraus`: **the flattened symbolic circuit is `periodKraus`** for the flattened noise.
-/

open Finset Matrix
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot prepK readK matchK memoryOperator dataOperator recordEquiv)

variable {L T : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- A matrix with entries in the operators of `E`, as a matrix over the system and `E`. -/
def flat {n m : Type} (M : Matrix (n × Unit) (m × Unit) (Matrix E E ℂ)) :
    Matrix (n × E) (m × E) ℂ :=
  fun i j => M (i.1, ()) (j.1, ()) i.2 j.2

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq E] in
theorem flat_mul {n m l : Type} [Fintype m] (M : Matrix (n × Unit) (m × Unit) (Matrix E E ℂ))
    (N : Matrix (m × Unit) (l × Unit) (Matrix E E ℂ)) : flat (M * N) = flat M * flat N := by
  ext ⟨a, e⟩ ⟨b, e'⟩
  change (∑ c : m × Unit, M (a, ()) c * N c (b, ())) e e' =
    ∑ x : m × E, M (a, ()) (x.1, ()) e x.2 * N (x.1, ()) (b, ()) x.2 e'
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.univ_unit, sum_singleton]
  exact Finset.sum_congr rfl fun c _ => Matrix.mul_apply

theorem flat_ideal {n m : Type} (C : Matrix n m ℂ) :
    flat (ideal (R := Matrix E E ℂ) C) = onSystem E C := by
  ext i j
  simp only [flat, ideal, map_apply, kroneckerMap_apply, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_apply, smul_eq_mul]
  simp

theorem flat_symRound (U : ℕ → Matrix (Bits L × Unit) (Bits L × Unit) (Matrix E E ℂ))
    (D : Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) (Matrix E E ℂ))
    (r : Anc L → F2) :
    flat (symRound U D r) = periodRound (fun k => flat (U k)) (flat D) r := by
  simp only [symRound, periodRound, flat_mul, flat_ideal]

theorem flat_symMemory : ∀ {T : ℕ}
    (U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) (Matrix E E ℂ))
    (D : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit)
      (Matrix E E ℂ)) (rs : Fin (T + 1) → Anc L → F2),
    flat (symMemory U D rs) = periodMemory (fun t k => flat (U t k)) (fun t => flat (D t)) rs
  | 0, _, _, rs => by simp only [symMemory, periodMemory, flat_ideal]
  | _ + 1, U, D, rs => by
    rw [symMemory, periodMemory, flat_mul, flat_symMemory, flat_symRound]

/-- **The flattened symbolic circuit is `periodKraus`** for the flattened noise. -/
theorem flat_symKraus [NeZero L] {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) (Matrix E E ℂ))
    (D : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit)
      (Matrix E E ℂ)) (rs : Fin (T + 1) → Anc L → F2) :
    flat (symKraus M ℓ U D rs) =
      periodKraus M ℓ (fun t k => flat (U t k)) (fun t => flat (D t)) rs := by
  rw [symKraus, periodKraus, flat_mul, flat_ideal, flat_symMemory]

end LocalDecoder.Sweep.Circuit

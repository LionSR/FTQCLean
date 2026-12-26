/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Tableau.Logical

/-!
# Descriptions of outputs by tableau runs on the reference qubits

A certificate of factorization (`Tableau.factorCert_of_target`) needs a list of signed Pauli
operators fixing the Choi vector of the output of a fragment. When the output is the input `A`
followed by a matrix `M` on the logical qubits, `A M`, such a list is the tableau run of `M` on
the reference qubits: in the Choi picture a matrix acting on the columns of `A` acts by its
transpose on the reference qubits (`Tableau.vec_mul_right`), and the matrix of every operation at
outcome `0` is symmetric (`Op.transpose_locMat_zero`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.4 (the
Gottesman–Knill simulation); the transpose trick of the Choi–Jamiołkowski isomorphism.

## Main statements

* `FTQCLean.Tower.Tableau.vec_mul_right`: a matrix on the columns acts on the reference qubits.
* `FTQCLean.Tower.Op.transpose_locMat_zero`: the matrices of the operations at outcome `0` are
  symmetric.
* `FTQCLean.Tower.Tableau.fixes_run_ref`: the tableau run of operations on the reference qubits
  describes the input followed by the product of their matrices.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

open Noiseless

/-! ### Symmetric matrices of operations -/

theorem placeAt_transpose {V : Type} [Fintype V] [DecidableEq V] (v : V) (K : Matrix F2 F2 ℂ) :
    (ManyBody.placeAt (X := fun _ : V => F2) v K)ᵀ =
      ManyBody.placeAt (X := fun _ : V => F2) v Kᵀ := by
  ext σ τ
  rw [transpose_apply, ManyBody.placeAt_apply, ManyBody.placeAt_apply, transpose_apply]
  exact if_congr ⟨fun h u hu => (h u hu).symm, fun h u hu => (h u hu).symm⟩ rfl rfl

theorem transpose_qubit_hadamard : Qubit.hadamardᵀ = Qubit.hadamard := by
  ext a b
  simp [Qubit.hadamard, mul_comm]

theorem transpose_qubit_rot (θ : ℝ) : (Qubit.rot θ)ᵀ = Qubit.rot θ :=
  diagonal_transpose _

theorem transpose_cnot {V : Type} [Fintype V] [DecidableEq V] {c t : V} (h : c ≠ t) :
    (Clifford.cnot c t)ᵀ = Clifford.cnot c t := by
  have key : ∀ s s' : V → F2, s' = Function.update s t (s t + s c) →
      s = Function.update s' t (s' t + s' c) := by
    intro s s' hs
    subst hs
    funext u
    by_cases hu : u = t
    · subst hu
      simp only [Function.update_self, Function.update_of_ne h]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp [Function.update_of_ne hu]
  ext s' s
  simp only [transpose_apply, Clifford.cnot, of_apply]
  exact if_congr ⟨key s' s, key s s'⟩ rfl rfl

theorem transpose_toMatrix_Z {V : Type} [Fintype V] [DecidableEq V] (q : V) :
    (Pauli.toMatrix (Pauli.Z q))ᵀ = Pauli.toMatrix (Pauli.Z q) := by
  ext s t
  rw [transpose_apply, Pauli.toMatrix_Z_apply, Pauli.toMatrix_Z_apply]
  by_cases h : t = s
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem transpose_toMatrix_X {V : Type} [Fintype V] [DecidableEq V] (q : V) :
    (Pauli.toMatrix (Pauli.X q))ᵀ = Pauli.toMatrix (Pauli.X q) := by
  ext s t
  rw [transpose_apply, Pauli.toMatrix_X_apply, Pauli.toMatrix_X_apply]
  have key : ∀ a b : V → F2, a = b + Pi.single q 1 → b = a + Pi.single q 1 := by
    intro a b h
    subst h
    funext i
    simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact if_congr ⟨key t s, key s t⟩ rfl rfl

/-- The measurement of `Z` with outcome `0` is the projection onto `|0⟩`. -/
theorem measProj_Z_zero {V : Type} [Fintype V] [DecidableEq V] (q : V) :
    Pauli.measProj (Pauli.Z q) 0 = ManyBody.placeAt (X := fun _ : V => F2) q freshProj := by
  ext s t
  rw [Pauli.measProj, Pauli.signed_zero, Matrix.smul_apply, Matrix.add_apply,
    Pauli.toMatrix_Z_apply, ManyBody.placeAt_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left fun _ _ => rfl]
    rcases F2.eq_zero_or_eq_one (s q) with h0 | h1
    · simp [h0, freshProj]
      norm_num
    · simp [h1, freshProj, Tableau.F2.val_one']
  · rw [ite_eq_right h, ite_eq_right h, zero_add, smul_zero]
    by_cases h' : ∀ u, u ≠ q → s u = t u
    · rw [ite_eq_left h']
      have hq : s q ≠ t q := fun e => h (funext fun u => if hu : u = q then hu ▸ e else h' u hu)
      simp only [freshProj]
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact hq (h1.trans h2.symm)
    · rw [ite_eq_right h']

/-- Right multiplication by the projection onto `|0⟩` at one qubit keeps the entry at
`(0, 0)`. -/
theorem mul_placeAt_freshProj_zero {V : Type} [Fintype V] [DecidableEq V] (j : V)
    (M : Matrix (V → F2) (V → F2) ℂ) :
    (M * ManyBody.placeAt (X := fun _ : V => F2) j freshProj) 0 0 = M 0 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [ManyBody.placeAt_apply, ite_eq_left (fun _ _ => rfl)]
    simp [freshProj]
  · intro x _ hx
    rw [ManyBody.placeAt_apply]
    split_ifs with h
    · have hj : x j ≠ 0 := by
        intro h0
        apply hx
        funext u
        by_cases hu : u = j
        · rw [hu, h0]; rfl
        · exact h u hu
      simp [freshProj, hj]
    · simp
  · simp

namespace Op

variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem onSite_eq_placeAt (j : Q) (K : Matrix F2 F2 ℂ) :
    Qubit.onSite j K = ManyBody.placeAt (X := fun _ : Q => F2) j K := by
  ext σ τ
  rw [Qubit.onSite_apply, ManyBody.placeAt_apply]

/-- **The matrix of an operation at outcome `0` is symmetric.** -/
theorem transpose_locMat_zero (o : Op Q) : (o.locMat 0)ᵀ = o.locMat 0 := by
  rcases o with ⟨k, q⟩
  cases k <;>
    simp only [locMat, instrMat, instr, ↓reduceIte, CliffordGate.toMatrix, map_one,
      transpose_one, Clifford.hadamard, Clifford.phaseGate, Clifford.rot, onSite_eq_placeAt,
      placeAt_transpose, transpose_qubit_hadamard, transpose_qubit_rot]
  · exact transpose_cnot (qubit_zero_ne_one q)
  · rw [Pauli.measProj, Pauli.signed_zero, transpose_smul, transpose_add, transpose_one,
      transpose_toMatrix_Z]
  · rw [Pauli.measProj, Pauli.signed_zero, transpose_smul, transpose_add, transpose_one,
      transpose_toMatrix_X]

end Op

namespace Tableau

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

/-! ### Matrices on the reference qubits -/

/-- **A matrix on the columns acts by its transpose on the reference qubits.** -/
theorem vec_mul_right (A : Matrix (Q → F2) (R → F2) ℂ) (M : Matrix (R → F2) (R → F2) ℂ) :
    vec (A * M) = ManyBody.placeAlong (X := fun _ : Q ⊕ R => F2) Function.Embedding.inr Mᵀ *ᵥ
      vec A := by
  funext z
  simp only [vec, Matrix.mul_apply, mulVec, dotProduct, ManyBody.placeAlong_apply, transpose_apply]
  rw [← (Equiv.sumArrowEquivProdArrow Q R F2).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun q => z (.inl q))]
  · refine sum_congr rfl fun x _ => ?_
    rw [ite_eq_left, mul_comm]
    · rfl
    · rintro (v | v) hv
      · rfl
      · exact absurd rfl (hv v)
  · intro y _ hy
    refine sum_eq_zero fun x _ => ?_
    rw [ite_eq_right, zero_mul]
    intro h
    apply hy
    funext q
    exact (h (.inl q) fun u => Sum.inr_ne_inl).symm
  · simp

/-- The sign bits of the positions below `n` agree with all sign bits at a record vanishing from
`n` on. -/
theorem sgnBit_filter_lt (r : List ℕ) (n : ℕ) (τ : ℕ → F2) (hτ : ∀ m, n ≤ m → τ m = 0) :
    sgnBit (r.filter (· < n)) τ = sgnBit r τ := by
  induction r with
  | nil => rfl
  | cons m r ih =>
    by_cases hm : m < n
    · rw [List.filter_cons_of_pos (by simpa using hm), sgnBit, sgnBit, List.map_cons,
        List.map_cons, List.sum_cons, List.sum_cons]
      exact congrArg (τ m + ·) ih
    · rw [List.filter_cons_of_neg (by simpa using hm), ih, sgnBit, sgnBit, List.map_cons,
        List.sum_cons, hτ m (by omega), zero_add]

/-- **Operations on the reference qubits**: the tableau run of operations `os` placed on the
reference qubits, from the position `n`, describes the input `A` followed by the product of the
matrices of the operations at outcome `0`, at a record vanishing from `n` on. -/
theorem fixes_run_ref (os : List (Op R)) (n : ℕ) (τ : ℕ → F2) (hτ : ∀ m, n ≤ m → τ m = 0)
    (S : List (SPauli (Q ⊕ R))) (A : Matrix (Q → F2) (R → F2) ℂ)
    (hS : ∀ e ∈ S, e.Fixes τ (vec A)) :
    ∀ e ∈ run (os.map fun o => (o.map Function.Embedding.inr).instr) n S,
      e.Fixes τ (vec (A * (os.map (·.locMat 0)).prod)) := by
  induction os generalizing n S A with
  | nil => simpa using hS
  | cons o os ih =>
    simp only [List.map_cons, run, List.prod_cons]
    rw [← Matrix.mul_assoc]
    refine ih (n + 1) (fun m hm => hτ m (by omega)) _ _ fun e he => ?_
    have h := stepI_sound _ (hermInstr_op (o.map Function.Embedding.inr)) n τ S _ hS e he
    rwa [hτ n le_rfl, show instrMat (o.map Function.Embedding.inr).instr 0 =
      (o.map Function.Embedding.inr).locMat 0 from rfl, Op.locMat_map,
      ← o.transpose_locMat_zero, ← vec_mul_right] at h

end Tableau

end FTQCLean.Tower

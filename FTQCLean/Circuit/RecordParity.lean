/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.PauliPull

/-!
# Fourier components of a recorded Pauli measurement circuit

A linear Pauli frame changes the sign of a tested Pauli by the parity
of some of the recorded bits. Keep that signed component of the channel.
At a measurement its contribution to the observable is a power of the
measured Pauli, followed by ordinary unconditional measurement.
-/

open Finset Matrix Pauli FTQCLean.Semantics

namespace FlatCircuit

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ]

local notation "D" => Symp δ F2
local notation "H" => Matrix (A → F2) (A → F2) ℂ

/-- Linear response to a list of measurement bits in time order. -/
def response : (ℕ → D) → List F2 → D
  | _, [] => 0
  | h, b :: r => b • h 0 + response (fun i => h (i + 1)) r

omit [Fintype δ] in
theorem response_append (h : ℕ → D) (r s : List F2) :
    response h (r ++ s) = response h r + response (fun i => h (i + r.length)) s := by
  induction r generalizing h with
  | nil => simp [response]
  | cons b r ih =>
    simp only [List.cons_append, response, ih, add_assoc, List.length_cons]

omit [Fintype A] [DecidableEq A] in
theorem split_word (m n : FlatCircuit A) (r : Fin m.numMeas → F2)
    (s : Fin n.numMeas → F2) :
    List.ofFn ((splitRecord m n).symm (r, s)) = List.ofFn r ++ List.ofFn s := by
  rw [← List.ofFn_fin_append]
  exact (List.ofFn_congr (numMeas_append m n).symm (Fin.append r s)).symm

/-- The signed adjoint obtained by weighting each recorded word with
its commutation sign against a tested Pauli label. -/
noncomputable def parityPull (m : FlatCircuit A) (h : ℕ → D) (v : D) : H →ₗ[ℂ] H where
  toFun X := ∑ r, (-1 : ℂ) ^ (Symp.form (response h (List.ofFn r)) v).val •
    ((m.branchOp r)ᴴ * X * m.branchOp r)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, sum_add_distrib]
  map_smul' r X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm _ r, RingHom.id_apply, Finset.smul_sum]

theorem parityPull_apply (m : FlatCircuit A) (h : ℕ → D) (v : D) (X : H) :
    m.parityPull h v X = ∑ r, (-1 : ℂ) ^ (Symp.form (response h (List.ofFn r)) v).val •
      ((m.branchOp r)ᴴ * X * m.branchOp r) := rfl

theorem parityPull_unrecorded {m : FlatCircuit A} (hm : m.numMeas = 0)
    (h : ℕ → D) (v : D) (X : H) : m.parityPull h v X = m.pull X := by
  rw [parityPull_apply, pull_apply]
  refine sum_congr rfl fun r _ => ?_
  have hr : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, hm])
  simp [hr, response]

theorem parityPull_append (m n : FlatCircuit A) (h : ℕ → D) (v : D) (X : H) :
    parityPull (m ++ n) h v X =
      m.parityPull h v (n.parityPull (fun i => h (i + m.numMeas)) v X) := by
  rw [parityPull_apply, ← (splitRecord m n).symm.sum_comp, Fintype.sum_prod_type,
    parityPull_apply m, parityPull_apply n]
  simp only [branchOp_splitRecord_symm, split_word, response_append, List.length_ofFn, map_add,
    LinearMap.add_apply, F2.neg_one_pow_val_add, conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

theorem parityPull_mpp {P : Pauli A} (hp : P.IsHermitian) (h : ℕ → D) (v : D) (X : H) :
    parityPull [.mpp P] h v X =
      pull [.mpp P] (toMatrix (P ^ (Symp.form (h 0) v).val) * X) := by
  rw [parityPull_apply, pull_apply]
  refine sum_congr rfl fun r _ => ?_
  let s : Fin 1 → F2 := r
  have hr : List.ofFn r = [s 0] := by
    change List.ofFn s = _
    rw [List.ofFn_succ, List.ofFn_zero]
  rw [hr]
  change (-1 : ℂ) ^ (Symp.form (response h [s 0]) v).val •
      ((1 * measProj P (s 0))ᴴ * X * (1 * measProj P (s 0))) =
    (1 * measProj P (s 0))ᴴ * _ * (1 * measProj P (s 0))
  simp only [response, add_zero, map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.one_mul,
    (measProj_isHermitian hp _).eq]
  rcases F2.eq_zero_or_eq_one (Symp.form (h 0) v) with h₀ | h₁
  · simp [h₀]
  rw [h₁, mul_one, ZMod.val_one, pow_one, ← Matrix.mul_assoc, measProj_mul_toMatrix_self hp,
    Matrix.smul_mul, Matrix.smul_mul]

end FlatCircuit

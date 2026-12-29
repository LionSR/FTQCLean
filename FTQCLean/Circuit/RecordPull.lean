/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.PauliSpace

/-!
# Adjoint observables chosen by an arbitrary classical decoder

Each recorded word may select a different terminal observable.
The label bound is uniform over these choices.
-/

open Matrix Finset

namespace FlatCircuit

variable {A : Type} [Fintype A] [DecidableEq A]

local notation "Mat" => Matrix (A → F2) (A → F2) ℂ

/-- Adjoint with a separate observable for every measurement record. -/
noncomputable def recordPull (m : FlatCircuit A) (Z : List F2 → Mat) : Mat :=
  ∑ r, (m.branchOp r)ᴴ * Z (List.ofFn r) * m.branchOp r

theorem recordPull_unrecorded {m : FlatCircuit A} (hm : m.numMeas = 0) (Z : List F2 → Mat) :
    recordPull m Z = pull m (Z []) := by
  rw [recordPull, pull_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [List.eq_nil_of_length_eq_zero (show (List.ofFn r).length = 0 by rw [List.length_ofFn, hm])]

theorem recordPull_nil (Z : List F2 → Mat) : recordPull [] Z = Z [] := by
  rw [recordPull_unrecorded rfl, pull_nil]

theorem recordPull_append (m n : FlatCircuit A) (Z : List F2 → Mat) :
    recordPull (m ++ n) Z =
      recordPull m (fun w => recordPull n (fun u => Z (w ++ u))) := by
  rw [recordPull, ← (splitRecord m n).symm.sum_comp, Fintype.sum_prod_type]
  simp only [recordPull, branchOp_splitRecord_symm, split_word, conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

theorem recordPull_span {m : FlatCircuit A} (hm : m.MeasHermitian)
    {V : Set (Symp A F2)} {Z : List F2 → Mat}
    (hz : ∀ w, Z w ∈ pauliSpan V) :
    recordPull m Z ∈ pauliSpan (m.sources V) :=
  Submodule.sum_mem _ fun r _ => branch_span hm r (hz _)

theorem recordPull_labels {m : FlatCircuit A} (hm : m.MeasHermitian)
    {V : Submodule F2 (Symp A F2)} {Z : List F2 → Mat}
    (hz : ∀ w, Z w ∈ pauliSpace V) :
    recordPull m Z ∈ pauliSpace (m.labelsBack V) :=
  Submodule.sum_mem _ fun r _ => branch_labels hm r (hz _)

end FlatCircuit

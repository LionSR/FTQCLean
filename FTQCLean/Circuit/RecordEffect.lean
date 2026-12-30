/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordPull

/-!
# Probability of an exact public record

A word of the wrong length has zero mass. Extending a circuit and
summing over all newly observed bits preserves every prefix mass.
-/

open Matrix Finset
open scoped ComplexOrder

namespace FlatCircuit

variable {A : Type} [Fintype A] [DecidableEq A]

/-- POVM effect for an exact record, including the case of an impossible word. -/
noncomputable def recordEffect (m : FlatCircuit A) (s : List F2) :
    Matrix (A → F2) (A → F2) ℂ :=
  m.recordPull fun w => if w = s then 1 else 0

theorem recordEffect_eq (m : FlatCircuit A) (s : List F2) :
    m.recordEffect s = ∑ r with List.ofFn r = s, (m.branchOp r)ᴴ * m.branchOp r := by
  rw [recordEffect, recordPull, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  split <;> simp

theorem recordEffect_pos (m : FlatCircuit A) (s : List F2) :
    (m.recordEffect s).PosSemidef := by
  rw [recordEffect_eq]
  exact posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

/-- Marginalization at any circuit boundary. Only the suffix needs
a trace-preserving measurement instrument. -/
theorem sum_recordEffect_append (m : FlatCircuit A) {n : FlatCircuit A}
    (hn : n.MeasHermitian) (s : List F2) :
    ∑ a : Fin n.numMeas → F2, (m ++ n).recordEffect (s ++ List.ofFn a) =
      m.recordEffect s := by
  have hi (r : List F2) (t a : Fin n.numMeas → F2) :
      r ++ List.ofFn t = s ++ List.ofFn a ↔ r = s ∧ t = a := by
    constructor
    · intro h
      have ht := List.append_inj_right' h (by simp)
      exact ⟨List.append_cancel_right (h.trans (by rw [ht])), List.ofFn_injective ht⟩
    rintro ⟨rfl, rfl⟩
    rfl
  simp only [recordEffect, recordPull_append]
  simp only [recordPull, hi]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_comm]
  by_cases hr : List.ofFn r = s
  · have he := pull_one hn
    rw [pull_apply] at he
    simpa [hr] using congrArg (fun X => (m.branchOp r)ᴴ * X * m.branchOp r) he
  simp [hr]

end FlatCircuit

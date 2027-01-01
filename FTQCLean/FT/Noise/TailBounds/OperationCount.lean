/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.TimedDepolarizing

/-!
# Operation counts and the probability of any circuit fault

Count physical operations, including idles, without multiplying by
the size of the Pauli alphabet. These elementary bounds also cover
circuits with a single data qubit and no checks.
-/

open Finset

namespace TimedCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : TimedCircuit ι)

/-- Each operation acts on at least one qubit and the supports in a
given step are disjoint. -/
theorem card_ops_le (n : ℕ) : (C.ops n).card ≤ Fintype.card ι := by
  have hex (op : TimedOp ι) : op.support.Nonempty := by
    cases op <;> simp [TimedOp.support]
  let select (op : TimedOp ι) := (hex op).choose
  refine le_trans (card_le_card_of_injOn select (t := univ) (fun _ _ => mem_univ _) ?_)
    (card_univ.le)
  intro op hop op' hop' he
  by_contra hne
  exact disjoint_left.mp (C.disjoint n op hop op' hop' hne)
    ((hex op).choose_spec) (show select op ∈ op'.support by rw [he]; exact (hex op').choose_spec)

/-- The sum of mechanism rates is the sum of the operation strengths. -/
theorem sum_faultRate (p : ℕ → ℝ) :
    ∑ μ, C.faultRate p μ = ∑ n : Fin C.N, (C.ops n).card * p n := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [faultRate,← ite_sum_zero,← mul_sum,TimedOp.sum_errorProb,mul_one,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

/-- A union bound in terms of the space-time volume of the circuit. -/
theorem prob_nonempty_le {p : ℕ → ℝ} {P : ℝ} (hp : ∀ n, 0 ≤ p n)
    (hu : ∀ n, p n ≤ P) (hP : P ≤ 1) :
    ∑ Φ with Φ.Nonempty, C.depolWeight p Φ ≤ C.N * Fintype.card ι * P := by
  refine (C.isLocalStochastic_depolWeight hp (fun n => (hu n).trans hP)).sum_nonempty_le.trans ?_
  rw [C.sum_faultRate]
  have hP0 := (hp 0).trans (hu 0)
  calc
    _ ≤ ∑ _n : Fin C.N, (Fintype.card ι : ℝ) * P := by
      refine sum_le_sum fun n _ => mul_le_mul ?_ (hu n) (hp n) (by positivity)
      exact_mod_cast C.card_ops_le n
    _ = _ := by simp [mul_assoc]

end TimedCircuit

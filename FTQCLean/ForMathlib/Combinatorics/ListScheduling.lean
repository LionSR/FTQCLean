/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Graham's list scheduling

Jobs with processing times `p₁, …, p_N ≥ 0` arrive in order and are scheduled on `m` identical
machines (indexed by a finite type `ι`, `m = card ι`). **List scheduling** puts each job on a
currently least-loaded machine.

* `ListScheduling.greedy_le`: if `∑ p ≤ m T` and every `p ≤ T`, then every final machine load is
  at most `(2 - 1/m) T`.
* `ListScheduling.graham`: list scheduling is a `(2 - 1/m)`-approximation for makespan: for every
  assignment `σ` of the jobs to machines with all loads `≤ T`, the greedy loads are `≤ (2 - 1/m) T`.

Everything is stated multiplied through by `m`.

## References

* R. L. Graham, *Bounds for certain multiprocessing anomalies*, Bell Syst. Tech. J. 45 (1966).
-/

open Finset

namespace ListScheduling

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- A least-loaded machine. -/
noncomputable def argmin (L : ι → ℝ) : ι := (Finite.exists_min L).choose

omit [DecidableEq ι] in
lemma argmin_le (L : ι → ℝ) (i : ι) : L (argmin L) ≤ L i :=
  (Finite.exists_min L).choose_spec i

/-- Put a job of length `p` on a least-loaded machine. -/
noncomputable def step (L : ι → ℝ) (p : ℝ) : ι → ℝ :=
  Function.update L (argmin L) (L (argmin L) + p)

/-- The loads produced by list scheduling `ps` starting from loads `L`. -/
noncomputable def run (L : ι → ℝ) (ps : List ℝ) : ι → ℝ := ps.foldl step L

/-- The loads produced by list scheduling `ps` on empty machines. -/
noncomputable def greedy (ps : List ℝ) : ι → ℝ := run 0 ps

lemma sum_step (L : ι → ℝ) (p : ℝ) : ∑ i, step L p i = ∑ i, L i + p := by
  unfold step
  rw [sum_update_of_mem (mem_univ _), ← add_sum_erase univ L (mem_univ (argmin L)),
    sdiff_singleton_eq_erase]
  ring

lemma sum_run (L : ι → ℝ) (ps : List ℝ) : ∑ i, run L ps i = ∑ i, L i + ps.sum := by
  induction ps generalizing L with
  | nil => simp [run]
  | cons p ps ih =>
    change ∑ i, run (step L p) ps i = _
    rw [ih, sum_step, List.sum_cons]
    ring

/-- The invariant `m L i ≤ ∑ L + (m - 1) M` for all machines `i`. -/
def Inv (M : ℝ) (L : ι → ℝ) : Prop :=
  ∀ i, (Fintype.card ι : ℝ) * L i ≤ ∑ j, L j + ((Fintype.card ι : ℝ) - 1) * M

omit [DecidableEq ι] in
lemma card_mul_argmin_le (L : ι → ℝ) : (Fintype.card ι : ℝ) * L (argmin L) ≤ ∑ j, L j := by
  have := card_nsmul_le_sum univ L (L (argmin L)) fun i _ => argmin_le L i
  rwa [nsmul_eq_mul, card_univ] at this

omit [DecidableEq ι] in
lemma one_le_card : (1 : ℝ) ≤ Fintype.card ι := by
  exact_mod_cast Fintype.card_pos

lemma inv_step {M : ℝ} {L : ι → ℝ} (hL : Inv M L) {p : ℝ} (hp0 : 0 ≤ p) (hpM : p ≤ M) :
    Inv M (step L p) := by
  intro i
  rw [sum_step]
  have h1 := one_le_card (ι := ι)
  have hk := card_mul_argmin_le L
  by_cases hi : i = argmin L
  · subst hi
    rw [step, Function.update_self]
    nlinarith
  · rw [step, Function.update_of_ne hi]
    have := hL i
    linarith

lemma inv_run {M : ℝ} (ps : List ℝ) (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ M) {L : ι → ℝ}
    (hL : Inv M L) : Inv M (run L ps) := by
  induction ps generalizing L with
  | nil => exact hL
  | cons p ps ih =>
    change Inv M (run (step L p) ps)
    have hp := hps p List.mem_cons_self
    exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) (inv_step hL hp.1 hp.2)

/-- **Graham's bound.** If `∑ p ≤ m T` and every job has `p ≤ T`, every list-scheduling load is
at most `(2 - 1/m) T`, i.e. `m L i ≤ (2m - 1) T`. -/
theorem greedy_le (ps : List ℝ) {T : ℝ} (hT : 0 ≤ T) (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ T)
    (hsum : ps.sum ≤ Fintype.card ι * T) (i : ι) :
    (Fintype.card ι : ℝ) * greedy ps i ≤ (2 * Fintype.card ι - 1) * T := by
  have h0 : Inv T (0 : ι → ℝ) := fun j => by
    have := one_le_card (ι := ι)
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
    nlinarith
  have := inv_run ps hps h0 i
  unfold greedy
  rw [sum_run] at this
  simp only [Pi.zero_apply, sum_const_zero, zero_add] at this
  linarith

/-- **List scheduling is a `(2 - 1/m)`-approximation.** For jobs `p : Fin N → ℝ` (nonnegative) and
any assignment `σ` of jobs to machines with every machine load at most `T` (e.g. an optimal
schedule, `T = OPT`), the loads of list scheduling (in the order `p 0, p 1, …`) satisfy
`m L i ≤ (2m - 1) T`. -/
theorem graham {N : ℕ} (p : Fin N → ℝ) (hp : ∀ j, 0 ≤ p j) (σ : Fin N → ι) {T : ℝ}
    (hσ : ∀ k, ∑ j ∈ univ.filter (fun j => σ j = k), p j ≤ T) (i : ι) :
    (Fintype.card ι : ℝ) * greedy (List.ofFn p) i ≤ (2 * Fintype.card ι - 1) * T := by
  have hT : 0 ≤ T := by
    obtain ⟨k⟩ := ‹Nonempty ι›
    exact le_trans (sum_nonneg fun j _ => hp j) (hσ k)
  refine greedy_le _ hT (fun q hq => ?_) ?_ i
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    refine ⟨hp j, le_trans ?_ (hσ (σ j))⟩
    exact single_le_sum (f := p) (fun j _ => hp j) (by simp)
  · rw [Fin.sum_ofFn, ← sum_fiberwise univ σ p]
    have := sum_le_sum fun k (_ : k ∈ (univ : Finset ι)) => hσ k
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    exact this

end ListScheduling

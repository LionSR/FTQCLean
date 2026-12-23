/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Wald's identity

Let `ω = (ω_0, …, ω_{N-1})` be i.i.d. with law `q` on a finite set (product weight `P`), let
`g` be a reward and `τ ≤ N` a **stopping time**: whether step `i` is taken (`i < τ`) depends
only on `ω_0, …, ω_{i-1}` (`IsStoppingTime`).

* `expect_mul_coord`: if `h` ignores coordinate `i` then `E[h · g(ω_i)] = E[h] E[g]`, via the
  splitting `(ι → α) ≃ α × ({j // j ≠ i} → α)`.
* `wald` (**Wald's identity**): `E[∑_{i < τ} g(ω_i)] = E[g] · E[τ]`.

Each event `{i < τ}` is independent of `ω_i`, so
`E[S_τ] = ∑_i E[1{i < τ} g(ω_i)] = E[g] ∑_i P(i < τ) = E[g] E[τ]`.

## References

* A. Wald, *On cumulative sums of random variables*, Ann. Math. Statist. 15 (1944).
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Thm. 4.8.6.
-/

open Finset

namespace WaldIdentity

section Indep

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The product weight `P(ω) = ∏_j q(ω_j)` of an i.i.d. sequence with law `q`. -/
def P (q : α → ℝ) (ω : ι → α) : ℝ := ∏ j, q (ω j)

omit [Fintype α] in
theorem P_split (q : α → ℝ) (i : ι) (a : α) (r : {j // j ≠ i} → α) :
    P q ((Equiv.funSplitAt i α).symm (a, r)) = q a * ∏ j : {j // j ≠ i}, q (r j) := by
  rw [P, ← Fintype.prod_subtype_mul_prod_subtype (fun j => j ≠ i), mul_comm]
  congr 1
  · rw [Fintype.prod_eq_single ⟨i, not_not.2 rfl⟩]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · intro x hx; exact absurd (Subtype.ext (not_not.1 x.property)) hx
  · refine Fintype.prod_congr _ _ fun j => ?_
    simp [Equiv.funSplitAt, Equiv.piSplitAt, j.property]

/-- **Independence of a coordinate**: if `h` does not look at coordinate `i` then
`E[h · g(ω_i)] = E[h] · E[g]`. -/
theorem expect_mul_coord (q : α → ℝ) (hq : ∑ a, q a = 1) (i : ι) (h : (ι → α) → ℝ)
    (hh : ∀ ω ω', (∀ j, j ≠ i → ω j = ω' j) → h ω = h ω') (g : α → ℝ) :
    ∑ ω, P q ω * (h ω * g (ω i)) = (∑ ω, P q ω * h ω) * ∑ a, q a * g a := by
  have hne : Nonempty α := by
    by_contra hα
    rw [not_nonempty_iff] at hα
    simp at hq
  obtain ⟨a₀⟩ := hne
  set h' : ({j // j ≠ i} → α) → ℝ := fun r => h ((Equiv.funSplitAt i α).symm (a₀, r))
  have hh' : ∀ a r, h ((Equiv.funSplitAt i α).symm (a, r)) = h' r := fun a r =>
    hh _ _ fun j hj => by simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have he : ∀ a r, (Equiv.funSplitAt i α).symm (a, r) i = a := fun a r => by
    simp [Equiv.funSplitAt, Equiv.piSplitAt]
  rw [← (Equiv.funSplitAt i α).symm.sum_comp, ← (Equiv.funSplitAt i α).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [P_split, hh', he]
  have l : ∀ a, ∑ r : {j // j ≠ i} → α, q a * (∏ j : {j // j ≠ i}, q (r j)) * (h' r * g a) =
      q a * g a * ∑ r : {j // j ≠ i} → α, (∏ j : {j // j ≠ i}, q (r j)) * h' r := fun a => by
    rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
  have r' : ∀ a, ∑ r : {j // j ≠ i} → α, q a * (∏ j : {j // j ≠ i}, q (r j)) * h' r =
      q a * ∑ r : {j // j ≠ i} → α, (∏ j : {j // j ≠ i}, q (r j)) * h' r := fun a => by
    rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
  simp only [l, r', ← sum_mul, hq, one_mul]
  rw [mul_comm]

end Indep

section Wald

variable {N : ℕ} {α : Type*} [Fintype α]

/-- `τ` is a stopping time (with values in `[0, N]`): whether step `i` is taken, `i < τ`, is
decided by the first `i` observations. -/
def IsStoppingTime (τ : (Fin N → α) → ℕ) : Prop :=
  ∀ i : Fin N, ∀ ω ω', (∀ j : Fin N, j < i → ω j = ω' j) → ((i : ℕ) < τ ω ↔ (i : ℕ) < τ ω')

/-- The stopped sum `S_τ = ∑_{i < τ} g(ω_i)`. -/
def stoppedSum (g : α → ℝ) (τ : (Fin N → α) → ℕ) (ω : Fin N → α) : ℝ :=
  ∑ i : Fin N, if (i : ℕ) < τ ω then g (ω i) else 0

theorem card_lt (t : ℕ) (ht : t ≤ N) : #(univ.filter fun i : Fin N => (i : ℕ) < t) = t := by
  rcases Nat.lt_or_ge t N with h | h
  · have : (univ.filter fun i : Fin N => (i : ℕ) < t) = Iio ⟨t, h⟩ := by
      ext i; simp [Fin.lt_def]
    rw [this, Fin.card_Iio]
  · have : t = N := by omega
    subst this; simp [Fin.is_lt]

/-- **Wald's identity**: for an i.i.d. sequence with law `q` and a bounded stopping time `τ`,
`E[S_τ] = E[g] · E[τ]`. -/
theorem wald (q : α → ℝ) (hq : ∑ a, q a = 1) (g : α → ℝ) (τ : (Fin N → α) → ℕ)
    (hτ : IsStoppingTime τ) (hN : ∀ ω, τ ω ≤ N) :
    ∑ ω, P q ω * stoppedSum g τ ω = (∑ a, q a * g a) * ∑ ω, P q ω * τ ω := by
  have step : ∀ i : Fin N, ∑ ω, P q ω * (if (i : ℕ) < τ ω then g (ω i) else 0) =
      (∑ ω, P q ω * (if (i : ℕ) < τ ω then (1 : ℝ) else 0)) * ∑ a, q a * g a := by
    intro i
    rw [← expect_mul_coord q hq i (fun ω => if (i : ℕ) < τ ω then (1 : ℝ) else 0) ?_ g]
    · refine sum_congr rfl fun ω _ => ?_
      split_ifs <;> ring
    · intro ω ω' hω
      have := hτ i ω ω' fun j hj => hω j (ne_of_lt hj)
      by_cases h1 : (i : ℕ) < τ ω
      · rw [ite_eq_left h1, ite_eq_left (this.1 h1)]
      · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (this.2 h2)]
  have hτsum : ∀ ω, (τ ω : ℝ) = ∑ i : Fin N, if (i : ℕ) < τ ω then (1 : ℝ) else 0 := fun ω => by
    rw [sum_boole, card_lt _ (hN ω)]
  simp only [stoppedSum, mul_sum]
  rw [sum_comm, sum_congr rfl fun i _ => step i, ← sum_mul, mul_comm]
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [hτsum, mul_sum]

end Wald

end WaldIdentity

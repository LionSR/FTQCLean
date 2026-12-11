/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-!
# Aumann's agreement theorem: one cannot agree to disagree

A finite state space `Ω` carries a common prior `μ > 0`. Agent `k`'s information is a partition
of `Ω`, given by the cell map `cell k : Ω → Finset Ω` (`ω ∈ cell k ω`, and `ω' ∈ cell k ω`
iff the cells coincide). Agent `k`'s posterior of an event `E` at `ω` is
`q k ω = μ(E ∩ cell k ω) / μ(cell k ω)`.

An event `M` is **common knowledge** at `ω ∈ M` if it is a union of cells of every agent (it is
*self-evident*: `cell k ω' ⊆ M` for `ω' ∈ M`); the finest such event is the cell of the meet
of the partitions.

`Agreement.aumann` (Aumann 1976): **if the agents' posteriors are common knowledge — constant,
equal to `a k`, on a self-evident event `M` — then they coincide**: both equal
`μ(E ∩ M) / μ(M)`. Indeed `M` is a disjoint union of cells of agent `k`, on each of which `E`
has conditional probability `a k` (`Agreement.posterior_eq_of_selfEvident`).

## References

* R. J. Aumann, *Agreeing to disagree*, Ann. Statist. 4 (1976).
-/

open Finset

namespace Agreement

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A partition of `Ω`, given by the cell of each state. -/
structure Partition (Ω : Type*) [DecidableEq Ω] where
  cell : Ω → Finset Ω
  mem_cell : ∀ ω, ω ∈ cell ω
  cell_eq : ∀ ω ω', ω' ∈ cell ω → cell ω' = cell ω

/-- The prior measure of a set. -/
def μs (μ : Ω → ℝ) (A : Finset Ω) : ℝ := ∑ ω ∈ A, μ ω

/-- The posterior probability of `E` at `ω` given the partition `P`. -/
noncomputable def post (μ : Ω → ℝ) (P : Partition Ω) (E : Finset Ω) (ω : Ω) : ℝ :=
  μs μ (E ∩ P.cell ω) / μs μ (P.cell ω)

/-- `M` is self-evident for `P`: a union of cells. -/
def SelfEvident (P : Partition Ω) (M : Finset Ω) : Prop := ∀ ω ∈ M, P.cell ω ⊆ M

omit [Fintype Ω] in
/-- **The key identity.** If the posterior of `E` is constantly `a` on a self-evident `M`, then
`μ(E ∩ M) = a μ(M)`. -/
theorem posterior_eq_of_selfEvident {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (P : Partition Ω)
    (E M : Finset Ω) (hM : SelfEvident P M) {a : ℝ} (ha : ∀ ω ∈ M, post μ P E ω = a) :
    μs μ (E ∩ M) = a * μs μ M := by
  -- weight each state by `1 / μ(cell)`: summing `μ ω / μ(cell ω)` over a cell gives `1`
  have hpos : ∀ ω, 0 < μs μ (P.cell ω) := fun ω =>
    sum_pos (fun ω' _ => hμ ω') ⟨ω, P.mem_cell ω⟩
  have key : ∀ f : Ω → ℝ, ∑ ω ∈ M, f ω =
      ∑ ω ∈ M, (μ ω / μs μ (P.cell ω)) * ∑ ω' ∈ P.cell ω, f ω' := by
    intro f
    -- double counting over pairs `(ω, ω')` in the same cell inside `M`
    have h1 : ∑ ω ∈ M, (μ ω / μs μ (P.cell ω)) * ∑ ω' ∈ P.cell ω, f ω' =
        ∑ ω ∈ M, ∑ ω' ∈ M, if ω' ∈ P.cell ω then μ ω / μs μ (P.cell ω) * f ω' else 0 := by
      refine sum_congr rfl fun ω hω => ?_
      rw [mul_sum, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext ω'
      simp only [mem_filter]
      exact ⟨fun h => ⟨hM ω hω h, h⟩, fun h => h.2⟩
    rw [h1, sum_comm]
    refine sum_congr rfl fun ω' hω' => ?_
    -- for fixed `ω'`, the `ω` in its cell contribute `μ(cell)/μ(cell) = 1`
    have h2 : ∀ ω ∈ M, (if ω' ∈ P.cell ω then μ ω / μs μ (P.cell ω) * f ω' else 0) =
        if ω ∈ P.cell ω' then μ ω / μs μ (P.cell ω') * f ω' else 0 := by
      intro ω _
      by_cases h : ω' ∈ P.cell ω
      · have hc := P.cell_eq ω ω' h
        have : ω ∈ P.cell ω' := hc ▸ P.mem_cell ω
        simp [h, hc, P.mem_cell ω]
      · have : ω ∉ P.cell ω' := fun h' => h (P.cell_eq ω' ω h' ▸ P.mem_cell ω')
        simp [h, this]
    rw [sum_congr rfl h2, ← sum_filter]
    have hsub : M.filter (· ∈ P.cell ω') = P.cell ω' := by
      ext ω; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hM ω' hω' h, h⟩⟩
    rw [hsub, ← sum_mul, ← sum_div]
    rw [show ∑ ω ∈ P.cell ω', μ ω = μs μ (P.cell ω') from rfl, div_self (hpos ω').ne', one_mul]
  -- apply to `μ · 1_E` and to `μ`
  have hE := key fun ω => if ω ∈ E then μ ω else 0
  have hO := key μ
  have e1 : ∑ ω ∈ M, (if ω ∈ E then μ ω else 0) = μs μ (E ∩ M) := by
    rw [← sum_filter]; unfold μs; congr 1; ext; simp [and_comm]
  have e2 : ∀ ω ∈ M, (μ ω / μs μ (P.cell ω)) * ∑ ω' ∈ P.cell ω, (if ω' ∈ E then μ ω' else 0) =
      a * ((μ ω / μs μ (P.cell ω)) * ∑ ω' ∈ P.cell ω, μ ω') := by
    intro ω hω
    have hq := ha ω hω
    have : ∑ ω' ∈ P.cell ω, (if ω' ∈ E then μ ω' else 0) = μs μ (E ∩ P.cell ω) := by
      rw [← sum_filter]; unfold μs; congr 1; ext; simp [and_comm]
    rw [this]
    unfold post at hq
    rw [div_eq_iff (hpos ω).ne'] at hq
    rw [hq]
    unfold μs
    ring
  rw [e1] at hE
  rw [hE, sum_congr rfl e2, ← mul_sum, ← hO]
  rfl

omit [Fintype Ω] in
/-- **Aumann's agreement theorem.** Two agents with a common prior whose posteriors of `E` are
common knowledge — constant on an event `M` that is self-evident for both — have equal
posteriors. -/
theorem aumann {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (P₁ P₂ : Partition Ω) (E M : Finset Ω)
    (hM : M.Nonempty) (h₁ : SelfEvident P₁ M) (h₂ : SelfEvident P₂ M) {a₁ a₂ : ℝ}
    (ha₁ : ∀ ω ∈ M, post μ P₁ E ω = a₁) (ha₂ : ∀ ω ∈ M, post μ P₂ E ω = a₂) : a₁ = a₂ := by
  have e₁ := posterior_eq_of_selfEvident hμ P₁ E M h₁ ha₁
  have e₂ := posterior_eq_of_selfEvident hμ P₂ E M h₂ ha₂
  have hpos : 0 < μs μ M := sum_pos (fun ω _ => hμ ω) hM
  have := e₁.symm.trans e₂
  exact mul_right_cancel₀ hpos.ne' this

end Agreement

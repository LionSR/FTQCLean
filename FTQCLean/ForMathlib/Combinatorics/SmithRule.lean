/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smith's rule: weighted shortest processing time first is optimal

Jobs `i ∈ ι` with processing times `p i ≥ 0` and weights `w i ≥ 0` run one after another on one
machine, in the order given by an injective ranking `ρ : ι → ℕ`. Job `j` completes at
`C j = ∑_{ρ i ≤ ρ j} p i`, and the objective is the weighted completion time `∑ w j C j`.

* `SmithRule.cost_eq`: `cost ρ = ∑ w j p j + ∑_{ρ i < ρ j} p i w j` — each ordered pair of jobs
  contributes `p i w j` when `i` runs first.
* `SmithRule.smith_optimal` (Smith 1956): an order in which `p i w j ≤ p j w i` whenever `i`
  precedes `j` (non-decreasing `p / w`) minimises the weighted completion time: for every pair
  it pays `min (p i w j, p j w i)`, the least any order can pay for that pair.
* `SmithRule.exists_smith`: such an order exists, for positive weights (sort by `p / w`).

## References

* W. E. Smith, *Various optimizers for single-stage production*, Naval Res. Logist. Quart. 3
  (1956).
-/

namespace SmithRule

open Finset

variable {ι : Type*} [Fintype ι] (p w : ι → ℝ)

/-- The weighted completion time of the order `ρ`. -/
noncomputable def cost (ρ : ι → ℕ) : ℝ := ∑ j, w j * ∑ i ∈ univ.filter (fun i => ρ i ≤ ρ j), p i

/-- Pairwise decomposition of the weighted completion time. -/
theorem cost_eq {ρ : ι → ℕ} (hρ : Function.Injective ρ) :
    cost p w ρ = ∑ j, w j * p j + ∑ j, ∑ i, (if ρ i < ρ j then p i * w j else 0) := by
  classical
  unfold cost
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hsplit : univ.filter (fun i => ρ i ≤ ρ j) =
      insert j (univ.filter fun i => ρ i < ρ j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      rcases Nat.lt_or_eq_of_le h with h | h
      · exact Or.inr h
      · exact Or.inl (hρ h)
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
  rw [hsplit, sum_insert (by simp), mul_add, sum_filter, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- **Smith's rule is optimal.** -/
theorem smith_optimal {ρ σ : ι → ℕ} (hρ : Function.Injective ρ)
    (hσ : Function.Injective σ) (hsmith : ∀ i j, σ i < σ j → p i * w j ≤ p j * w i) :
    cost p w σ ≤ cost p w ρ := by
  rw [cost_eq p w hρ, cost_eq p w hσ]
  refine add_le_add le_rfl ?_
  -- symmetrise over ordered pairs
  have hsym : ∀ τ : ι → ℕ, 2 * ∑ j, ∑ i, (if τ i < τ j then p i * w j else 0) =
      ∑ j, ∑ i, ((if τ i < τ j then p i * w j else 0) + (if τ j < τ i then p j * w i else 0)) := by
    intro τ
    simp only [sum_add_distrib]
    rw [two_mul]
    congr 1
    exact sum_comm
  have key : ∀ i j, (if σ i < σ j then p i * w j else 0) + (if σ j < σ i then p j * w i else 0) ≤
      (if ρ i < ρ j then p i * w j else 0) + (if ρ j < ρ i then p j * w i else 0) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    have h1 := hsmith i j
    have h2 := hsmith j i
    have hσne : σ i ≠ σ j := hσ.ne hij
    have hρne : ρ i ≠ ρ j := hρ.ne hij
    split_ifs <;> first | linarith | (exfalso; omega) | simp_all
  have := sum_le_sum fun j (_ : j ∈ univ) => sum_le_sum fun i (_ : i ∈ univ) => key i j
  rw [← hsym, ← hsym] at this
  linarith

omit [Fintype ι] in
/-- **A Smith order exists** for positive weights: rank the jobs by `p / w`, ties broken by an
enumeration of the jobs. -/
theorem exists_smith [Finite ι] (hw : ∀ i, 0 < w i) :
    ∃ σ : ι → ℕ, Function.Injective σ ∧ ∀ i j, σ i < σ j → p i * w j ≤ p j * w i := by
  classical
  have := Fintype.ofFinite ι
  set e := Fintype.equivFin ι
  set k : ι → ℝ := fun i => p i / w i
  -- lexicographic rank by `(k, e)`
  let lt : ι → ι → Prop := fun a b => k a < k b ∨ (k a = k b ∧ e a < e b)
  let σ : ι → ℕ := fun i => (univ.filter fun j => lt j i).card
  have htrans : ∀ a b c, lt a b → lt b c → lt a c := by
    intro a b c hab hbc
    rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with g | ⟨g, g'⟩
    · exact Or.inl (h.trans g)
    · exact Or.inl (g ▸ h)
    · exact Or.inl (h ▸ g)
    · exact Or.inr ⟨h.trans g, h'.trans g'⟩
  have hirr : ∀ a, ¬ lt a a := fun a h => by
    rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have htot : ∀ a b, a ≠ b → lt a b ∨ lt b a := by
    intro a b hab
    rcases lt_trichotomy (k a) (k b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_or_gt_of_ne (e.injective.ne hab) with g | g
      · exact Or.inl (Or.inr ⟨h, g⟩)
      · exact Or.inr (Or.inr ⟨h.symm, g⟩)
    · exact Or.inr (Or.inl h)
  have hmono : ∀ a b, lt a b → σ a < σ b := by
    intro a b hab
    refine card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
    · rw [mem_filter] at hj ⊢
      exact ⟨hj.1, htrans _ _ _ hj.2 hab⟩
    · have := hsub (mem_filter.mpr ⟨mem_univ a, hab⟩)
      exact hirr a (mem_filter.mp this).2
  refine ⟨σ, fun a b hab => ?_, fun i j hij => ?_⟩
  · by_contra hne
    rcases htot a b hne with h | h
    · exact absurd hab (hmono a b h).ne
    · exact absurd hab (hmono b a h).ne'
  · have hkij : k i ≤ k j := by
      by_contra hcon
      exact absurd (hmono j i (Or.inl (lt_of_not_ge hcon))) (not_lt.mpr hij.le)
    have hwi := hw i
    have hwj := hw j
    simp only [k] at hkij
    rw [div_le_div_iff₀ hwi hwj] at hkij
    linarith

end SmithRule

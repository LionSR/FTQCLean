/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Greedy maximisation of a monotone submodular function

Let `f : Finset α → ℝ` be **monotone** (`S ⊆ T → f S ≤ f T`) and **submodular** (diminishing
returns: the gain `f (insert x S) - f S` of adding `x` can only drop when `S` grows). The greedy
algorithm starts from `∅` and `k` times adds an element of largest marginal gain.

`SubmodularGreedy.greedy_approx` (Nemhauser–Wolsey–Fisher 1978): **the greedy set `S_k` satisfies
`f S_k - f ∅ ≥ (1 - 1/e) (f T - f ∅)` for every `T` with `|T| ≤ k`.**

**Proof.** By submodularity `f T ≤ f (S ∪ T) ≤ f S + ∑_{x ∈ T} (f (S + x) - f S)`
(`SubmodularGreedy.le_add_sum_gain`), so the greedy step gains at least `(f T - f S) / k`
(`SubmodularGreedy.step_gain`). The gap to `f T` therefore shrinks by a factor `1 - 1/k` per
step, and `(1 - 1/k)^k ≤ 1/e`.

`SubmodularGreedy.coverage_approx`: the coverage function `S ↦ |⋃_{i ∈ S} A i|` is monotone
submodular, so greedy is a `(1 - 1/e)`-approximation for **maximum coverage**.

## References

* G. L. Nemhauser, L. A. Wolsey and M. L. Fisher, *An analysis of approximations for maximizing
  submodular set functions I*, Math. Program. 14 (1978).
-/

open Finset

namespace SubmodularGreedy

variable {α : Type*} [DecidableEq α] (f : Finset α → ℝ)

/-- Monotonicity. -/
def Mono : Prop := ∀ S T : Finset α, S ⊆ T → f S ≤ f T

/-- Submodularity in diminishing-returns form. -/
def Submod : Prop :=
  ∀ S T : Finset α, S ⊆ T → ∀ x, x ∉ T → f (insert x T) - f T ≤ f (insert x S) - f S

variable {f}

/-- `f (S ∪ T) ≤ f S + ∑_{x ∈ T} (f (S + x) - f S)`. -/
theorem le_add_sum_gain (hs : Submod f) (S T : Finset α) :
    f (S ∪ T) ≤ f S + ∑ x ∈ T, (f (insert x S) - f S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T hy ih =>
    rw [sum_insert hy, union_insert]
    by_cases hyS : y ∈ S ∪ T
    · rw [insert_eq_of_mem hyS]
      by_cases hyS' : y ∈ S
      · rw [insert_eq_of_mem hyS', sub_self, zero_add]; exact ih
      · have hyT : y ∈ T := by simpa [hyS'] using hyS
        exact absurd hyT hy
    · have := hs S (S ∪ T) subset_union_left y hyS
      linarith

variable [Fintype α] [Nonempty α]

/-- An element of largest marginal gain. -/
noncomputable def best (f : Finset α → ℝ) (S : Finset α) : α :=
  (univ.exists_max_image (fun x => f (insert x S)) univ_nonempty).choose

theorem best_spec (S : Finset α) (x : α) : f (insert x S) ≤ f (insert (best f S) S) :=
  (univ.exists_max_image (fun x => f (insert x S)) univ_nonempty).choose_spec.2 x (mem_univ x)

/-- One greedy step. -/
noncomputable def step (f : Finset α → ℝ) (S : Finset α) : Finset α := insert (best f S) S

/-- The greedy set after `k` steps. -/
noncomputable def greedy (f : Finset α → ℝ) (k : ℕ) : Finset α := (step f)^[k] ∅

theorem card_greedy_le (k : ℕ) : #(greedy f k) ≤ k := by
  induction k with
  | zero => simp [greedy]
  | succ k ih =>
    rw [greedy, Function.iterate_succ_apply', step]
    exact (card_insert_le _ _).trans (by simpa [greedy] using Nat.succ_le_succ ih)

/-- **The greedy step gains at least `(f T - f S) / k`.** -/
theorem step_gain (hm : Mono f) (hs : Submod f) (S T : Finset α) {k : ℕ} (hT : #T ≤ k) :
    f T - f S ≤ k * (f (step f S) - f S) := by
  have hgain : 0 ≤ f (step f S) - f S := by
    have := hm S (step f S) (subset_insert _ _); linarith
  have h1 := hm T (S ∪ T) subset_union_right
  have h2 := le_add_sum_gain hs S T
  have h3 : ∑ x ∈ T, (f (insert x S) - f S) ≤ #T * (f (step f S) - f S) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => by have := best_spec (f := f) S x; simp only [step]; linarith
  have h4 : (#T : ℝ) * (f (step f S) - f S) ≤ k * (f (step f S) - f S) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hgain
  linarith

/-- The gap to `f T` after `i` greedy steps is at most `(1 - 1/k)^i` times the initial gap. -/
theorem gap_le (hm : Mono f) (hs : Submod f) {T : Finset α} {k : ℕ} (hk : 0 < k)
    (hT : #T ≤ k) (i : ℕ) :
    f T - f (greedy f i) ≤ (1 - 1 / k) ^ i * (f T - f ∅) := by
  induction i with
  | zero => simp [greedy]
  | succ i ih =>
    have hstep := step_gain hm hs (greedy f i) T hT
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [greedy, Function.iterate_succ_apply', ← greedy, pow_succ]
    have e : f T - f (step f (greedy f i)) ≤ (1 - 1 / k) * (f T - f (greedy f i)) := by
      rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
      have : (f T - f (greedy f i)) / k ≤ f (step f (greedy f i)) - f (greedy f i) := by
        rw [div_le_iff₀ hk']; linarith
      linarith
    have hpos : 0 ≤ 1 - 1 / (k : ℝ) := by
      rw [sub_nonneg, div_le_one hk']; exact_mod_cast hk
    calc f T - f (step f (greedy f i)) ≤ (1 - 1 / k) * (f T - f (greedy f i)) := e
      _ ≤ (1 - 1 / k) * ((1 - 1 / k) ^ i * (f T - f ∅)) := mul_le_mul_of_nonneg_left ih hpos
      _ = _ := by ring

/-- **Nemhauser–Wolsey–Fisher.** The greedy set achieves a `1 - 1/e` fraction of the optimum
over sets of size at most `k`. -/
theorem greedy_approx (hm : Mono f) (hs : Submod f) {T : Finset α} {k : ℕ} (hk : 0 < k)
    (hT : #T ≤ k) : (1 - Real.exp (-1)) * (f T - f ∅) ≤ f (greedy f k) - f ∅ := by
  have h := gap_le hm hs hk hT k
  have hTe : 0 ≤ f T - f ∅ := by have := hm ∅ T (empty_subset _); linarith
  have hexp : (1 - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1) :=
    Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hk)
  have := mul_le_mul_of_nonneg_right hexp hTe
  nlinarith

/-! ### Maximum coverage -/

variable {ι : Type*} [DecidableEq ι]

/-- The coverage function. -/
def cover (A : α → Finset ι) (S : Finset α) : ℝ := #(S.biUnion A)

omit [Fintype α] [Nonempty α] [DecidableEq α] in
theorem cover_mono (A : α → Finset ι) : Mono (cover A) := fun S T h => by
  unfold cover
  exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left A h)

omit [Fintype α] [Nonempty α] in
theorem cover_submod (A : α → Finset ι) : Submod (cover A) := by
  intro S T hST x _
  unfold cover
  rw [biUnion_insert, biUnion_insert]
  have key : ∀ B : Finset ι, ((A x ∪ B).card : ℝ) - B.card = (A x \ B).card := fun B => by
    rw [← card_sdiff_add_card]; push_cast; ring
  rw [key, key]
  exact_mod_cast card_le_card
    (sdiff_subset_sdiff subset_rfl (biUnion_subset_biUnion_of_subset_left A hST))

/-- **Maximum coverage.** The greedy choice of `k` sets covers at least a `1 - 1/e` fraction of
what any `k` sets cover. -/
theorem coverage_approx (A : α → Finset ι) {T : Finset α} {k : ℕ} (hk : 0 < k) (hT : #T ≤ k) :
    (1 - Real.exp (-1)) * #(T.biUnion A) ≤ #((greedy (cover A) k).biUnion A) := by
  have := greedy_approx (cover_mono A) (cover_submod A) hk hT
  simpa [cover] using this

end SubmodularGreedy

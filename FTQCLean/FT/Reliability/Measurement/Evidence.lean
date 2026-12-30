/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting observations which identify a small set of possible labels

A tree carries nonnegative masses x on a finite set of labels. A marked
outcome can occur only on a set with at most κ times the present mass.
The underlying set is allowed to change at every node.

The smaller masses y count any subcollection of paths with at least k
marked outcomes. We bound its size, without independence between
successive observations, by an entropy inequality at the root.
-/

open Finset Real

namespace Reliability.Evidence

noncomputable section

variable {ι σ : Type*} [Fintype ι]

/-- Total mass of the labels. -/
def mass (x : ι → ℝ) : ℝ := ∑ i, x i

/-- Entropy times mass, using natural logarithms. -/
def entropy (y : ι → ℝ) : ℝ := ∑ i, y i * (log (mass y) - log (y i))

variable {x y : ι → ℝ} {M t κ : ℝ}

theorem mass_nonneg (hy : 0 ≤ y) : 0 ≤ mass y :=
  sum_nonneg fun i _ ↦ hy i

theorem le_mass (hy : 0 ≤ y) (i : ι) : y i ≤ mass y :=
  single_le_sum (f := y) (fun j _ ↦ hy j) (mem_univ i)

theorem entropy_nonneg (hy : 0 ≤ y) : 0 ≤ entropy y := by
  apply sum_nonneg
  intro i _
  rcases (show 0 ≤ y i from hy i).eq_or_lt with h | h
  · rw [← h, zero_mul]
  exact mul_nonneg h.le (sub_nonneg.mpr (log_le_log h (le_mass hy i)))

private theorem term {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < s) (hM : 0 < M)
    (huv : 0 < u → 0 < v) :
    u * (log s - log u) - u * (log M - log v) ≤ s / M * v - u := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul, sub_zero, sub_zero]
    exact mul_nonneg (div_nonneg hs.le hM.le) hv
  have v0 := huv h
  have h₀ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (div_pos (mul_pos (div_pos hs hM) v0) h)) h.le
  rw [log_div (by positivity) h.ne', log_mul (by positivity) v0.ne',
    log_div hs.ne' hM.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at h₀
  linarith

theorem entropy_le (hy : 0 ≤ y) (hx : 0 ≤ x) (hM : 0 < M) (h : mass x ≤ M)
    (hxy : ∀ i, 0 < y i → 0 < x i) :
    entropy y ≤ ∑ i, y i * (log M - log (x i)) := by
  rcases (mass_nonneg hy).eq_or_lt with h₀ | h₀
  · have hy' : y = 0 := by
      ext i
      exact le_antisymm ((le_mass hy i).trans h₀.ge) (hy i)
    simp [hy', entropy]
  apply sub_nonpos.mp
  rw [entropy, ← sum_sub_distrib]
  refine (sum_le_sum (fun i _ ↦ term (hy i) (hx i) h₀ hM (hxy i))).trans ?_
  rw [sum_sub_distrib, ← mul_sum]
  change mass y / M * mass x - mass y ≤ 0
  exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left h (div_nonneg h₀.le hM.le)).trans_eq
    (div_mul_cancel₀ _ hM.ne'))

theorem cardinal (hy : 0 ≤ y) :
    entropy y ≤ mass y * log (Fintype.card ι) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [entropy, mass]
  | inr h =>
    have hh := entropy_le (x := fun _ ↦ 1) (M := Fintype.card ι) hy (fun _ ↦ zero_le_one)
      (Nat.cast_pos.mpr Fintype.card_pos) (by simp [mass]) (fun _ _ ↦ zero_lt_one)
    simpa [log_one, mass, sum_mul] using hh

variable [Fintype σ]

theorem mass_split (x : ι → ℝ) (u : σ → ι → ℝ) (hs : ∀ i, ∑ j, u j i = x i) :
    ∑ j, mass (u j) = mass x := by
  unfold mass
  rw [sum_comm]
  simp_rw [hs]

/-- At each step children split the two distributions in the same way
as disjoint events. Marked children can occur only on a small set of
labels under the original masses. There is no condition on the size of
this set under the distribution of qualifying paths. -/
inductive Tree (σ : Type*) [Fintype σ] (κ : ℝ) : (ι → ℝ) → (ι → ℝ) → ℕ → Prop
  | leaf {x y : ι → ℝ} {k : ℕ} (hy : 0 ≤ y) (hx : y ≤ x) (h : k = 0 ∨ y = 0) :
      Tree σ κ x y k
  | step {x y : ι → ℝ} {k : ℕ} (u v : σ → ι → ℝ) (marked : σ → Bool)
      (hx : ∀ i, ∑ j, u j i = x i) (hy : ∀ i, ∑ j, v j i = y i)
      (hr : ∀ j, marked j = true → ∃ s : Finset ι,
        (∀ i, 0 < u j i → i ∈ s) ∧ (∑ i ∈ s, x i) ≤ κ * mass x)
      (children : ∀ j, Tree σ κ (u j) (v j) (if marked j then k else k + 1)) :
      Tree σ κ x y (k + 1)

theorem Tree.bounds {k : ℕ} (h : Tree σ κ x y k) : 0 ≤ y ∧ y ≤ x := by
  induction h with
  | leaf hy hx _ => exact ⟨hy, hx⟩
  | step u v _ hx hy _ _ ih =>
    constructor
    · intro i
      rw [← hy]
      exact sum_nonneg fun j _ ↦ (ih j).1 i
    · intro i
      rw [← hy, ← hx]
      exact sum_le_sum fun j _ ↦ (ih j).2 i


private theorem parent {u v : ι → ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hvy : v ≤ y)
    (hκ : 0 < κ) (ht : κ ≤ t) (hY : 0 < mass y) (hl : t * mass x ≤ mass y)
    (hr : ∃ s : Finset ι, (∀ i, 0 < u i → i ∈ s) ∧ (∑ i ∈ s, x i) ≤ κ * mass x) :
    entropy v + log (t / κ) * mass v ≤
                 ∑ i, v i * (log (mass y) - log (y i)) := by
  classical
  obtain ⟨s, hs, hsmall⟩ := hr
  have ht' : 0 < t := hκ.trans_le ht
  let z : ι → ℝ := fun i ↦ if i ∈ s then y i else 0
  have hz : 0 ≤ z := by
    intro i
    change 0 ≤ ite _ (y i) 0
    exact ite_nonneg (hy i) le_rfl
  have heq (i : ι) (h : 0 < v i) : z i = y i := ite_eq_left (hs i (h.trans_le (hvu i)))
  have hb : mass z ≤ κ * mass y / t := by
    have hh : mass z = ∑ i ∈ s, y i := by
      simp [mass, z]
    rw [hh]
    have hl' : (∑ i ∈ s, y i) ≤ κ * mass x :=
      (sum_le_sum (fun i _ ↦ hyx i)).trans hsmall
    exact hl'.trans ((le_div_iff₀ ht').mpr
      (by linarith only [mul_le_mul_of_nonneg_left hl hκ.le]))
  have h := entropy_le hv hz (by positivity) hb
    (fun i hi ↦ by rw [heq i hi]; exact hi.trans_le (hvy i))
  refine (add_le_add_left h _).trans_eq ?_
  rw [show mass v = ∑ i, v i from rfl, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases (show 0 ≤ v i from hv i).eq_or_lt with h' | h'
  · simp [← h']
  rw [heq i h', log_div (by positivity) ht'.ne', log_mul hκ.ne' hY.ne',
    log_div ht'.ne' hκ.ne']
  ring

/-- The probability of a tail of marked outcomes is bounded in terms of
the entropy on the tail itself. No restriction is needed on its size
relative to the full distribution. -/
theorem Tree.estimate {k : ℕ} (h : Tree σ κ x y k) (hκ : 0 < κ) (ht : κ ≤ t) :
    log (t / κ) * k * (mass y - t * mass x) ≤ entropy y := by
  have ht' : 0 < t := hκ.trans_le ht
  have hc : 0 ≤ log (t / κ) := log_nonneg ((one_le_div hκ).mpr ht)
  induction h with
  | @leaf x y k hy hx h =>
    rcases h with hk | hy'
    · simpa [hk] using entropy_nonneg hy
    · have hx' := mass_nonneg (hy.trans hx)
      have hz : mass y = 0 := by simp [hy', mass]
      rw [hz, zero_sub, mul_neg]
      exact (neg_nonpos.mpr (by positivity)).trans (entropy_nonneg hy)
  | @step x y k u v marked hx hy hr ch ih =>
    have hv (j : σ) := (ch j).bounds
    have hy' : 0 ≤ y := by
      intro i
      rw [← hy]
      exact sum_nonneg fun j _ ↦ (hv j).1 i
    have hyx : y ≤ x := by
      intro i
      rw [← hy, ← hx]
      exact sum_le_sum fun j _ ↦ (hv j).2 i
    have hx' := mass_nonneg (hy'.trans hyx)
    by_cases hsmall : mass y ≤ t * mass x
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr hsmall)).trans (entropy_nonneg hy')
    have hY : 0 < mass y := (mul_nonneg ht'.le hx').trans_lt (not_le.mp hsmall)
    have hchild (j : σ) :
        log (t / κ) * ((k + 1 : ℕ) : ℝ) * (mass (v j) - t * mass (u j)) ≤
          ∑ i, v j i * (log (mass y) - log (y i)) := by
      have hsum : v j ≤ y := by
        intro i
        rw [← hy]
        exact single_le_sum (f := fun l ↦ v l i) (fun l _ ↦ (hv l).1 i) (mem_univ j)
      have hj := ih j
      split_ifs at hj with hj'
      · have hb := parent hy' hyx (hv j).1 (hv j).2 hsum hκ ht hY
          (not_le.mp hsmall).le (hr j hj')
        have hu := mass_nonneg ((hv j).1.trans (hv j).2)
        rw [Nat.cast_add, Nat.cast_one]
        linarith only [hj, hb, mul_nonneg hc (mul_nonneg ht'.le hu)]
      · exact hj.trans (entropy_le (hv j).1 hy' hY le_rfl
          (fun i hi ↦ hi.trans_le (hsum i)))
    have hh := sum_le_sum (fun j (_ : j ∈ univ) ↦ hchild j)
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, mass_split _ _ hy, mass_split _ _ hx,
      sum_comm] at hh
    simp_rw [← sum_mul, hy] at hh
    exact hh



/-- A tail bound in terms of just the number of labels. It applies to
a nonuniform prior and to measures of any total mass. -/
theorem Tree.tail {k : ℕ} (h : Tree σ κ x y k) (hκ : 0 < κ) (ht : κ < t)
    (hk : 0 < k) (hn : 4 * log (Fintype.card ι) ≤ log (t / κ) * k) :
    3 * mass y ≤ 4 * t * mass x := by
  have hc : 0 < log (t / κ) * k := mul_pos
    (log_pos ((one_lt_div hκ).mpr ht)) (Nat.cast_pos.mpr hk)
  apply (mul_le_mul_iff_right₀ hc).mp
  have h₀ := (h.estimate hκ ht.le).trans (cardinal h.bounds.1)
  linarith only [h₀, mul_le_mul_of_nonneg_left hn (mass_nonneg h.bounds.1)]

/-- One step can really convey the whole entropy of a uniform label.
All outcomes here are marked, each under a threshold of reciprocal size. -/
theorem identify [Nonempty ι] :
    Tree ι ((Fintype.card ι : ℝ)⁻¹) (fun _ : ι ↦ 1) (fun _ ↦ 1) 1 := by
  classical
  let u := fun j i : ι ↦ if j = i then (1 : ℝ) else 0
  have hn : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hu (i : ι) : ∑ j, u j i = 1 := by simp [u]
  refine Tree.step (k := 0) u u (fun _ ↦ true) hu hu ?_ ?_
  · intro j _
    refine ⟨{j}, ?_, ?_⟩
    · intro i hi
      by_contra h
      simp [u, Ne.symm (show i ≠ j by simpa using h)] at hi
    · simp [mass, hn]
  · intro j
    refine Tree.leaf ?_ le_rfl (Or.inl rfl)
    intro i
    change 0 ≤ ite _ (1 : ℝ) 0
    exact ite_nonneg zero_le_one le_rfl

theorem uniform_entropy :
    entropy (fun _ : ι ↦ 1) = mass (fun _ : ι ↦ 1) * log (Fintype.card ι) := by
  simp [entropy, mass]


end

end Reliability.Evidence

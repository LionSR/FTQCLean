/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Isotonic regression

Given data `y : Fin n → ℝ`, isotonic regression finds the nondecreasing `f` minimizing
`∑ (y_i - f_i)²`, i.e. the projection of `y` onto the closed convex cone of monotone vectors.
We characterize it by the variational inequality
`f` monotone and `∑ (y_i - f_i)(g_i - f_i) ≤ 0` for every monotone `g` (`VI y f`).

## Main results

* `exists_VI`, `VI.unique`: the isotonic regression exists and is unique.
* `VI.sse_le`: it minimizes the squared error over monotone vectors.
* `VI.sum_eq`: it preserves the total `∑ f = ∑ y`.
* `VI.sum_mul_eq`: `∑ (y - f) f = 0` (orthogonality of the residual).
* `VI.ge_of_le`, `VI.le_of_ge`: its values stay within `[min y, max y]`.
* `VI.mono`: it is monotone in the data: `y ≤ y'` pointwise implies `f ≤ f'`.
* `VI.of_monotone`: monotone data are left unchanged.
* `VI.pool`: **adjacent violators are pooled**: if `y_i > y_j` for consecutive `i < j`, then
  `f_i = f_j` (the basic step of the pool-adjacent-violators algorithm).
-/

open Finset

namespace Isotonic

variable {n : ℕ}

/-- The variational characterization of the isotonic regression `f` of `y`. -/
def VI (y f : Fin n → ℝ) : Prop :=
  Monotone f ∧ ∀ g : Fin n → ℝ, Monotone g → ∑ i, (y i - f i) * (g i - f i) ≤ 0

/-- Sum of squared errors. -/
def sse (y f : Fin n → ℝ) : ℝ := ∑ i, (y i - f i) ^ 2

variable {y y' f f' : Fin n → ℝ}

/-- **Optimality.** -/
theorem VI.sse_le (h : VI y f) {g : Fin n → ℝ} (hg : Monotone g) : sse y f ≤ sse y g := by
  have e : sse y g = sse y f + ∑ i, (g i - f i) ^ 2 - 2 * ∑ i, (y i - f i) * (g i - f i) := by
    unfold sse
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h1 := h.2 g hg
  have h2 : 0 ≤ ∑ i, (g i - f i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- **Uniqueness.** -/
theorem VI.unique (h : VI y f) (h' : VI y f') : f = f' := by
  have h1 := h.2 f' h'.1
  have h2 := h'.2 f h.1
  have hs : ∑ i, (f' i - f i) ^ 2 ≤ 0 := by
    have : ∑ i, (f' i - f i) ^ 2 =
        ∑ i, (y i - f i) * (f' i - f i) + ∑ i, (y i - f' i) * (f i - f' i) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    linarith
  have hz := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (f' i - f i)).1
    (le_antisymm hs (sum_nonneg fun i _ => sq_nonneg _))
  funext i
  have := hz i (mem_univ i)
  nlinarith [sq_nonneg (f' i - f i)]

/-- **Existence**, via projection onto the closed convex cone of monotone vectors. -/
theorem exists_VI (y : Fin n → ℝ) : ∃ f, VI y f := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := {v | Monotone (fun i => v i)}
  have hK : IsClosed K := by
    have : K = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {v : EuclideanSpace ℝ (Fin n) | v i ≤ v j} := by
      ext v; simp [K, Monotone]
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (PiLp.continuous_apply 2 _ i) (PiLp.continuous_apply 2 _ j)
  have hconv : Convex ℝ K := by
    intro u hu v hv a b ha hb _ i j hij
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu hij) ha) (mul_le_mul_of_nonneg_left (hv hij) hb)
  have hne : K.Nonempty := ⟨0, fun i j _ => le_rfl⟩
  let y' : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 _).symm y
  obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv y'
  have hvi := (norm_eq_iInf_iff_real_inner_le_zero hconv hpK).1 hp
  refine ⟨fun i => p i, hpK, fun g hg => ?_⟩
  have := hvi ((WithLp.equiv 2 _).symm g) hg
  rw [PiLp.inner_apply] at this
  simpa [y', mul_comm] using this

/-- **Total is preserved.** -/
theorem VI.sum_eq (h : VI y f) : ∑ i, f i = ∑ i, y i := by
  have hp := h.2 (fun i => f i + 1) fun i j hij => by simp [h.1 hij]
  have hm := h.2 (fun i => f i - 1) fun i j hij => by simp [h.1 hij]
  simp only [add_sub_cancel_left, sub_sub_cancel_left, mul_one, mul_neg, sum_neg_distrib] at hp hm
  rw [sum_sub_distrib] at hp hm
  linarith

/-- **Orthogonality of the residual.** -/
theorem VI.sum_mul_eq (h : VI y f) : ∑ i, (y i - f i) * f i = 0 := by
  have h2 := h.2 (fun i => 2 * f i) fun i j hij => by simp [h.1 hij]
  have h0 := h.2 (fun _ => 0) fun _ _ _ => le_rfl
  have e2 : ∑ i, (y i - f i) * (2 * f i - f i) = ∑ i, (y i - f i) * f i :=
    sum_congr rfl fun i _ => by ring
  have e0 : ∑ i, (y i - f i) * (0 - f i) = -∑ i, (y i - f i) * f i := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e2] at h2
  rw [e0] at h0
  linarith

/-- **Lower bound.**  If every `y_j ≥ m` then every `f_i ≥ m`. -/
theorem VI.ge_of_le (h : VI y f) {m : ℝ} (hm : ∀ j, m ≤ y j) (i : Fin n) : m ≤ f i := by
  have hv := h.2 (fun i => max (f i) m) fun i j hij => max_le_max (h.1 hij) le_rfl
  have hterm : ∀ j, 0 ≤ (y j - f j) * (max (f j) m - f j) := by
    intro j
    rcases le_total m (f j) with hj | hj
    · rw [max_eq_left hj, sub_self, mul_zero]
    · rw [max_eq_right hj]
      exact mul_nonneg (by linarith [hm j]) (by linarith)
  have hz := (sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1
    (le_antisymm hv (sum_nonneg fun j _ => hterm j)) i (mem_univ i)
  by_contra hlt
  push Not at hlt
  rw [max_eq_right hlt.le] at hz
  have : 0 < (y i - f i) * (m - f i) := mul_pos (by linarith [hm i]) (by linarith)
  linarith

/-- **Upper bound.**  If every `y_j ≤ M` then every `f_i ≤ M`. -/
theorem VI.le_of_ge (h : VI y f) {M : ℝ} (hM : ∀ j, y j ≤ M) (i : Fin n) : f i ≤ M := by
  have hv := h.2 (fun i => min (f i) M) fun i j hij => min_le_min (h.1 hij) le_rfl
  have hterm : ∀ j, 0 ≤ (y j - f j) * (min (f j) M - f j) := by
    intro j
    rcases le_total (f j) M with hj | hj
    · rw [min_eq_left hj, sub_self, mul_zero]
    · rw [min_eq_right hj]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hM j]) (by linarith)
  have hz := (sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1
    (le_antisymm hv (sum_nonneg fun j _ => hterm j)) i (mem_univ i)
  by_contra hlt
  push Not at hlt
  rw [min_eq_right hlt.le] at hz
  have : 0 < (y i - f i) * (M - f i) :=
    mul_pos_of_neg_of_neg (by linarith [hM i]) (by linarith)
  linarith

/-- **Monotonicity in the data.** -/
theorem VI.mono (h : VI y f) (h' : VI y' f') (hyy : ∀ i, y i ≤ y' i) (i : Fin n) :
    f i ≤ f' i := by
  have h1 := h.2 (fun j => min (f j) (f' j)) fun a b hab => min_le_min (h.1 hab) (h'.1 hab)
  have h2 := h'.2 (fun j => max (f j) (f' j)) fun a b hab => max_le_max (h.1 hab) (h'.1 hab)
  -- `φ_j = (f_j - f'_j)_+`
  have hterm : ∀ j, 0 ≤ (y' j - y j) * max (f j - f' j) 0 + max (f j - f' j) 0 ^ 2 := by
    intro j
    exact add_nonneg (mul_nonneg (by linarith [hyy j]) (le_max_right _ _)) (sq_nonneg _)
  have key : ∀ j, (y j - f j) * (min (f j) (f' j) - f j) + (y' j - f' j) *
      (max (f j) (f' j) - f' j) = (y' j - y j) * max (f j - f' j) 0 + max (f j - f' j) 0 ^ 2 := by
    intro j
    rcases le_total (f j) (f' j) with hj | hj
    · rw [min_eq_left hj, max_eq_right hj, max_eq_right (by linarith)]; ring
    · rw [min_eq_right hj, max_eq_left hj, max_eq_left (by linarith)]; ring
  have hsum : ∑ j, ((y' j - y j) * max (f j - f' j) 0 + max (f j - f' j) 0 ^ 2) ≤ 0 := by
    rw [← sum_congr rfl fun j _ => key j, sum_add_distrib]
    linarith
  have hz := (sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1
    (le_antisymm hsum (sum_nonneg fun j _ => hterm j)) i (mem_univ i)
  have hsq : max (f i - f' i) 0 ^ 2 = 0 := by
    have := hterm i
    have : 0 ≤ (y' i - y i) * max (f i - f' i) 0 :=
      mul_nonneg (by linarith [hyy i]) (le_max_right _ _)
    nlinarith [sq_nonneg (max (f i - f' i) 0)]
  have : max (f i - f' i) 0 = 0 := pow_eq_zero_iff (by norm_num) |>.1 hsq
  have := le_max_left (f i - f' i) 0
  linarith

/-- Monotone data are their own isotonic regression. -/
theorem VI.of_monotone (hy : Monotone y) : VI y y :=
  ⟨hy, fun g _ => by simp⟩

/-- **Pooling adjacent violators.**  If `j` is the successor of `i` (`i < j`, nothing strictly
between) and `y_i > y_j`, then the isotonic regression has `f_i = f_j`. -/
theorem VI.pool (h : VI y f) {i j : Fin n} (hij : i < j) (hnext : ∀ k, i < k → j ≤ k)
    (hviol : y j < y i) : f i = f j := by
  classical
  refine le_antisymm (h.1 hij.le) (not_lt.1 fun hlt => ?_)
  set ε := (f j - f i) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  -- shift `f_i` up and `f_j` down by `ε`
  set g : Fin n → ℝ := fun k => if k = i then f i + ε else if k = j then f j - ε else f k
  have hji : j ≠ i := ne_of_gt hij
  have hg : Monotone g := by
    intro a b hab
    simp only [g]
    rcases eq_or_ne a i with rfl | ha
    · rcases eq_or_ne b a with rfl | hb
      · simp
      · have hab' : a < b := lt_of_le_of_ne hab (Ne.symm hb)
        rcases eq_or_ne b j with rfl | hbj
        · simp only [hji, ↓reduceIte]; linarith
        · have hjb : j ≤ b := hnext b hab'
          have : j < b := lt_of_le_of_ne hjb (Ne.symm hbj)
          simp only [↓reduceIte, hb, hbj]
          linarith [h.1 this.le]
    · rcases eq_or_ne a j with rfl | haj
      · have hb : b ≠ i := fun hb => by rw [hb] at hab; exact absurd hab (not_le.2 hij)
        rcases eq_or_ne b a with rfl | hbj
        · simp [hb]
        · simp only [ha, ↓reduceIte, hb, hbj]
          linarith [h.1 hab]
      · simp only [ha, haj, ↓reduceIte]
        rcases eq_or_ne b i with rfl | hb
        · simp only [↓reduceIte]; linarith [h.1 hab]
        · rcases eq_or_ne b j with rfl | hbj
          · simp only [hb, ↓reduceIte]
            have hai : a < b := lt_of_le_of_ne hab haj
            have : a ≤ i := by
              by_contra hc
              push Not at hc
              exact absurd (hnext a hc) (not_le.2 hai)
            linarith [h.1 this]
          · simp only [hb, hbj, ↓reduceIte]; exact h.1 hab
  have hv := h.2 g hg
  have hsum : ∑ k, (y k - f k) * (g k - f k) = (y i - f i) * ε - (y j - f j) * ε := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨hji, mem_univ j⟩)]
    have hz : ∑ k ∈ (univ.erase i).erase j, (y k - f k) * (g k - f k) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      obtain ⟨hkj, hk'⟩ := mem_erase.1 hk
      have hki := (mem_erase.1 hk').1
      simp [g, hki, hkj]
    rw [hz]
    simp only [g, ↓reduceIte, hji]
    ring
  rw [hsum] at hv
  have : (y i - y j) * ε ≤ (f i - f j) * ε := by nlinarith
  have := le_of_mul_le_mul_right this hε0
  linarith

end Isotonic

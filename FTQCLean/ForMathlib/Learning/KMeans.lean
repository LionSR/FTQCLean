/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# `k`-means clustering: Lloyd's algorithm decreases the cost and terminates

Points `x : ι → E` in a real inner product space are clustered by an assignment
`a : ι → Fin k` with centers `c : Fin k → E`; the `k`-means cost is
`cost x a c = ∑ᵢ ‖xᵢ - c(a i)‖²`.

* `KMeans.sum_sq_eq` (Huygens' parallel-axis identity): for a nonempty finite set `S` with
  centroid `μ`, `∑_{i ∈ S} ‖xᵢ - y‖² = ∑_{i ∈ S} ‖xᵢ - μ‖² + |S| ‖μ - y‖²`.
* `KMeans.cost_centroid_le`: replacing each center by the centroid of its cluster is optimal,
  `cost x a (centroid x a c) ≤ cost x a c'` for every `c'`.
* `KMeans.cost_assign_le`: assigning each point to a nearest center is optimal,
  `cost x (assign x c) c ≤ cost x a c` for every `a`.
* `KMeans.cost_centroid_indep`: `cost x a (centroid x a c)` does not depend on `c` (empty
  clusters carry no points), so it is a function `W a` of the assignment alone.

**Theorem** (`KMeans.lloyd_antitone`, `KMeans.lloyd_eventually_const`; Lloyd 1957/1982).
Lloyd's algorithm `c_{t+1} = centroid x (assign x c_t) c_t` has nonincreasing cost
`J t = cost x (assign x c_t) c_t`, and `J` is eventually constant: the intermediate costs
`W(a_t)` are nonincreasing and take values in the finite set `W(Fin k^ι)`.

## References

* S. P. Lloyd, *Least squares quantization in PCM*, IEEE Trans. Inf. Theory 28 (1982).
* J. MacQueen, *Some methods for classification and analysis of multivariate observations*,
  Proc. 5th Berkeley Symp. (1967).
-/

open Finset

namespace KMeans

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- The `k`-means cost of the assignment `a` with centers `c`. -/
def cost (x : ι → E) (a : ι → Fin k) (c : Fin k → E) : ℝ := ∑ i, ‖x i - c (a i)‖ ^ 2

/-- **Huygens' identity**: the sum of squared distances to `y` splits as the sum of squared
distances to the centroid plus `|S|` times the squared distance from the centroid to `y`. -/
theorem sum_sq_eq {κ : Type*} (S : Finset κ) (hS : S.Nonempty) (x : κ → E) (y : E) :
    ∑ i ∈ S, ‖x i - y‖ ^ 2 =
      ∑ i ∈ S, ‖x i - ((#S : ℝ)⁻¹ • ∑ j ∈ S, x j)‖ ^ 2 +
        #S * ‖(#S : ℝ)⁻¹ • ∑ j ∈ S, x j - y‖ ^ 2 := by
  set μ := (#S : ℝ)⁻¹ • ∑ j ∈ S, x j
  have hN : (#S : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hsum : ∑ i ∈ S, (x i - μ) = 0 := by
    rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, show μ = _ from rfl, smul_smul,
      mul_inv_cancel₀ hN, one_smul, sub_self]
  have hcross : ∑ i ∈ S, inner ℝ (x i - μ) (μ - y) = 0 := by
    rw [← sum_inner, hsum, inner_zero_left]
  calc ∑ i ∈ S, ‖x i - y‖ ^ 2
      = ∑ i ∈ S, (‖x i - μ‖ ^ 2 + 2 * inner ℝ (x i - μ) (μ - y) + ‖μ - y‖ ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← norm_add_sq_real]; congr 2; abel
    _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hcross, sum_const, nsmul_eq_mul]
        ring

/-- The centroid of each cluster (the old center for an empty cluster). -/
noncomputable def centroid (x : ι → E) (a : ι → Fin k) (c : Fin k → E) (j : Fin k) : E :=
  if (univ.filter fun i => a i = j).Nonempty then
    (#(univ.filter fun i => a i = j) : ℝ)⁻¹ • ∑ i ∈ univ.filter (fun i => a i = j), x i
  else c j

omit [InnerProductSpace ℝ E] in
theorem cost_eq_sum_clusters (x : ι → E) (a : ι → Fin k) (c : Fin k → E) :
    cost x a c = ∑ j, ∑ i ∈ univ.filter (fun i => a i = j), ‖x i - c j‖ ^ 2 := by
  rw [cost, ← sum_fiberwise univ a]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

/-- **The update step is optimal**: centroids minimize the cost for a fixed assignment. -/
theorem cost_centroid_le (x : ι → E) (a : ι → Fin k) (c c' : Fin k → E) :
    cost x a (centroid x a c) ≤ cost x a c' := by
  rw [cost_eq_sum_clusters, cost_eq_sum_clusters]
  refine sum_le_sum fun j _ => ?_
  by_cases h : (univ.filter fun i => a i = j).Nonempty
  · rw [sum_sq_eq _ h x (c' j)]
    simp only [centroid, h, ↓reduceIte]
    have : (0 : ℝ) ≤ #(univ.filter fun i => a i = j) *
        ‖(#(univ.filter fun i => a i = j) : ℝ)⁻¹ • ∑ i ∈ univ.filter (fun i => a i = j), x i -
          c' j‖ ^ 2 := by positivity
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

/-- After the update step, the cost depends only on the assignment. -/
theorem cost_centroid_indep (x : ι → E) (a : ι → Fin k) (c c' : Fin k → E) :
    cost x a (centroid x a c) = cost x a (centroid x a c') := by
  refine sum_congr rfl fun i _ => ?_
  have h : (univ.filter fun i' => a i' = a i).Nonempty := ⟨i, by simp⟩
  simp only [centroid, h, ↓reduceIte]

/-- The cost of an assignment with optimal (centroid) centers. -/
noncomputable def W [NeZero k] (x : ι → E) (a : ι → Fin k) : ℝ :=
  cost x a (centroid x a fun _ => 0)

/-- A nearest center to each point. -/
noncomputable def assign [NeZero k] (x : ι → E) (c : Fin k → E) (i : ι) : Fin k :=
  (exists_min_image univ (fun j => ‖x i - c j‖) univ_nonempty).choose

omit [InnerProductSpace ℝ E] [Fintype ι] in
theorem norm_assign_le [NeZero k] (x : ι → E) (c : Fin k → E) (i : ι) (j : Fin k) :
    ‖x i - c (assign x c i)‖ ≤ ‖x i - c j‖ :=
  (exists_min_image univ (fun j => ‖x i - c j‖) univ_nonempty).choose_spec.2 j (mem_univ j)

omit [InnerProductSpace ℝ E] in
/-- **The assignment step is optimal**: nearest centers minimize the cost for fixed centers. -/
theorem cost_assign_le [NeZero k] (x : ι → E) (c : Fin k → E) (a : ι → Fin k) :
    cost x (assign x c) c ≤ cost x a c :=
  sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_assign_le x c i (a i)) 2

/-- Lloyd's algorithm: alternate nearest-center assignment and centroid update. -/
noncomputable def lloyd [NeZero k] (x : ι → E) (c₀ : Fin k → E) : ℕ → (Fin k → E)
  | 0 => c₀
  | t + 1 => centroid x (assign x (lloyd x c₀ t)) (lloyd x c₀ t)

/-- The cost after `t` rounds of Lloyd's algorithm. -/
noncomputable def J [NeZero k] (x : ι → E) (c₀ : Fin k → E) (t : ℕ) : ℝ :=
  cost x (assign x (lloyd x c₀ t)) (lloyd x c₀ t)

/-- The cost after the assignment step of round `t` and the following update step. -/
noncomputable def K [NeZero k] (x : ι → E) (c₀ : Fin k → E) (t : ℕ) : ℝ :=
  cost x (assign x (lloyd x c₀ t)) (lloyd x c₀ (t + 1))

theorem K_eq_W [NeZero k] (x : ι → E) (c₀ : Fin k → E) (t : ℕ) :
    K x c₀ t = W x (assign x (lloyd x c₀ t)) :=
  cost_centroid_indep _ _ _ _

theorem K_le_J [NeZero k] (x : ι → E) (c₀ : Fin k → E) (t : ℕ) : K x c₀ t ≤ J x c₀ t :=
  cost_centroid_le _ _ _ _

theorem J_succ_le_K [NeZero k] (x : ι → E) (c₀ : Fin k → E) (t : ℕ) :
    J x c₀ (t + 1) ≤ K x c₀ t :=
  cost_assign_le _ _ _

/-- **Lloyd's algorithm never increases the cost.** -/
theorem lloyd_antitone [NeZero k] (x : ι → E) (c₀ : Fin k → E) : Antitone (J x c₀) :=
  antitone_nat_of_succ_le fun t => (J_succ_le_K x c₀ t).trans (K_le_J x c₀ t)

theorem K_antitone [NeZero k] (x : ι → E) (c₀ : Fin k → E) : Antitone (K x c₀) :=
  antitone_nat_of_succ_le fun t => (K_le_J x c₀ (t + 1)).trans (J_succ_le_K x c₀ t)

/-- An antitone sequence with finitely many values is eventually constant. -/
theorem antitone_finite_eventually_const {f : ℕ → ℝ} (hf : Antitone f) (s : Finset ℝ)
    (hs : ∀ t, f t ∈ s) : ∃ T, ∀ t ≥ T, f t = f T := by
  classical
  have hne : (s.filter fun v => ∃ t, f t = v).Nonempty := ⟨f 0, mem_filter.mpr ⟨hs 0, 0, rfl⟩⟩
  obtain ⟨T, hT⟩ := (mem_filter.mp (min'_mem _ hne)).2
  refine ⟨T, fun t ht => le_antisymm (hf ht) ?_⟩
  rw [hT]
  exact min'_le _ _ (mem_filter.mpr ⟨hs t, t, rfl⟩)

/-- **Lloyd's algorithm terminates**: its cost is eventually constant. -/
theorem lloyd_eventually_const [NeZero k] (x : ι → E) (c₀ : Fin k → E) :
    ∃ T, ∀ t ≥ T, J x c₀ t = J x c₀ T := by
  classical
  obtain ⟨T, hT⟩ := antitone_finite_eventually_const (K_antitone x c₀)
    (univ.image (W x)) fun t => by rw [K_eq_W]; exact mem_image_of_mem _ (mem_univ _)
  refine ⟨T + 1, fun t ht => ?_⟩
  have key : ∀ t ≥ T + 1, J x c₀ t = K x c₀ T := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    refine le_antisymm ((J_succ_le_K x c₀ s).trans (hT s (by omega)).le) ?_
    rw [← hT (s + 1) (by omega)]
    exact K_le_J x c₀ (s + 1)
  rw [key t ht, key (T + 1) le_rfl]

end KMeans

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sinkhorn's matrix scaling as alternating I-projections

Given a positive matrix `P : ι → κ → ℝ` and positive target marginals `r`, `c` with equal
totals, Sinkhorn's algorithm (iterative proportional fitting) alternately rescales the rows to
have sums `r` and the columns to have sums `c`. This is the workhorse of entropic optimal
transport.

* `Sinkhorn.rowSum_rowScale`, `Sinkhorn.colSum_colScale`: each half-step fixes its marginal.
* `Sinkhorn.kl_rowScale` (**Csiszár's Pythagorean identity**): for every `Q` with row sums `r`,
  `KL(Q ‖ rowScale P) = KL(Q ‖ P) - KL(r ‖ rowSum P)`; similarly `Sinkhorn.kl_colScale`.
* `Sinkhorn.klv_nonneg` (Gibbs' inequality): `KL(r ‖ s) ≥ 0` when `r`, `s` are positive with
  equal totals.
* `Sinkhorn.sum_kl_le`: along the Sinkhorn iterates `P_k`, for any positive coupling `Q` with
  marginals `r`, `c`,
  `∑_{k<K} (KL(r ‖ rowSum P_k) + KL(c ‖ colSum (rowScale P_k))) ≤ KL(Q ‖ P₀) - KL(Q ‖ P_K)`;
  as `KL(Q ‖ P_K) ≥ 0` (`Sinkhorn.kl_iter_nonneg`) the marginal errors are summable, so they
  tend to zero.

## References

* R. Sinkhorn, *A relationship between arbitrary positive matrices and doubly stochastic
  matrices*, Ann. Math. Statist. 35 (1964).
* I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Ann. Probab. 3 (1975).
* M. Cuturi, *Sinkhorn distances: lightspeed computation of optimal transport*, NeurIPS (2013).
-/

open Finset Real

namespace Sinkhorn

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Row sums. -/
def rowSum (P : ι → κ → ℝ) (i : ι) : ℝ := ∑ j, P i j

/-- Column sums. -/
def colSum (P : ι → κ → ℝ) (j : κ) : ℝ := ∑ i, P i j

/-- Rescale the rows to have sums `r`. -/
noncomputable def rowScale (r : ι → ℝ) (P : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  P i j * (r i / rowSum P i)

/-- Rescale the columns to have sums `c`. -/
noncomputable def colScale (c : κ → ℝ) (P : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  P i j * (c j / colSum P j)

/-- Relative entropy of vectors. -/
noncomputable def klv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := ∑ a, p a * log (p a / q a)

/-- Relative entropy of matrices. -/
noncomputable def kl (Q P : ι → κ → ℝ) : ℝ := ∑ i, ∑ j, Q i j * log (Q i j / P i j)

/-- Positive matrices. -/
def Pos (P : ι → κ → ℝ) : Prop := ∀ i j, 0 < P i j

omit [Fintype ι] in
theorem rowSum_pos [Nonempty κ] {P : ι → κ → ℝ} (hP : Pos P) (i : ι) : 0 < rowSum P i :=
  sum_pos (fun j _ => hP i j) univ_nonempty

omit [Fintype κ] in
theorem colSum_pos [Nonempty ι] {P : ι → κ → ℝ} (hP : Pos P) (j : κ) : 0 < colSum P j :=
  sum_pos (fun i _ => hP i j) univ_nonempty

omit [Fintype ι] in
theorem rowSum_rowScale [Nonempty κ] {P : ι → κ → ℝ} (hP : Pos P) (r : ι → ℝ) :
    rowSum (rowScale r P) = r := by
  funext i
  have h := (rowSum_pos hP i).ne'
  change ∑ j, P i j * (r i / rowSum P i) = r i
  rw [← sum_mul]
  change rowSum P i * (r i / rowSum P i) = r i
  field_simp

omit [Fintype κ] in
theorem colSum_colScale [Nonempty ι] {P : ι → κ → ℝ} (hP : Pos P) (c : κ → ℝ) :
    colSum (colScale c P) = c := by
  funext j
  have h := (colSum_pos hP j).ne'
  change ∑ i, P i j * (c j / colSum P j) = c j
  rw [← sum_mul]
  change colSum P j * (c j / colSum P j) = c j
  field_simp

omit [Fintype ι] in
theorem pos_rowScale [Nonempty κ] {P : ι → κ → ℝ} (hP : Pos P) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) : Pos (rowScale r P) := fun i j =>
  mul_pos (hP i j) (div_pos (hr i) (rowSum_pos hP i))

omit [Fintype κ] in
theorem pos_colScale [Nonempty ι] {P : ι → κ → ℝ} (hP : Pos P) {c : κ → ℝ}
    (hc : ∀ j, 0 < c j) : Pos (colScale c P) := fun i j =>
  mul_pos (hP i j) (div_pos (hc j) (colSum_pos hP j))

/-- **Pythagorean identity for row scaling.** -/
theorem kl_rowScale [Nonempty κ] {P Q : ι → κ → ℝ} (hP : Pos P) (hQ : Pos Q) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hQr : rowSum Q = r) :
    kl Q (rowScale r P) = kl Q P - klv r (rowSum P) := by
  unfold kl klv
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hs := rowSum_pos hP i
  have e : ∀ j, Q i j * log (Q i j / rowScale r P i j) =
      Q i j * log (Q i j / P i j) - Q i j * log (r i / rowSum P i) := by
    intro j
    unfold rowScale
    rw [div_mul_eq_div_div, log_div (div_pos (hQ i j) (hP i j)).ne'
      (div_pos (hr i) hs).ne', mul_sub]
  simp_rw [e]
  rw [sum_sub_distrib, ← sum_mul]
  congr 2
  rw [← hQr]; rfl

/-- **Pythagorean identity for column scaling.** -/
theorem kl_colScale [Nonempty ι] {P Q : ι → κ → ℝ} (hP : Pos P) (hQ : Pos Q) {c : κ → ℝ}
    (hc : ∀ j, 0 < c j) (hQc : colSum Q = c) :
    kl Q (colScale c P) = kl Q P - klv c (colSum P) := by
  unfold kl klv
  rw [sum_comm, sum_comm (f := fun i j => Q i j * log (Q i j / P i j)), ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hs := colSum_pos hP j
  have e : ∀ i, Q i j * log (Q i j / colScale c P i j) =
      Q i j * log (Q i j / P i j) - Q i j * log (c j / colSum P j) := by
    intro i
    unfold colScale
    rw [div_mul_eq_div_div, log_div (div_pos (hQ i j) (hP i j)).ne'
      (div_pos (hc j) hs).ne', mul_sub]
  simp_rw [e]
  rw [sum_sub_distrib, ← sum_mul]
  congr 2
  rw [← hQc]; rfl

/-- **Gibbs' inequality.** -/
theorem klv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ} (hp : ∀ a, 0 < p a)
    (hq : ∀ a, 0 < q a) (hsum : ∑ a, p a = ∑ a, q a) : 0 ≤ klv p q := by
  unfold klv
  have h : ∀ a, p a - q a ≤ p a * log (p a / q a) := by
    intro a
    have := log_le_sub_one_of_pos (div_pos (hq a) (hp a))
    rw [log_div (hq a).ne' (hp a).ne'] at this
    rw [log_div (hp a).ne' (hq a).ne']
    have hpa := hp a
    have : p a * (log (q a) - log (p a)) ≤ p a * (q a / p a - 1) :=
      mul_le_mul_of_nonneg_left this hpa.le
    have e : p a * (q a / p a - 1) = q a - p a := by field_simp
    have e2 : p a * (log (p a) - log (q a)) = -(p a * (log (q a) - log (p a))) := by ring
    rw [e2]
    linarith
  calc (0 : ℝ) = ∑ a, (p a - q a) := by rw [sum_sub_distrib, hsum, sub_self]
    _ ≤ _ := sum_le_sum fun a _ => h a

/-- Relative entropy of matrices is nonnegative when the totals agree. -/
theorem kl_nonneg {P Q : ι → κ → ℝ} (hP : Pos P) (hQ : Pos Q)
    (hsum : ∑ i, ∑ j, Q i j = ∑ i, ∑ j, P i j) : 0 ≤ kl Q P := by
  have := klv_nonneg (p := fun x : ι × κ => Q x.1 x.2) (q := fun x => P x.1 x.2)
    (fun x => hQ _ _) (fun x => hP _ _) (by
      simp only [Fintype.sum_prod_type]; exact hsum)
  unfold klv at this
  unfold kl
  simpa only [Fintype.sum_prod_type] using this

variable (r : ι → ℝ) (c : κ → ℝ)

/-- The Sinkhorn iterates (one full row-then-column sweep per step). -/
noncomputable def iter (P₀ : ι → κ → ℝ) : ℕ → ι → κ → ℝ
  | 0 => P₀
  | k + 1 => colScale c (rowScale r (iter P₀ k))

variable {r c}

theorem pos_iter [Nonempty ι] [Nonempty κ] {P₀ : ι → κ → ℝ} (hP₀ : Pos P₀)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (k : ℕ) : Pos (iter r c P₀ k) := by
  induction k with
  | zero => exact hP₀
  | succ k ih => exact pos_colScale (pos_rowScale ih hr) hc

/-- **One Sinkhorn sweep decreases the divergence to every feasible coupling.** -/
theorem kl_step [Nonempty ι] [Nonempty κ] {P Q : ι → κ → ℝ} (hP : Pos P) (hQ : Pos Q)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hQr : rowSum Q = r) (hQc : colSum Q = c) :
    kl Q (colScale c (rowScale r P)) =
      kl Q P - (klv r (rowSum P) + klv c (colSum (rowScale r P))) := by
  rw [kl_colScale (pos_rowScale hP hr) hQ hc hQc, kl_rowScale hP hQ hr hQr]
  ring

/-- **Summable marginal errors.** -/
theorem sum_kl_le [Nonempty ι] [Nonempty κ] {P₀ Q : ι → κ → ℝ} (hP₀ : Pos P₀) (hQ : Pos Q)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hQr : rowSum Q = r) (hQc : colSum Q = c)
    (K : ℕ) :
    ∑ k ∈ range K, (klv r (rowSum (iter r c P₀ k)) +
      klv c (colSum (rowScale r (iter r c P₀ k)))) = kl Q P₀ - kl Q (iter r c P₀ K) := by
  induction K with
  | zero => simp [iter]
  | succ K ih =>
    rw [sum_range_succ, ih]
    have := kl_step (pos_iter hP₀ hr hc K) hQ hr hc hQr hQc
    change _ = kl Q P₀ - kl Q (colScale c (rowScale r (iter r c P₀ K)))
    rw [this]; ring

/-- After at least one sweep, the iterates have the same total mass as `Q`. -/
theorem kl_iter_nonneg [Nonempty ι] [Nonempty κ] {P₀ Q : ι → κ → ℝ} (hP₀ : Pos P₀)
    (hQ : Pos Q) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (hQc : colSum Q = c) (K : ℕ) :
    0 ≤ kl Q (iter r c P₀ (K + 1)) := by
  refine kl_nonneg (pos_iter hP₀ hr hc _) hQ ?_
  have h := colSum_colScale (pos_rowScale (pos_iter hP₀ hr hc K) hr) c
  have e1 : ∑ i, ∑ j, Q i j = ∑ j, colSum Q j := by unfold colSum; rw [sum_comm]
  have e2 : ∑ i, ∑ j, iter r c P₀ (K + 1) i j = ∑ j, colSum (iter r c P₀ (K + 1)) j := by
    unfold colSum; rw [sum_comm]
  rw [e1, e2, hQc]
  change _ = ∑ j, colSum (colScale c (rowScale r (iter r c P₀ K))) j
  rw [h]

end Sinkhorn

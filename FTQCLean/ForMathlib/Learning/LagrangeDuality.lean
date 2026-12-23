/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Lagrangian duality, saddle points and the KKT conditions

Consider the inequality-constrained problem `minimize f x subject to g i x ≤ 0` for finitely many
constraints `i : ι`. Its Lagrangian is `L x λ = f x + ∑ᵢ λᵢ gᵢ x` for multipliers `λ ≥ 0`.

* `Lagrange.lagr_le`: `L x λ ≤ f x` for feasible `x` and `λ ≥ 0`.
* `Lagrange.weak_duality`: every lower bound of `L (·) λ` with `λ ≥ 0` is a lower bound
  on the optimal value.
* Saddle points: if `(x, λ)` is a saddle point of `L`, then
  `Lagrange.IsSaddle.feasible` (`x` is feasible),
  `Lagrange.IsSaddle.compl_slack` (complementary slackness `λᵢ gᵢ x = 0`),
  `Lagrange.IsSaddle.optimal` (`x` is optimal) and
  `Lagrange.IsSaddle.dual_optimal` (`λ` is dual optimal with zero duality gap).
* `Lagrange.kkt_sufficient`: for convex differentiable data, a point satisfying the
  **Karush–Kuhn–Tucker conditions** (primal and dual feasibility, complementary slackness and
  stationarity `∇f + ∑ λᵢ ∇gᵢ = 0`) is a global minimiser; `Lagrange.kkt_saddle` shows it is a
  saddle point of the Lagrangian.

Convexity and differentiability enter only through the first-order inequalities
`f z ≥ f x + ⟨∇f x, z - x⟩`, which are taken as hypotheses.

## References

* W. Karush, *Minima of functions of several variables with inequalities as side conditions*,
  M.Sc. thesis, Univ. Chicago (1939).
* H. W. Kuhn, A. W. Tucker, *Nonlinear programming*, Proc. 2nd Berkeley Symp. (1951).
* S. Boyd, L. Vandenberghe, *Convex Optimization*, Cambridge (2004), §5.
-/

open Finset

namespace Lagrange

variable {X ι : Type*} [Fintype ι] (f : X → ℝ) (g : ι → X → ℝ)

/-- Feasibility. -/
def Feasible (x : X) : Prop := ∀ i, g i x ≤ 0

/-- The Lagrangian. -/
def L (x : X) (l : ι → ℝ) : ℝ := f x + ∑ i, l i * g i x

variable {f g}

theorem lagr_le {x : X} (hx : Feasible g x) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) :
    L f g x l ≤ f x := by
  unfold L
  have : ∑ i, l i * g i x ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hl i) (hx i)
  linarith

/-- **Weak duality.** -/
theorem weak_duality {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) {d : ℝ} (hd : ∀ z, d ≤ L f g z l)
    {x : X} (hx : Feasible g x) : d ≤ f x :=
  (hd x).trans (lagr_le hx hl)

/-- A saddle point of the Lagrangian over `X × ℝ≥0^ι`. -/
structure IsSaddle (f : X → ℝ) (g : ι → X → ℝ) (x : X) (l : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ l i
  min_x : ∀ z, L f g x l ≤ L f g z l
  max_l : ∀ m : ι → ℝ, (∀ i, 0 ≤ m i) → L f g x m ≤ L f g x l

variable {x : X} {l : ι → ℝ}

theorem IsSaddle.feasible (h : IsSaddle f g x l) : Feasible g x := by
  classical
  intro i
  have := h.max_l (l + Pi.single i 1) fun j => by
    simp only [Pi.add_apply]
    exact add_nonneg (h.nonneg j) (by rw [Pi.single_apply]; split_ifs <;> norm_num)
  unfold L at this
  simp only [Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at this
  linarith

theorem IsSaddle.sum_eq_zero (h : IsSaddle f g x l) : ∑ i, l i * g i x = 0 := by
  classical
  have h0 := h.max_l 0 fun _ => le_rfl
  unfold L at h0
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h0
  have : ∑ i, l i * g i x ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h.nonneg i) (h.feasible i)
  linarith

/-- **Complementary slackness.** -/
theorem IsSaddle.compl_slack (h : IsSaddle f g x l) (i : ι) : l i * g i x = 0 := by
  classical
  have hle : ∀ j ∈ univ, l j * g j x ≤ 0 := fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (h.nonneg j) (h.feasible j)
  have := (sum_eq_zero_iff_of_nonpos hle).1 h.sum_eq_zero i (mem_univ i)
  exact this

theorem IsSaddle.lagr_eq (h : IsSaddle f g x l) : L f g x l = f x := by
  unfold L; rw [h.sum_eq_zero, add_zero]

/-- **Saddle points are optimal.** -/
theorem IsSaddle.optimal (h : IsSaddle f g x l) {z : X} (hz : Feasible g z) : f x ≤ f z := by
  rw [← h.lagr_eq]
  exact (h.min_x z).trans (lagr_le hz h.nonneg)

/-- **Zero duality gap**: the dual value at `l` equals `f x`, and no multiplier does better. -/
theorem IsSaddle.dual_optimal (h : IsSaddle f g x l) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {d : ℝ}
    (hd : ∀ z, d ≤ L f g z m) : d ≤ f x ∧ ∀ z, f x ≤ L f g z l := by
  refine ⟨(hd x).trans ((h.max_l m hm).trans h.lagr_eq.le), fun z => ?_⟩
  rw [← h.lagr_eq]; exact h.min_x z

section KKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {g : ι → E → ℝ} {x : E} {l : ι → ℝ} {df : E} {dg : ι → E}

/-- Under the KKT conditions `x` minimises `L (·) l`. -/
theorem kkt_min (hf : ∀ z, f x + inner ℝ df (z - x) ≤ f z)
    (hg : ∀ i z, g i x + inner ℝ (dg i) (z - x) ≤ g i z) (hl : ∀ i, 0 ≤ l i)
    (hcs : ∀ i, l i * g i x = 0) (hstat : df + ∑ i, l i • dg i = 0) (z : E) :
    f x ≤ L f g z l := by
  unfold L
  have h1 : ∑ i, l i * (g i x + inner ℝ (dg i) (z - x)) ≤ ∑ i, l i * g i z :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i z) (hl i)
  have h2 : ∑ i, l i * (g i x + inner ℝ (dg i) (z - x)) =
      inner ℝ (∑ i, l i • dg i) (z - x) := by
    rw [sum_inner]
    exact sum_congr rfl fun i _ => by rw [mul_add, hcs i, zero_add, real_inner_smul_left]
  have h3 : inner ℝ df (z - x) + inner ℝ (∑ i, l i • dg i) (z - x) = 0 := by
    rw [← inner_add_left, hstat, inner_zero_left]
  linarith [hf z]

/-- **KKT conditions are sufficient for convex problems.** -/
theorem kkt_sufficient (hf : ∀ z, f x + inner ℝ df (z - x) ≤ f z)
    (hg : ∀ i z, g i x + inner ℝ (dg i) (z - x) ≤ g i z) (hl : ∀ i, 0 ≤ l i)
    (hcs : ∀ i, l i * g i x = 0) (hstat : df + ∑ i, l i • dg i = 0) {z : E}
    (hz : Feasible g z) : f x ≤ f z :=
  (kkt_min hf hg hl hcs hstat z).trans (lagr_le hz hl)

/-- **KKT points are saddle points of the Lagrangian.** -/
theorem kkt_saddle (hf : ∀ z, f x + inner ℝ df (z - x) ≤ f z)
    (hg : ∀ i z, g i x + inner ℝ (dg i) (z - x) ≤ g i z) (hx : Feasible g x)
    (hl : ∀ i, 0 ≤ l i) (hcs : ∀ i, l i * g i x = 0) (hstat : df + ∑ i, l i • dg i = 0) :
    IsSaddle f g x l := by
  have hLx : L f g x l = f x := by
    unfold L; rw [sum_eq_zero fun i _ => hcs i, add_zero]
  exact ⟨hl, fun z => hLx ▸ kkt_min hf hg hl hcs hstat z, fun m hm => hLx ▸ lagr_le hx hm⟩

end KKT

end Lagrange

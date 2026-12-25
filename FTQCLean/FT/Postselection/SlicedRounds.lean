/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.MemorylessPostselection

/-!
# Good rounds that depend on the logical slice

In `MemorylessPostselection.memoryless_bound` a good round acts as `S ⊗ 1`: the same graded
operator on every logical basis vector. A cultivation check does not have this form. In the
magic basis its ideal accepted part keeps the magic state and erases the orthogonal one.
This file sets up good rounds that are **diagonal in a fixed logical basis**, with a graded
operator `S i` on the slice `i`, and the estimates for the slices that are erased.

* `SlicedRounds.sliceOp`: the operator `⊕_i T i` on `ℓ²(κ) ⊗ A`. It has norm at most `M` if
  every `T i` does (`norm_sliceOp_le`).
* `SlicedRounds.sliceR`, `SlicedRounds.slice_run_sliceR`: a slice-diagonal round runs each
  slice by its own operator.
* `SlicedRounds.Killed`: a round whose blocks are all small, the weight-`0` block included.
  This is the round on an erased slice.
* `SlicedRounds.l1_act_le_of_killed`: a killed round shrinks the `ℓ¹` sum of the sector norms
  by `1/3`.
* `SlicedRounds.pow_le_norm_run`: under good rounds the no-syndrome amplitude of `e₀` decays
  at most like `(15/16)^m`.

These are the two estimates behind the intended bound. A killed slice fed at round `k` has, at
round `n`, `ℓ¹` size at most `(1/3)^(n-k)` times its input. That is `(16/45)^(n-k)` times the
decay `(15/16)^(n-k)` allowed for the ideal run, so logical errors on erased slices should
not accumulate over rounds. The bound itself, with the graded cone under dominance of the
`i₀` slice, is not proved here.
-/

open Finset GradedCone GradedContraction GradedLeakage MemorylessPostselection

namespace SlicedRounds

/-! ### Slice-diagonal operators -/

section SliceOp

variable {κ : Type*} [Fintype κ] {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

theorem sliceOp_bound (T : κ → A →L[ℂ] B) {M : ℝ} (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M)
    (X : PiLp 2 fun _ : κ => A) :
    ‖(WithLp.toLp 2 fun i => T i (X i) : PiLp 2 fun _ : κ => B)‖ ≤ M * ‖X‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [PiLp.toLp_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))) 2

/-- **The slice-diagonal operator** `⊕_i T i`. -/
noncomputable def sliceOp (T : κ → A →L[ℂ] B) :
    PiLp 2 (fun _ : κ => A) →L[ℂ] PiLp 2 (fun _ : κ => B) :=
  LinearMap.mkContinuous
    { toFun := fun X => WithLp.toLp 2 fun i => T i (X i)
      map_add' := fun X Y => by ext i; simp
      map_smul' := fun c X => by ext i; simp }
    (∑ i, ‖T i‖) fun X => sliceOp_bound T (sum_nonneg fun i _ => norm_nonneg _)
      (fun i => single_le_sum (f := fun i => ‖T i‖) (fun i _ => norm_nonneg _) (mem_univ i)) X

theorem sliceOp_apply (T : κ → A →L[ℂ] B) (X : PiLp 2 fun _ : κ => A) (i : κ) :
    sliceOp T X i = T i (X i) := rfl

/-- **The norm of a slice-diagonal operator** is at most the bound on its slices. -/
theorem norm_sliceOp_le (T : κ → A →L[ℂ] B) {M : ℝ} (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M) :
    ‖sliceOp T‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (sliceOp_bound T hM hT)

end SliceOp

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ w, NormedAddCommGroup (V w)]
  [∀ w, NormedSpace ℂ (V w)] {κ : Type*} [Fintype κ]

/-- A round with the graded operator `S i` on the logical slice `i`. -/
noncomputable def sliceR (S : κ → ∀ w' w : ι, V w →L[ℂ] V w') :
    ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w') :=
  fun w' w => sliceOp fun i => S i w' w

theorem slice_act_sliceR (S : κ → ∀ w' w : ι, V w →L[ℂ] V w')
    (X : ∀ w, PiLp 2 (fun _ : κ => V w)) (i : κ) :
    slice (act (sliceR S) X) i = act (S i) (slice X i) := by
  funext w'
  simp only [slice, act]
  rw [← PiLp.proj_apply (𝕜 := ℂ), map_sum]
  rfl

/-- **Each slice runs by its own operator.** -/
theorem slice_run_sliceR (S : ℕ → κ → ∀ w' w : ι, V w →L[ℂ] V w') (j : κ) :
    ∀ n i (X : ∀ w, PiLp 2 (fun _ : κ => V w)),
      slice (run (fun r => sliceR (S r)) i n X) j = run (fun r => S r j) i n (slice X j)
  | 0, _, _ => rfl
  | n + 1, i, X => by rw [run, run, slice_run_sliceR S j n, slice_act_sliceR]

omit [Fintype ι] in
/-- The same operator on every slice is `S ⊗ 1`. -/
theorem sliceR_const (S : ∀ w' w : ι, V w →L[ℂ] V w') :
    sliceR (fun _ : κ => S) = liftR S := rfl

/-! ### Killed rounds -/

/-- **A killed round**: every block is small, the weight-`0` block included. This is the good
part of a round on a slice that the ideal round erases. -/
structure Killed (wt : ι → ℕ) (η ρ : ℝ) (A : ∀ w' w : ι, V w →L[ℂ] V w') : Prop where
  off : ∀ w' w, w' ≠ w → ‖A w' w‖ ≤ η ^ Nat.dist (wt w) (wt w')
  diag : ∀ w, ‖A w w‖ ≤ ρ

omit [Fintype ι] in
/-- A slice-diagonal round of killed slices is killed. -/
theorem Killed.sliceR {wt : ι → ℕ} {η ρ : ℝ} (hη0 : 0 ≤ η) (hρ : 0 ≤ ρ)
    {S : κ → ∀ w' w : ι, V w →L[ℂ] V w'} (hS : ∀ i, Killed wt η ρ (S i)) :
    Killed wt η ρ (SlicedRounds.sliceR S) where
  off w' w h := norm_sliceOp_le _ (pow_nonneg hη0 _) fun i => (hS i).off w' w h
  diag w := norm_sliceOp_le _ hρ fun i => (hS i).diag w

/-- **A killed round shrinks the `ℓ¹` sum of the sector norms by `1/3`.** -/
theorem l1_act_le_of_killed {E : ι → Type*} [∀ w, NormedAddCommGroup (E w)]
    [∀ w, NormedSpace ℂ (E w)] {wt : ι → ℕ} (hwt : Function.Injective wt) {η ρ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 32) (hρ1 : ρ ≤ 1 / 4) {A : ∀ w' w : ι, E w →L[ℂ] E w'}
    (hoff : ∀ w' w, w' ≠ w → ‖A w' w‖ ≤ η ^ Nat.dist (wt w) (wt w'))
    (hdiag : ∀ w, ‖A w w‖ ≤ ρ) (x : ∀ w, E w) :
    ∑ w', ‖act A x w'‖ ≤ 1 / 3 * ∑ w, ‖x w‖ := by
  classical
  have hcol : ∀ w, ∑ w', ‖A w' w‖ ≤ 1 / 3 := fun w => by
    rw [← add_sum_erase _ _ (mem_univ w)]
    have h2 := sum_two_sided hwt hη0 (by linarith) hη0 (by linarith) w (fun w' => ‖A w' w‖)
      fun w' hw' => by
        have := hoff w' w hw'
        have hne : wt w' ≠ wt w := fun h => hw' (hwt h)
        split_ifs with h1 h2 h2
        · omega
        · rw [add_zero, show wt w - wt w' = Nat.dist (wt w) (wt w') by unfold Nat.dist; omega]
          exact this
        · rw [zero_add, show wt w' - wt w = Nat.dist (wt w) (wt w') by unfold Nat.dist; omega]
          exact this
        · omega
    have h3 : η / (1 - η) ≤ 1 / 31 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith [hdiag w]
  calc ∑ w', ‖act A x w'‖ ≤ ∑ w', ∑ w, ‖A w' w‖ * ‖x w‖ :=
        sum_le_sum fun w' _ => (norm_sum_le _ _).trans
          (sum_le_sum fun w _ => (A w' w).le_opNorm _)
    _ = ∑ w, (∑ w', ‖A w' w‖) * ‖x w‖ := by rw [sum_comm]; simp_rw [sum_mul]
    _ ≤ ∑ w, 1 / 3 * ‖x w‖ := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_right (hcol w) (norm_nonneg _)
    _ = _ := by rw [mul_sum]

/-! ### The ideal growth decays slowly -/


/-- **Under good rounds the no-syndrome amplitude of `e₀` decays at most like `(15/16)^m`.** -/
theorem pow_le_norm_run [DecidableEq ι] {wt : ι → ℕ} {w₀ : ι} {η ρ : ℝ} {e₀ : V w₀}
    {coord : V w₀ →L[ℂ] ℂ} (hs : Setting wt w₀ η ρ e₀ coord) {S : ℕ → ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : ∀ r, IsGood wt w₀ η ρ (S r)) (i m : ℕ) :
    (15 / 16 : ℝ) ^ m ≤ ‖run S i m (e0v e₀) w₀‖ := by
  have h := (run_inCone hs hS m i (e0v e₀) (e0v_inCone hs)).2.1
  rwa [show ‖e0v e₀ w₀‖ = 1 by simp [e0v, hs.norm_e₀], mul_one] at h

end SlicedRounds

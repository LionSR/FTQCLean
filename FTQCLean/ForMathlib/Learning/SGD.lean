/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.GradientDescent
import FTQCLean.ForMathlib.Learning.SampleCompression

/-!
# Stochastic gradient descent

Let `F = ∑ₐ r(a) fₐ` be an average of convex functions `fₐ : E → ℝ` with gradient fields
`gₐ`, for a probability distribution `r` on a finite index type `ι` (e.g. the empirical risk
of a finite training set). Stochastic gradient descent draws i.i.d. indices `a₀, a₁, … ~ r` and
updates `w_{t+1} = wₜ - η g_{aₜ}(wₜ)`.

**Theorem** (`SGD.expected_sub_le`). If `‖gₐ‖ ≤ G` everywhere, then for every comparator `u`
`E[∑_{t<T} (F(wₜ) - F(u))] ≤ ‖w₀ - u‖² / (2η) + η T G² / 2`. Equivalently, the averaged
iterate has expected suboptimality at most `‖w₀ - u‖²/(2ηT) + ηG²/2`, which is
`‖w₀ - u‖ G / √T` for the best `η`.

**Proof.** Pathwise, online gradient descent gives
`∑ₜ ⟪g_{aₜ}(wₜ), wₜ - u⟫ ≤ ‖w₀ - u‖²/(2η) + (η/2) ∑ₜ ‖g_{aₜ}(wₜ)‖²`
(`OnlineGradientDescent.regret_le`). The iterate `wₜ` depends only on `a₀, …, a_{t-1}`, so
integrating out `aₜ` (`SampleCompression.sum_iid_restrict`) turns `g_{aₜ}(wₜ)` into the full
gradient `∑ₐ r(a) gₐ(wₜ)` in expectation. Convexity of each `fₐ` then bounds `F(wₜ) - F(u)`.

## References

* H. Robbins and S. Monro, *A stochastic approximation method*, Ann. Math. Statist. 22 (1951).
* A. Nemirovski, A. Juditsky, G. Lan and A. Shapiro, *Robust stochastic approximation approach
  to stochastic programming*, SIAM J. Optim. 19 (2009).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Theorem 14.8.
-/

open Finset DiscreteEntropy

namespace SGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] (g : ι → E → E) (η : ℝ) (w₀ : E) {T : ℕ}

/-- The SGD iterates along the index sequence `x`. -/
noncomputable def iter (x : Fin T → ι) : ℕ → E
  | 0 => w₀
  | t + 1 => if h : t < T then iter x t - η • g (x ⟨t, h⟩) (iter x t) else iter x t

omit [Fintype ι] in
/-- The iterate `w_t` depends only on the indices `a₀, …, a_{t-1}`. -/
theorem iter_congr {x y : Fin T → ι} {t : ℕ} (hxy : ∀ j : Fin T, (j : ℕ) < t → x j = y j) :
    iter g η w₀ x t = iter g η w₀ y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun j hj => hxy j (Nat.lt_succ_of_lt hj)
    simp only [iter]
    split_ifs with h
    · rw [ih', hxy ⟨t, h⟩ (Nat.lt_succ_self t)]
    · exact ih'

omit [Fintype ι] in
/-- SGD along `x` is online gradient descent on the gradients it sees. -/
theorem iter_eq_ogd (x : Fin T → ι) (t : ℕ) :
    iter g η w₀ x t = OnlineGradientDescent.iter η
      (fun s => if h : s < T then g (x ⟨s, h⟩) (iter g η w₀ x s) else 0) w₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [iter, OnlineGradientDescent.iter]
    split_ifs with h
    · rw [← ih]
    · rw [← ih, smul_zero, sub_zero]

variable {r : ι → ℝ}

theorem prod_single {T : ℕ} (t : Fin T) (F : Fin T → ℝ) :
    ∏ j : {j : Fin T // ¬j ≠ t}, F j = F t :=
  (Fintype.prod_eq_single ⟨t, by simp⟩ fun j hj =>
    absurd (Subtype.ext (not_not.1 j.property)) hj).trans rfl

/-- **Unbiasedness**: integrating out the index `aₜ` turns the stochastic gradient into the
full gradient: `E[⟪g_{aₜ}(wₜ), wₜ - u⟫] = E[∑ₐ r(a) ⟪gₐ(wₜ), wₜ - u⟫]`. -/
theorem expected_inner [Nonempty ι] (hr1 : ∑ a, r a = 1) (u : E) (t : Fin T) :
    ∑ x : Fin T → ι, iid r x * inner ℝ (g (x t) (iter g η w₀ x t)) (iter g η w₀ x t - u) =
      ∑ x : Fin T → ι, iid r x *
        ∑ a, r a * inner ℝ (g a (iter g η w₀ x t)) (iter g η w₀ x t - u) := by
  classical
  set p : Fin T → Prop := fun j => j ≠ t
  set ext : ({j // p j} → ι) → Fin T → ι := fun y j =>
    if h : p j then y ⟨j, h⟩ else Classical.arbitrary ι
  set W : ({j // p j} → ι) → E := fun y => iter g η w₀ (ext y) t
  have hW : ∀ x : Fin T → ι, W (fun j => x j) = iter g η w₀ x t := by
    intro x
    refine iter_congr g η w₀ fun j hj => ?_
    have : p j := fun h => by rw [h] at hj; exact lt_irrefl _ hj
    simp [ext, this]
  set B : ({j // p j} → ι) → ι → ℝ := fun y a => inner ℝ (g a (W y)) (W y - u)
  have h := SampleCompression.sum_iid_restrict hr1 p (fun _ => 1) B
  simp only [one_mul] at h
  have hl : ∀ x : Fin T → ι, ∏ j : {j // ¬p j}, B (fun j => x j) (x j) =
      inner ℝ (g (x t) (iter g η w₀ x t)) (iter g η w₀ x t - u) := by
    intro x
    rw [prod_single t (fun j => B (fun j => x j) (x j))]
    simp only [B, hW]
  have hr : ∀ x : Fin T → ι, ∏ _j : {j // ¬p j}, ∑ b, r b * B (fun j => x j) b =
      ∑ a, r a * inner ℝ (g a (iter g η w₀ x t)) (iter g η w₀ x t - u) := by
    intro x
    rw [prod_single t (fun _ => ∑ b, r b * B (fun j => x j) b)]
    simp only [B, hW]
  simp only [hl, hr] at h
  exact h

/-- **SGD for convex finite sums.** -/
theorem expected_sub_le [Nonempty ι] (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1)
    {f : ι → E → ℝ} (hc : ∀ a, GradientDescent.Convex1 (f a) (g a)) {G : ℝ}
    (hG : ∀ a w, ‖g a w‖ ≤ G) (hη : 0 < η) (u : E) :
    ∑ x : Fin T → ι, iid r x * ∑ t ∈ range T,
        (∑ a, r a * f a (iter g η w₀ x t) - ∑ a, r a * f a u) ≤
      ‖w₀ - u‖ ^ 2 / (2 * η) + η / 2 * (T * G ^ 2) := by
  -- convexity: `F(w) - F(u) ≤ ∑ₐ r(a) ⟪gₐ(w), w - u⟫`
  have hconv : ∀ w : E, ∑ a, r a * f a w - ∑ a, r a * f a u ≤
      ∑ a, r a * inner ℝ (g a w) (w - u) := by
    intro w
    rw [← sum_sub_distrib]
    refine sum_le_sum fun a _ => ?_
    have h := hc a w u
    have : inner ℝ (g a w) (u - w) = -inner ℝ (g a w) (w - u) := by
      rw [← inner_neg_right, neg_sub]
    rw [this] at h
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (hr0 a)
  -- pathwise online gradient descent bound
  have hpath : ∀ x : Fin T → ι,
      ∑ t : Fin T, inner ℝ (g (x t) (iter g η w₀ x t)) (iter g η w₀ x t - u) ≤
        ‖w₀ - u‖ ^ 2 / (2 * η) + η / 2 * (T * G ^ 2) := by
    intro x
    set gs : ℕ → E := fun s => if h : s < T then g (x ⟨s, h⟩) (iter g η w₀ x s) else 0
    have h := OnlineGradientDescent.regret_le hη gs w₀ u T
    have hsum : ∑ t ∈ range T, inner ℝ (gs t) (OnlineGradientDescent.iter η gs w₀ t - u) =
        ∑ t : Fin T, inner ℝ (g (x t) (iter g η w₀ x t)) (iter g η w₀ x t - u) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun t _ => ?_
      rw [← iter_eq_ogd]
      simp [gs, t.isLt]
    have hg : ∑ t ∈ range T, ‖gs t‖ ^ 2 ≤ T * G ^ 2 := by
      calc ∑ t ∈ range T, ‖gs t‖ ^ 2 ≤ ∑ _t ∈ range T, G ^ 2 := by
            refine sum_le_sum fun t ht => ?_
            simp only [gs, mem_range.1 ht, ↓reduceDIte]
            exact pow_le_pow_left₀ (norm_nonneg _) (hG _ _) 2
        _ = T * G ^ 2 := by simp
    rw [hsum] at h
    linarith [mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ η / 2)]
  calc ∑ x : Fin T → ι, iid r x * ∑ t ∈ range T,
        (∑ a, r a * f a (iter g η w₀ x t) - ∑ a, r a * f a u)
      = ∑ x : Fin T → ι, iid r x * ∑ t : Fin T,
          (∑ a, r a * f a (iter g η w₀ x t) - ∑ a, r a * f a u) := by
        refine sum_congr rfl fun x _ => ?_
        congr 1
        exact (Fin.sum_univ_eq_sum_range (fun t =>
          ∑ a, r a * f a (iter g η w₀ x t) - ∑ a, r a * f a u) T).symm
    _ ≤ ∑ x : Fin T → ι, iid r x * ∑ t : Fin T,
          ∑ a, r a * inner ℝ (g a (iter g η w₀ x t)) (iter g η w₀ x t - u) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun t _ => hconv _) (iid_nonneg hr0 x)
    _ = ∑ t : Fin T, ∑ x : Fin T → ι, iid r x *
          ∑ a, r a * inner ℝ (g a (iter g η w₀ x t)) (iter g η w₀ x t - u) := by
        simp only [mul_sum]
        rw [sum_comm]
    _ = ∑ t : Fin T, ∑ x : Fin T → ι, iid r x *
          inner ℝ (g (x t) (iter g η w₀ x t)) (iter g η w₀ x t - u) :=
        sum_congr rfl fun t _ => (expected_inner g η w₀ hr1 u t).symm
    _ = ∑ x : Fin T → ι, iid r x *
          ∑ t : Fin T, inner ℝ (g (x t) (iter g η w₀ x t)) (iter g η w₀ x t - u) := by
        simp only [mul_sum]
        exact sum_comm
    _ ≤ ∑ x : Fin T → ι, iid r x * (‖w₀ - u‖ ^ 2 / (2 * η) + η / 2 * (T * G ^ 2)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpath x) (iid_nonneg hr0 x)
    _ = ‖w₀ - u‖ ^ 2 / (2 * η) + η / 2 * (T * G ^ 2) := by
        rw [← sum_mul, sum_iid hr1, one_mul]

end SGD

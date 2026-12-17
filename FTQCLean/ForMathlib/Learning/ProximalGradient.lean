/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.GradientDescent

/-!
# The proximal gradient method (ISTA) and projected gradient descent

We minimize a composite objective `F = f + h` over a set `C`, where `f` is convex and
`L`-smooth with gradient field `g` (as in `FTQCLean.ForMathlib.Learning.GradientDescent`) and `h`
is an arbitrary function, accessed only through a *proximal map* `P`. We record of `P` only its
optimality condition: `P y ∈ C` and, for all `z ∈ C`,
`h z ≥ h (P y) + L ⟪y - P y, z - P y⟫`,
which says that `L (y - P y)` is a subgradient of `h + ι_C` at `P y`. This holds for
`P y = argmin_{z ∈ C} h z + L/2 ‖z - y‖²` when `h` is convex and `C` is convex and closed.

The proximal gradient method is `x_{t+1} = P(x_t - g(x_t)/L)`.

**Theorem** (`ProximalGradient.sub_le`). If `x₀, u ∈ C` then for `T ≥ 1`
`F(x_T) - F(u) ≤ L ‖x₀ - u‖² / (2T)`.

Special cases:
* `C = E` and `h = λ ‖·‖₁` on `ℝⁿ`: `P` is soft thresholding and the method is ISTA, the basic
  algorithm for the lasso and compressed sensing (Daubechies–Defrise–De Mol 2004);
* `h = 0`: `P` is the metric projection onto `C` and the method is projected gradient descent
  (`ProximalGradient.projected_sub_le`).

**Proof.** The key inequality (`ProximalGradient.step_le`), valid for every `z ∈ C`, is
`F(x⁺) - F(z) ≤ L/2 (‖x - z‖² - ‖x⁺ - z‖²)`. Summing the telescope with `z = u` and using the
monotonicity `F(x_{t+1}) ≤ F(x_t)` (the case `z = x_t`) gives the rate.

## References

* A. Beck and M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*, SIAM J. Imaging Sci. 2 (2009), Lemma 2.3 and Theorem 3.1.
* A. Beck, *First-Order Methods in Optimization*, SIAM (2017), Chapter 10.
-/

open Finset GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace ProximalGradient

variable {f h : E → ℝ} {g : E → E} {L : ℝ} {C : Set E} {P : E → E}

/-- The optimality condition of a proximal map of `h + ι_C` with parameter `L`. -/
def IsProx (h : E → ℝ) (C : Set E) (L : ℝ) (P : E → E) : Prop :=
  ∀ y, P y ∈ C ∧ ∀ z ∈ C, h (P y) + L * inner ℝ (y - P y) (z - P y) ≤ h z

/-- The proximal gradient iterates. -/
noncomputable def iter (g : E → E) (L : ℝ) (P : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => P (iter g L P x₀ t - (1 / L) • g (iter g L P x₀ t))

/-- **The key inequality**: with `x⁺ = P(x - g(x)/L)` and any `z ∈ C`,
`F(x⁺) - F(z) ≤ L/2 (‖x - z‖² - ‖x⁺ - z‖²)`. -/
theorem step_le (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L) (hP : IsProx h C L P)
    (x : E) {z : E} (hz : z ∈ C) :
    f (P (x - (1 / L) • g x)) + h (P (x - (1 / L) • g x)) - (f z + h z) ≤
      L / 2 * (‖x - z‖ ^ 2 - ‖P (x - (1 / L) • g x) - z‖ ^ 2) := by
  set y := x - (1 / L) • g x
  set p := P y
  have h1 := hs x p
  have h2 := hc x z
  have h3 := (hP y).2 z hz
  -- express everything through `G = L (x - p)` and `g x`
  have hyp : y - p = (x - p) - (1 / L) • g x := by simp only [y]; abel
  rw [hyp, inner_sub_left, inner_smul_left] at h3
  simp only [RCLike.conj_to_real] at h3
  have hpx : p - x = -(x - p) := by abel
  have hzx : z - x = (z - p) - (x - p) := by abel
  rw [hpx, inner_neg_right] at h1
  rw [norm_neg] at h1
  rw [hzx, inner_sub_right] at h2
  have hxz : x - z = (x - p) + (p - z) := by abel
  have hpz : p - z = -(z - p) := by abel
  rw [hxz, norm_add_sq_real, hpz, norm_neg, inner_neg_right]
  have hL' : L * (1 / L) = 1 := by field_simp
  -- `L * (1/L) * ⟪g x, z - p⟫ = ⟪g x, z - p⟫`
  have e : L * (1 / L * inner ℝ (g x) (z - p)) = inner ℝ (g x) (z - p) := by
    rw [← mul_assoc, hL', one_mul]
  have e' : L * (inner ℝ (x - p) (z - p) - 1 / L * inner ℝ (g x) (z - p)) =
      L * inner ℝ (x - p) (z - p) - inner ℝ (g x) (z - p) := by
    rw [mul_sub, e]
  rw [e'] at h3
  change h p + _ ≤ _ at h3
  linarith

/-- **Monotonicity**: the objective does not increase along the iterates in `C`. -/
theorem iter_mono (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L) (hP : IsProx h C L P)
    {x₀ : E} (hx₀ : x₀ ∈ C) (t : ℕ) :
    f (iter g L P x₀ (t + 1)) + h (iter g L P x₀ (t + 1)) ≤
      f (iter g L P x₀ t) + h (iter g L P x₀ t) := by
  have hmem : iter g L P x₀ t ∈ C := by
    cases t with
    | zero => exact hx₀
    | succ t => exact (hP _).1
  have := step_le hL hc hs hP (iter g L P x₀ t) hmem
  change f (P _) + h (P _) ≤ _
  rw [sub_self, norm_zero] at this
  have : 0 ≤ ‖P (iter g L P x₀ t - (1 / L) • g (iter g L P x₀ t)) - iter g L P x₀ t‖ ^ 2 :=
    sq_nonneg _
  nlinarith

/-- **Convergence of the proximal gradient method**:
`F(x_T) - F(u) ≤ L ‖x₀ - u‖² / (2T)` for `x₀, u ∈ C` and `T ≥ 1`. -/
theorem sub_le (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L) (hP : IsProx h C L P)
    {x₀ u : E} (hx₀ : x₀ ∈ C) (hu : u ∈ C) {T : ℕ} (hT : 0 < T) :
    f (iter g L P x₀ T) + h (iter g L P x₀ T) - (f u + h u) ≤ L * ‖x₀ - u‖ ^ 2 / (2 * T) := by
  set F := fun x => f x + h x
  have hstep : ∀ t, F (iter g L P x₀ (t + 1)) - F u ≤
      L / 2 * (‖iter g L P x₀ t - u‖ ^ 2 - ‖iter g L P x₀ (t + 1) - u‖ ^ 2) := fun t =>
    step_le hL hc hs hP (iter g L P x₀ t) hu
  have htel : ∀ n, ∑ t ∈ range n, (F (iter g L P x₀ (t + 1)) - F u) ≤
      L / 2 * (‖x₀ - u‖ ^ 2 - ‖iter g L P x₀ n - u‖ ^ 2) := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      rw [sum_range_succ]
      linarith [hstep n]
  have hanti : Antitone fun t => F (iter g L P x₀ t) :=
    antitone_nat_of_succ_le fun t => iter_mono hL hc hs hP hx₀ t
  have hmono : ∑ t ∈ range T, (F (iter g L P x₀ T) - F u) ≤
      ∑ t ∈ range T, (F (iter g L P x₀ (t + 1)) - F u) :=
    sum_le_sum fun t ht => by
      have := hanti (Nat.succ_le_of_lt (mem_range.1 ht))
      simp only at this
      linarith
  rw [sum_const, card_range, nsmul_eq_mul] at hmono
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [le_div_iff₀ (by positivity)]
  have h0 : 0 ≤ ‖iter g L P x₀ T - u‖ ^ 2 := sq_nonneg _
  have := htel T
  simp only [F] at this hmono
  nlinarith

/-- A projection onto `C`: `P y ∈ C` and `⟪y - P y, z - P y⟫ ≤ 0` for all `z ∈ C`. -/
def IsProj (C : Set E) (P : E → E) : Prop :=
  ∀ y, P y ∈ C ∧ ∀ z ∈ C, inner ℝ (y - P y) (z - P y) ≤ 0

theorem isProx_of_isProj (hL : 0 < L) (hP : IsProj C P) : IsProx (fun _ => 0) C L P :=
  fun y => ⟨(hP y).1, fun z hz => by
    have := (hP y).2 z hz
    nlinarith⟩

/-- **Projected gradient descent**: for `x₀, u ∈ C`,
`f(x_T) - f(u) ≤ L ‖x₀ - u‖² / (2T)`. -/
theorem projected_sub_le (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L)
    (hP : IsProj C P) {x₀ u : E} (hx₀ : x₀ ∈ C) (hu : u ∈ C) {T : ℕ} (hT : 0 < T) :
    f (iter g L P x₀ T) - f u ≤ L * ‖x₀ - u‖ ^ 2 / (2 * T) := by
  simpa using sub_le (h := fun _ => 0) hL hc hs (isProx_of_isProj hL hP) hx₀ hu hT

end ProximalGradient

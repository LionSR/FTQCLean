/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.ProximalGradient

/-!
# Accelerated proximal gradient (FISTA): the `O(1/T²)` rate for composite objectives

We minimize `F = f + h` over a convex set `C`, where `f` is convex and `L`-smooth with gradient
field `g` and `h` is convex on `C`. For each parameter `c > 0`, `P c` is a proximal map of
`h + ι_C` with parameter `c` (`ProximalGradient.IsProx`).

The accelerated method (Tseng's form of FISTA, due to Auslender–Teboulle) keeps `xₜ, zₜ ∈ C`,
starting from `x₀ = z₀`, and with `θₜ = 2/(t + 2)` sets
* `yₜ = (1 - θₜ) xₜ + θₜ zₜ`,
* `zₜ₊₁ = P_{θₜ L}(zₜ - g(yₜ)/(θₜ L))` (a proximal step of length `1/(θₜ L)`),
* `xₜ₊₁ = (1 - θₜ) xₜ + θₜ zₜ₊₁`.

**Theorem** (`FISTA.sub_le`; Nesterov 1983, Beck–Teboulle 2009, Tseng 2008). If `u` minimizes
`F` over `C`, then for `T ≥ 1`, `F(x_T) - F(u) ≤ 2 L ‖x₀ - u‖² / (T + 1)²`.

With `h = λ ‖·‖₁` this is the accelerated algorithm for the lasso; with `h = 0` it is
accelerated projected gradient descent.

**Proof.** The one-step inequality (`FISTA.step_le`) is
`F(x⁺) - F(u) ≤ (1 - θ)(F(x) - F(u)) + θ² L/2 (‖z - u‖² - ‖z⁺ - u‖²)`. It combines smoothness
at `y` (with `x⁺ - y = θ (z⁺ - z)`), convexity of `f` at `x` and `u`, convexity of `h` along
`[x, z⁺]`, and the prox inequality at `z⁺`; the gradient terms cancel because
`y = (1 - θ) x + θ z`. The potential argument is that of `Nesterov.potential_le`.

## References

* A. Beck and M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*, SIAM J. Imaging Sci. 2 (2009).
* P. Tseng, *On accelerated proximal gradient methods for convex-concave optimization*,
  preprint (2008), Algorithm 1.
* A. Auslender and M. Teboulle, *Interior gradient and proximal methods for convex and conic
  optimization*, SIAM J. Optim. 16 (2006).
-/

open Finset GradientDescent ProximalGradient

namespace FISTA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {g : E → E} {L : ℝ} {C : Set E} {P : ℝ → E → E}

/-- Convexity of `h` along segments of `C`. -/
def ConvexOn' (h : E → ℝ) (C : Set E) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    (1 - θ) • x + θ • y ∈ C ∧ h ((1 - θ) • x + θ • y) ≤ (1 - θ) * h x + θ * h y

/-- **The one-step inequality** of the accelerated proximal method. -/
theorem step_le (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L) (hh : ConvexOn' h C)
    (hP : ∀ c > 0, IsProx h C c (P c)) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {x z u : E}
    (hx : x ∈ C) (hu : u ∈ C) :
    let y := (1 - θ) • x + θ • z
    let z' := P (θ * L) (z - (1 / (θ * L)) • g y)
    f ((1 - θ) • x + θ • z') + h ((1 - θ) • x + θ • z') - (f u + h u) ≤
      (1 - θ) * (f x + h x - (f u + h u)) + θ ^ 2 * L / 2 * (‖z - u‖ ^ 2 - ‖z' - u‖ ^ 2) := by
  intro y z'
  set G := g y
  have hθL : 0 < θ * L := mul_pos hθ0 hL
  obtain ⟨hz'C, hprox⟩ := hP (θ * L) hθL (z - (1 / (θ * L)) • G)
  have hpu := hprox u hu
  -- the new point and its relation to `y`
  set x' := (1 - θ) • x + θ • z'
  have hxy : x' - y = θ • (z' - z) := by
    simp only [x', y, smul_sub]; abel
  -- smoothness at `y`
  have h1 := hs y x'
  rw [hxy, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0, mul_pow] at h1
  -- convexity of `f` at `x` and `u`
  have h2 := hc y x
  have h3 := hc y u
  change f y + inner ℝ G (x - y) ≤ f x at h2
  change f y + inner ℝ G (u - y) ≤ f u at h3
  -- convexity of `h` along `[x, z']`
  have h4 := (hh x hx z' hz'C θ hθ0.le hθ1).2
  -- the prox inequality at `z'`
  have hpre : z - (1 / (θ * L)) • G - z' = (z - z') - (1 / (θ * L)) • G := by abel
  rw [hpre, inner_sub_left, inner_smul_left] at hpu
  simp only [RCLike.conj_to_real] at hpu
  have e1 : θ * L * (inner ℝ (z - z') (u - z') - 1 / (θ * L) * inner ℝ G (u - z')) =
      θ * L * inner ℝ (z - z') (u - z') - inner ℝ G (u - z') := by
    rw [mul_sub, ← mul_assoc, mul_one_div_cancel hθL.ne', one_mul]
  rw [e1] at hpu
  change h z' + _ ≤ _ at hpu
  -- the three-point identity
  have e2 : ‖z' - z‖ ^ 2 - 2 * inner ℝ (z - z') (u - z') = ‖z - u‖ ^ 2 - ‖z' - u‖ ^ 2 := by
    have : z - u = (z - z') + (z' - u) := by abel
    rw [this, norm_add_sq_real]
    have : u - z' = -(z' - u) := by abel
    rw [this, inner_neg_right]
    have : z' - z = -(z - z') := by abel
    rw [this, norm_neg]
    ring
  have h2' := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hθ1)
  have h3' := mul_le_mul_of_nonneg_left h3 hθ0.le
  have hpu' := mul_le_mul_of_nonneg_left hpu hθ0.le
  -- the gradient terms cancel since `y = (1 - θ) x + θ z`
  have e4 : θ * inner ℝ G (z' - z) - (1 - θ) * inner ℝ G (x - y) - θ * inner ℝ G (u - y) +
      θ * inner ℝ G (u - z') = 0 := by
    have hy : inner ℝ G y = (1 - θ) * inner ℝ G x + θ * inner ℝ G z := by
      simp only [y, inner_add_right, inner_smul_right]
    simp only [inner_sub_right, hy]
    ring
  have e5 : θ ^ 2 * L / 2 * (‖z - u‖ ^ 2 - ‖z' - u‖ ^ 2) =
      L / 2 * (θ ^ 2 * ‖z' - z‖ ^ 2) - θ * (θ * L * inner ℝ (z - z') (u - z')) := by
    rw [← e2]; ring
  rw [e5]
  change f x' ≤ f y + θ * inner ℝ G (z' - z) + _ at h1
  linear_combination h1 + h2' + h3' + h4 + hpu' + e4

/-- The accelerated proximal iterates `(xₜ, zₜ)`. -/
noncomputable def iter (g : E → E) (L : ℝ) (P : ℝ → E → E) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | t + 1 =>
    let p := iter g L P x₀ t
    let θ : ℝ := 2 / ((t : ℝ) + 2)
    let z' := P (θ * L) (p.2 - (1 / (θ * L)) • g ((1 - θ) • p.1 + θ • p.2))
    ((1 - θ) • p.1 + θ • z', z')

theorem iter_mem (hL : 0 < L) (hh : ConvexOn' h C) (hP : ∀ c > 0, IsProx h C c (P c))
    {x₀ : E} (hx₀ : x₀ ∈ C) (t : ℕ) :
    (iter g L P x₀ t).1 ∈ C ∧ (iter g L P x₀ t).2 ∈ C := by
  induction t with
  | zero => exact ⟨hx₀, hx₀⟩
  | succ t ih =>
    have hθ0 : (0 : ℝ) < 2 / ((t : ℝ) + 2) := by positivity
    have hθ1 : 2 / ((t : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    set θ : ℝ := 2 / ((t : ℝ) + 2)
    have hz := (hP _ (mul_pos hθ0 hL) ((iter g L P x₀ t).2 - (1 / (θ * L)) •
      g ((1 - θ) • (iter g L P x₀ t).1 + θ • (iter g L P x₀ t).2))).1
    exact ⟨(hh _ ih.1 _ hz _ hθ0.le hθ1).1, hz⟩

/-- **The potential bound**: for every `T`,
`(T + 2)²/4 · (F(x_{T+1}) - F(u)) + L/2 ‖z_{T+1} - u‖² ≤ L/2 ‖x₀ - u‖²`. -/
theorem potential_le (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L)
    (hh : ConvexOn' h C) (hP : ∀ c > 0, IsProx h C c (P c)) {u : E} (huC : u ∈ C)
    (hu : ∀ y ∈ C, f u + h u ≤ f y + h y) {x₀ : E} (hx₀ : x₀ ∈ C) (T : ℕ) :
    ((T : ℝ) + 2) ^ 2 / 4 * (f (iter g L P x₀ (T + 1)).1 + h (iter g L P x₀ (T + 1)).1 -
      (f u + h u)) + L / 2 * ‖(iter g L P x₀ (T + 1)).2 - u‖ ^ 2 ≤ L / 2 * ‖x₀ - u‖ ^ 2 := by
  induction T with
  | zero =>
    have hstep := step_le (z := x₀) hL hc hs hh hP (θ := 2 / ((0 : ℕ) + 2 : ℝ)) (by norm_num)
      (by norm_num) hx₀ huC
    simp only [iter] at hstep ⊢
    norm_num at hstep ⊢
    linarith
  | succ T ih =>
    set θ : ℝ := 2 / (((T + 1 : ℕ) : ℝ) + 2)
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast
      linarith
    have hmem := iter_mem hL hh hP hx₀ (T + 1) (g := g)
    have hstep := step_le hL hc hs hh hP hθ0 hθ1 (z := (iter g L P x₀ (T + 1)).2) hmem.1 huC
    have hx : (iter g L P x₀ (T + 1 + 1)).1 = (1 - θ) • (iter g L P x₀ (T + 1)).1 + θ •
        P (θ * L) ((iter g L P x₀ (T + 1)).2 - (1 / (θ * L)) •
          g ((1 - θ) • (iter g L P x₀ (T + 1)).1 + θ • (iter g L P x₀ (T + 1)).2)) := rfl
    have hz : (iter g L P x₀ (T + 1 + 1)).2 = P (θ * L) ((iter g L P x₀ (T + 1)).2 -
        (1 / (θ * L)) • g ((1 - θ) • (iter g L P x₀ (T + 1)).1 +
          θ • (iter g L P x₀ (T + 1)).2)) := rfl
    simp only at hstep
    rw [← hx, ← hz] at hstep
    set a := f (iter g L P x₀ (T + 1)).1 + h (iter g L P x₀ (T + 1)).1 - (f u + h u)
    set b := f (iter g L P x₀ (T + 1 + 1)).1 + h (iter g L P x₀ (T + 1 + 1)).1 - (f u + h u)
    set p := ‖(iter g L P x₀ (T + 1)).2 - u‖ ^ 2
    set q := ‖(iter g L P x₀ (T + 1 + 1)).2 - u‖ ^ 2
    have ha : 0 ≤ a := sub_nonneg.2 (hu _ hmem.1)
    have hθ : θ * ((T : ℝ) + 3) = 2 := by
      simp only [θ]
      push_cast
      field_simp
      ring
    have hmul : ((T : ℝ) + 3) ^ 2 / 4 * b + L / 2 * q ≤
        ((T : ℝ) + 3) ^ 2 / 4 * ((1 - θ) * a) + L / 2 * p := by
      have h' := mul_le_mul_of_nonneg_left hstep
        (by positivity : (0 : ℝ) ≤ ((T : ℝ) + 3) ^ 2 / 4)
      have e : ((T : ℝ) + 3) ^ 2 / 4 * (θ ^ 2 * L / 2 * (p - q)) = L / 2 * (p - q) := by
        have : ((T : ℝ) + 3) ^ 2 * θ ^ 2 = 4 := by rw [← mul_pow, mul_comm, hθ]; norm_num
        linear_combination (L / 8 * (p - q)) * this
      rw [mul_add, e] at h'
      linarith
    have hcoef : ((T : ℝ) + 3) ^ 2 / 4 * (1 - θ) ≤ ((T : ℝ) + 2) ^ 2 / 4 := by
      have : ((T : ℝ) + 3) ^ 2 / 4 * (1 - θ) = ((T : ℝ) + 3) * ((T : ℝ) + 1) / 4 := by
        have h3 : ((T : ℝ) + 3) * θ = 2 := by linarith [hθ]
        linear_combination (-((T : ℝ) + 3) / 4) * h3
      rw [this]
      nlinarith
    have : ((T : ℝ) + 3) ^ 2 / 4 * ((1 - θ) * a) ≤ ((T : ℝ) + 2) ^ 2 / 4 * a := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef ha
    push_cast
    rw [show (T : ℝ) + 1 + 2 = T + 3 by ring]
    linarith

/-- **FISTA's `O(1/T²)` rate**: if `u` minimizes `F = f + h` over `C`, then for `T ≥ 1`
`F(x_T) - F(u) ≤ 2 L ‖x₀ - u‖² / (T + 1)²`. -/
theorem sub_le (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L) (hh : ConvexOn' h C)
    (hP : ∀ c > 0, IsProx h C c (P c)) {u : E} (huC : u ∈ C)
    (hu : ∀ y ∈ C, f u + h u ≤ f y + h y) {x₀ : E} (hx₀ : x₀ ∈ C) {T : ℕ} (hT : 1 ≤ T) :
    f (iter g L P x₀ T).1 + h (iter g L P x₀ T).1 - (f u + h u) ≤
      2 * L * ‖x₀ - u‖ ^ 2 / ((T : ℝ) + 1) ^ 2 := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have hpot := potential_le hL hc hs hh hP huC hu hx₀ S
  have hq : 0 ≤ L / 2 * ‖(iter g L P x₀ (S + 1)).2 - u‖ ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  push_cast
  rw [show (S : ℝ) + 1 + 1 = S + 2 by ring]
  nlinarith

end FISTA

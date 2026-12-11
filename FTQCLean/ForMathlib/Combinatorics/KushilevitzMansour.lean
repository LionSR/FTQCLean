/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.TwoSourceExtractor

/-!
# The Kushilevitz–Mansour / Goldreich–Levin subcube weights

Split the variables of `f : 𝔽₂^ι × 𝔽₂^κ → ℝ` into a "prefix" block `ι` and a "suffix" block `κ`,
and let `S a b = ∑_{x,y} f(x,y) (-1)^{a⬝x + b⬝y}` be the (unnormalised) Fourier coefficient.
The **subcube weight** of a prefix `a` is `W a = ∑_b (S a b)²`, the total Fourier weight of
all coefficients extending `a`.

* `KushilevitzMansour.W_eq` (**KM identity**): `W a = |𝔽₂^κ| ∑_y (∑_x f(x,y) (-1)^{a⬝x})²`,
  i.e. `W a ∝ E_y[(E_x f(x,y) χ_a(x))²]`. This can be estimated by sampling, without knowing
  any Fourier coefficient: it is the engine of the Goldreich–Levin and Kushilevitz–Mansour
  algorithms.
* `KushilevitzMansour.sum_W` (Parseval): `∑_a W a = |𝔽₂^ι| |𝔽₂^κ| ∑ f²`.
* `KushilevitzMansour.card_heavy_le`: at most `|𝔽₂^ι| |𝔽₂^κ| ∑ f² / θ` prefixes have
  `W a ≥ θ`; for `f = ±1` and `θ = 4 ε² N²` this is at most `1 / (4 ε²)`
  (`KushilevitzMansour.card_heavy_le_sign`), so the search tree of heavy prefixes has
  polynomial width.
* `KushilevitzMansour.sq_le_W`: a heavy coefficient makes all its prefixes heavy.

## References

* O. Goldreich, L. Levin, *A hard-core predicate for all one-way functions*, STOC 1989.
* E. Kushilevitz, Y. Mansour, *Learning decision trees using the Fourier spectrum*,
  SIAM J. Comput. 22 (1993).
* R. O'Donnell, *Analysis of Boolean Functions*, §3.5.
-/

open Finset

namespace KushilevitzMansour

open TwoSource

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The unnormalised Fourier coefficient of `f` at `(a, b)`. -/
def S (f : (ι → F2) → (κ → F2) → ℝ) (a : ι → F2) (b : κ → F2) : ℝ :=
  ∑ x, ∑ y, f x y * had a x * had b y

/-- The subcube weight of the prefix `a`. -/
def W (f : (ι → F2) → (κ → F2) → ℝ) (a : ι → F2) : ℝ := ∑ b, S f a b ^ 2

/-- The prefix-restricted function `y ↦ ∑ₓ f(x, y) χ_a(x)`. -/
def g (f : (ι → F2) → (κ → F2) → ℝ) (a : ι → F2) (y : κ → F2) : ℝ :=
  ∑ x, f x y * had a x

omit [DecidableEq ι] [DecidableEq κ] in
theorem had_comm {γ : Type*} [Fintype γ] (u v : γ → F2) : had u v = had v u := by
  rw [had, had, dotProduct_comm]

theorem S_eq (f : (ι → F2) → (κ → F2) → ℝ) (a : ι → F2) (b : κ → F2) :
    S f a b = ∑ y, g f a y * had y b := by
  rw [S, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [g, sum_mul]
  exact sum_congr rfl fun x _ => by rw [had_comm b y]

/-- **KM identity**: `W a = |𝔽₂^κ| ∑_y (∑_x f(x,y) χ_a(x))²`. -/
theorem W_eq (f : (ι → F2) → (κ → F2) → ℝ) (a : ι → F2) :
    W f a = Fintype.card (κ → F2) * ∑ y, g f a y ^ 2 := by
  simp only [W, S_eq]
  exact sum_row_sq had_rowOrth (g f a)

/-- **Parseval** for subcube weights. -/
theorem sum_W (f : (ι → F2) → (κ → F2) → ℝ) :
    ∑ a, W f a = Fintype.card (ι → F2) * Fintype.card (κ → F2) * ∑ x, ∑ y, f x y ^ 2 := by
  have hy : ∀ y, ∑ a, g f a y ^ 2 = Fintype.card (ι → F2) * ∑ x, f x y ^ 2 := by
    intro y
    rw [← sum_row_sq (had_rowOrth (ι := ι)) (fun x => f x y)]
    refine sum_congr rfl fun a _ => ?_
    simp only [g, had_comm a]
  simp only [W_eq]
  rw [← mul_sum, sum_comm]
  simp only [hy]
  rw [← mul_sum, sum_comm]
  ring

theorem W_nonneg (f : (ι → F2) → (κ → F2) → ℝ) (a : ι → F2) : 0 ≤ W f a :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- A heavy Fourier coefficient makes its prefix heavy. -/
theorem sq_le_W (f : (ι → F2) → (κ → F2) → ℝ) (a : ι → F2) (b : κ → F2) :
    S f a b ^ 2 ≤ W f a :=
  single_le_sum (f := fun b => S f a b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)

/-- **Few heavy prefixes**: `θ · #{a | θ ≤ W a} ≤ |𝔽₂^ι| |𝔽₂^κ| ∑ f²`. -/
theorem card_heavy_le (f : (ι → F2) → (κ → F2) → ℝ) (θ : ℝ) :
    θ * #{a | θ ≤ W f a} ≤
      Fintype.card (ι → F2) * Fintype.card (κ → F2) * ∑ x, ∑ y, f x y ^ 2 := by
  rw [← sum_W, mul_comm, ← nsmul_eq_mul, ← sum_const]
  calc ∑ _a ∈ {a | θ ≤ W f a}, θ ≤ ∑ a ∈ {a | θ ≤ W f a}, W f a :=
        sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ ≤ ∑ a, W f a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun a _ _ => W_nonneg f a

/-- For a `±1`-valued `f` on `N` points, at most `1 / (4 ε²)` prefixes have normalised weight
`W a / N² ≥ 4 ε²`. -/
theorem card_heavy_le_sign (f : (ι → F2) → (κ → F2) → ℝ) (hf : ∀ x y, f x y ^ 2 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    (#{a | 4 * ε ^ 2 * (Fintype.card (ι → F2) * Fintype.card (κ → F2)) ^ 2 ≤ W f a} : ℝ) ≤
      1 / (4 * ε ^ 2) := by
  set N : ℝ := Fintype.card (ι → F2) * Fintype.card (κ → F2)
  have hN : 0 < N := by positivity
  have h := card_heavy_le f (4 * ε ^ 2 * N ^ 2)
  have hsum : ∑ x, ∑ y, f x y ^ 2 = N := by
    simp only [hf, sum_const, card_univ, nsmul_eq_mul, mul_one, N]
  rw [hsum] at h
  rw [le_div_iff₀ (by positivity)]
  have : 4 * ε ^ 2 * N ^ 2 * #{a | 4 * ε ^ 2 * N ^ 2 ≤ W f a} ≤ 1 * N ^ 2 := by
    calc _ ≤ N * N := h
      _ = 1 * N ^ 2 := by ring
  have hN2 : 0 < N ^ 2 := by positivity
  nlinarith

end KushilevitzMansour

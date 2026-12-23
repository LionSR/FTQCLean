/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KKL
import FTQCLean.ForMathlib.Combinatorics.MonotoneInfluence
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The Russo–Margulis formula

Let `μ_p` be the `p`-biased product measure on the hypercube `{0,1}ⁿ`: each coordinate is `1`
with probability `p`, independently. For `f : {0,1}ⁿ → ℝ` write `μ_p(f) = 𝔼_p f`.

**Theorem** (`RussoMargulis.hasDerivAt_μ`; Margulis 1974, Russo 1981). The function
`p ↦ μ_p(f)` is a polynomial with derivative
`d/dp μ_p(f) = ∑ᵢ Inf_i^{(p)}(f)`, where `Inf_i^{(p)}(f) = 𝔼_p[f(x^{i←1}) - f(x^{i←0})]` is the
`p`-biased influence of coordinate `i` (`RussoMargulis.pinf`).

For a monotone event `A`, `Inf_i^{(p)}(1_A)` is the probability that coordinate `i` is
pivotal for `A`, so `d/dp μ_p(A)` is the expected number of pivotal coordinates. This is the
starting point of the theory of sharp thresholds (Friedgut–Kalai, Bourgain, Talagrand). As
consequences we prove:

* `RussoMargulis.pinf_nonneg`: the influences of a monotone function are nonnegative;
* `RussoMargulis.monotoneOn_μ`: `p ↦ μ_p(f)` is nondecreasing on `[0,1]` for monotone `f`
  (the "monotone coupling" fact, here derived from the derivative formula);
* `RussoMargulis.μ_one`: `μ_p` is a probability measure.

## References

* G. A. Margulis, *Probabilistic characteristics of graphs with large connectivity*, Problemy
  Peredači Informacii 10 (1974).
* L. Russo, *On the critical percolation probabilities*, Z. Wahrsch. Verw. Gebiete 56 (1981).
* R. O'Donnell, *Analysis of Boolean Functions*, Section 8.4.
-/

open Finset

namespace RussoMargulis

variable {n : ℕ}

/-- The `p`-biased weight of one bit. -/
def w (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The derivative of `w · b` in `p`. -/
def w' (b : Bool) : ℝ := if b then 1 else -1

/-- The `p`-biased expectation `μ_p(f)`. -/
def μ (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ := ∑ x, f x * ∏ i, w p (x i)

/-- The `p`-biased weight of the coordinates other than `i`. -/
def wo (p : ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ := ∏ j ∈ univ.erase i, w p (x j)

/-- The discrete derivative `f(x^{i←1}) - f(x^{i←0})`. -/
def D (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  f (Function.update x i true) - f (Function.update x i false)

/-- The `p`-biased influence `𝔼_p[f(x^{i←1}) - f(x^{i←0})]`. The sum over all `x` counts
each pair `{x^{i←0}, x^{i←1}}` twice, hence the factor `1/2`. -/
noncomputable def pinf (p : ℝ) (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x, wo p i x * D i f x) / 2

theorem hasDerivAt_w (b : Bool) (p : ℝ) : HasDerivAt (fun q => w q b) (w' b) p := by
  cases b
  · simpa [w, w'] using (hasDerivAt_id p).const_sub 1
  · simpa [w, w'] using hasDerivAt_id' p

theorem w_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ w p b := by
  cases b <;> simp [w] <;> linarith

theorem wo_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Fin n) (x : Fin n → Bool) :
    0 ≤ wo p i x :=
  prod_nonneg fun _ _ => w_nonneg h0 h1 _

theorem wo_flip (p : ℝ) (i : Fin n) (x : Fin n → Bool) : wo p i (KKL.flip i x) = wo p i x :=
  prod_congr rfl fun j hj => by
    rw [KKL.flip, Function.update_of_ne (ne_of_mem_erase hj)]

theorem flip_self (i : Fin n) (x : Fin n → Bool) : KKL.flip i x i = !x i := by
  simp [KKL.flip]

theorem D_eq (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    D i f x = w' (x i) * (f x - f (KKL.flip i x)) := by
  simp only [D, KKL.flip, w']
  cases h : x i
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [← h, Function.update_eq_self]; ring
  · simp only [Bool.not_true, ↓reduceIte]
    rw [← h, Function.update_eq_self]; ring

/-- Pairing `x` with `x ⊕ eᵢ` turns the product-rule term into the influence. -/
theorem sum_term (p : ℝ) (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    ∑ x, f x * (wo p i x * w' (x i)) = pinf p i f := by
  have hf := KKL.sum_flip i (fun x => f x * (wo p i x * w' (x i)))
  simp only [wo_flip, flip_self] at hf
  have hw : ∀ b : Bool, w' (!b) = - w' b := by intro b; cases b <;> simp [w']
  simp only [hw] at hf
  simp only [pinf, D_eq]
  have : ∑ x, wo p i x * (w' (x i) * (f x - f (KKL.flip i x))) =
      ∑ x, f x * (wo p i x * w' (x i)) +
        ∑ x, f (KKL.flip i x) * (wo p i x * -w' (x i)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [this, hf]
  ring

/-- **The Russo–Margulis formula**: `d/dp μ_p(f) = ∑ᵢ Inf_i^{(p)}(f)`. -/
theorem hasDerivAt_μ (f : (Fin n → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (fun q => μ q f) (∑ i, pinf p i f) p := by
  have hx : ∀ x : Fin n → Bool, HasDerivAt (fun q => f x * ∏ i, w q (x i))
      (f x * ∑ i, wo p i x * w' (x i)) p := by
    intro x
    have := HasDerivAt.fun_finsetProd (u := univ) (f := fun i q => w q (x i))
      (f' := fun i => w' (x i)) (x := p) fun i _ => hasDerivAt_w (x i) p
    simp only [smul_eq_mul] at this
    exact this.const_mul (f x)
  have := HasDerivAt.fun_sum (u := univ) fun x _ => hx x
  convert this using 1
  · rfl
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_term p i f).symm

/-- The derivative, as a value. -/
theorem deriv_μ (f : (Fin n → Bool) → ℝ) (p : ℝ) :
    deriv (fun q => μ q f) p = ∑ i, pinf p i f :=
  (hasDerivAt_μ f p).deriv

/-- `μ_p` is a probability measure. -/
theorem μ_one (p : ℝ) : μ p (fun _ : Fin n → Bool => 1) = 1 := by
  unfold μ
  simp only [one_mul]
  rw [← Fintype.prod_sum (fun _ b => w p b)]
  simp [w]

/-- A monotone function has nonnegative `p`-biased influences. -/
theorem pinf_nonneg {f : (Fin n → Bool) → ℝ} (hf : KKL.IsMonotone f) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Fin n) : 0 ≤ pinf p i f := by
  refine div_nonneg (sum_nonneg fun x _ => mul_nonneg (wo_nonneg h0 h1 i x) ?_) (by norm_num)
  refine sub_nonneg.mpr (hf _ _ fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- For monotone `f`, `p ↦ μ_p(f)` is nondecreasing on `[0, 1]`. -/
theorem monotoneOn_μ {f : (Fin n → Bool) → ℝ} (hf : KKL.IsMonotone f) :
    MonotoneOn (fun q => μ q f) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
  · exact fun q _ => (hasDerivAt_μ f q).continuousAt.continuousWithinAt
  · exact fun q _ => (hasDerivAt_μ f q).differentiableAt.differentiableWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    rw [deriv_μ]
    exact sum_nonneg fun i _ => pinf_nonneg hf hq.1.le hq.2.le i

/-- Mean-value form: the increase of `μ_p(f)` over `[p, q]` is `(q - p)` times the total
influence at some intermediate bias. This is how the formula is used to bound threshold
widths. -/
theorem exists_slope (f : (Fin n → Bool) → ℝ) {p q : ℝ} (hpq : p < q) :
    ∃ r ∈ Set.Ioo p q, μ q f - μ p f = (q - p) * ∑ i, pinf r i f := by
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope (fun s => μ s f) (fun s => ∑ i, pinf s i f)
    hpq (fun s _ => (hasDerivAt_μ f s).continuousAt.continuousWithinAt)
    (fun s _ => hasDerivAt_μ f s)
  refine ⟨r, hr, ?_⟩
  rw [h]
  field_simp [(sub_pos.mpr hpq).ne']

end RussoMargulis

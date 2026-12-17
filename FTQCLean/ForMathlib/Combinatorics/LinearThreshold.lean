/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.MonotoneInfluence

/-!
# Linear threshold functions: Chow's theorem and the extremality of majority

A *linear threshold function* (LTF) is `f(x) = sgn(a₀ + ∑ᵢ aᵢ χ_{{i}}(x))`, where the linear form
never vanishes on the cube.

**Theorem** (`LTF.chow`; Chow 1961). An LTF is determined by its *Chow parameters* `f̂(∅)` and
`f̂({i})`. Any `±1`-valued `g` with the same degree-`≤ 1` coefficients equals `f`.

**Theorem** (`LTF.level_one_le`, `LTF.totalInf_le_maj`). Let `s(x) = ∑ᵢ (2xᵢ - 1)`. Every
`±1`-valued `f` has `-∑ᵢ f̂({i}) = 𝔼[f s] ≤ 𝔼|s|`, with equality for majority
`Maj(x) = sgn s(x)`. For monotone `f`, `-∑ᵢ f̂({i})` is the total influence. So **majority has
the largest total influence among monotone functions**.

**Proofs.** Chow: with `ℓ` the linear form, `f ℓ = |ℓ| > 0`. Equal low-degree coefficients give
`𝔼[(f - g) ℓ] = 0`. But `(f - g) ℓ ≥ 0` pointwise, with equality only where `g = f`. Majority:
`f s ≤ |s| = Maj · s` pointwise.

## References

* C.-K. Chow, *On the characterization of threshold functions*, FOCS (1961).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §2.3, §5.1.
-/

open Finset Real Bonami KKL

namespace LTF

variable {n : ℕ}

theorem χ_zero (x : Fin n → Bool) : χ zero x = 1 := by
  simp [χ, zero]

theorem sum_eq_fhat_zero (f : (Fin n → Bool) → ℝ) : ∑ x, f x = 2 ^ n * fhat f zero := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [fhat, mul_div_cancel₀ _ h2]
  simp [χ_zero]

theorem sum_mul_χ (f : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    ∑ x, f x * χ y x = 2 ^ n * fhat f y := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [fhat, mul_div_cancel₀ _ h2]

/-- The linear form `a₀ + ∑ᵢ aᵢ χ_{{i}}`. -/
noncomputable def form (a₀ : ℝ) (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  a₀ + ∑ i, a i * χ (single i) x

/-- `f` is the threshold function of the form `(a₀, a)`: `f ℓ > 0` everywhere. -/
def IsLTF (f : (Fin n → Bool) → ℝ) (a₀ : ℝ) (a : Fin n → ℝ) : Prop :=
  ∀ x, 0 < f x * form a₀ a x

/-- **Chow's theorem**: a linear threshold function is determined by its Chow parameters. -/
theorem chow {f g : (Fin n → Bool) → ℝ} {a₀ : ℝ} {a : Fin n → ℝ} (hf : IsBool f)
    (hfl : IsLTF f a₀ a) (hg : IsBool g) (h0 : fhat g zero = fhat f zero)
    (h1 : ∀ i, fhat g (single i) = fhat f (single i)) : g = f := by
  -- `𝔼[(f - g) ℓ] = 0`
  have hzero : ∑ x, (f x - g x) * form a₀ a x = 0 := by
    have : ∀ x, (f x - g x) * form a₀ a x =
        a₀ * (f x - g x) + ∑ i, a i * ((f x - g x) * χ (single i) x) := fun x => by
      simp only [form, mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun i _ => by ring
    simp only [this, sum_add_distrib, ← mul_sum]
    rw [sum_comm]
    simp only [← mul_sum, sum_mul_χ (fun x => f x - g x), sum_eq_fhat_zero (fun x => f x - g x)]
    have hs : ∀ y, fhat (fun x => f x - g x) y = fhat f y - fhat g y := fun y => by
      simp only [fhat, sub_mul, sum_sub_distrib, sub_div]
    simp only [hs, h0, h1, sub_self, mul_zero, sum_const_zero, add_zero]
  -- each term is nonnegative, and positive where `g ≠ f`
  have hnn : ∀ x ∈ (univ : Finset (Fin n → Bool)), 0 ≤ (f x - g x) * form a₀ a x := by
    intro x _
    have := hfl x
    rcases hf x with hx | hx <;> rcases hg x with hy | hy <;> simp only [hx, hy] at this ⊢ <;>
      nlinarith
  have hall := (sum_eq_zero_iff_of_nonneg hnn).mp hzero
  funext x
  by_contra hne
  have := hall x (mem_univ _)
  have hp := hfl x
  rcases hf x with hx | hx <;> rcases hg x with hy | hy <;> simp only [hx, hy] at this hp hne <;>
    first | exact hne trivial | nlinarith

/-- The signed count `s(x) = ∑ᵢ (2xᵢ - 1) = -∑ᵢ χ_{{i}}(x)`. -/
noncomputable def s (x : Fin n → Bool) : ℝ := ∑ i, -χ (single i) x

/-- The majority function `sgn s` (ties broken towards `-1`). -/
noncomputable def maj (x : Fin n → Bool) : ℝ := if 0 < s x then 1 else -1

theorem maj_mul_s (x : Fin n → Bool) : maj x * s x = |s x| := by
  simp only [maj]
  split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; ring

theorem isBool_maj : IsBool (maj (n := n)) := fun x => by
  simp only [maj]; split_ifs <;> simp

theorem s_mono {x x' : Fin n → Bool} (h : ∀ i, x i ≤ x' i) : s x ≤ s x' := by
  refine sum_le_sum fun i _ => ?_
  simp only [χ_single]
  have := h i
  revert this
  cases x i <;> cases x' i <;> simp

theorem isMonotone_maj : IsMonotone (maj (n := n)) := fun x x' h => by
  have := s_mono h
  simp only [maj]
  by_cases h1 : 0 < s x <;> by_cases h2 : 0 < s x' <;> simp only [h1, h2, ↓reduceIte] <;>
    first | exact absurd (lt_of_lt_of_le h1 this) h2 | norm_num

theorem neg_sum_fhat_single (f : (Fin n → Bool) → ℝ) :
    -∑ i, fhat f (single i) = (∑ x, f x * s x) / 2 ^ n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [eq_div_iff h2, neg_mul, sum_mul]
  simp only [s, mul_sum, mul_neg, sum_neg_distrib]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [sum_mul_χ]; ring

/-- **Majority maximizes the level-one sum**: `-∑ᵢ f̂({i}) ≤ 𝔼|s|`, with equality for `Maj`. -/
theorem level_one_le {f : (Fin n → Bool) → ℝ} (hf : IsBool f) :
    -∑ i, fhat f (single i) ≤ (∑ x : Fin n → Bool, |s x|) / 2 ^ n := by
  rw [neg_sum_fhat_single]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  rcases hf x with h | h <;> rw [h]
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _

theorem level_one_maj :
    -∑ i, fhat (maj (n := n)) (single i) = (∑ x : Fin n → Bool, |s x|) / 2 ^ n := by
  rw [neg_sum_fhat_single]
  simp only [maj_mul_s]

/-- **Majority has the largest total influence among monotone functions.** -/
theorem totalInf_le_maj {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (hm : IsMonotone f) :
    totalInf f ≤ totalInf (maj (n := n)) := by
  have hI : ∀ g : (Fin n → Bool) → ℝ, IsBool g → IsMonotone g →
      totalInf g = -∑ i, fhat g (single i) := fun g hg hgm => by
    simp only [totalInf, inf_eq_neg_fhat_single hg hgm, sum_neg_distrib]
  rw [hI f hf hm, hI _ isBool_maj isMonotone_maj, level_one_maj]
  exact level_one_le hf

end LTF

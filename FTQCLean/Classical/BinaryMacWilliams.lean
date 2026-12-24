/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.PlessMoments
import Mathlib.Basic.Complex.Basic

/-!
# The MacWilliams identity for binary linear codes

For a binary linear code `C` of length `n` and any `x y : ℂ`
(`LinearCode.binaryMacWilliams`):

`|C| ∑_{v ∈ C^⊥} x^{n - wt v} y^{wt v} = ∑_{u ∈ C} (x + y)^{n - wt u} (x - y)^{wt u}`.

The proof is Poisson summation over `𝔽₂ⁿ`:

* `(x + y)^{n - wt u} (x - y)^{wt u} = ∏_i (x + (-1)^{u_i} y)`, which expands to
  `∑_v (-1)^{u · v} x^{n - wt v} y^{wt v}` (`LinearCode.expand`);
* `∑_{u ∈ C} (-1)^{u · v}` is `|C|` for `v ∈ C^⊥` and `0` otherwise: translating by a codeword
  `u₀` with `u₀ · v = 1` negates the sum (`LinearCode.sum_sgn_dotProduct`).

## References

* F. J. MacWilliams, *A theorem on the distribution of weights in a systematic code*, Bell
  System Tech. J. 42 (1963).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 5, §2.
-/

open Finset

namespace LinearCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign `(-1)^a` of `a ∈ 𝔽₂`. -/
def sgn (a : ZMod 2) : ℂ := (-1) ^ a.val

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

@[simp] theorem sgn_one : sgn 1 = -1 := by
  rw [sgn, show (1 : ZMod 2).val = 1 from rfl, pow_one]

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem sgn_sum (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

open scoped Classical in
/-- **Character sums over a code.** `∑_{u ∈ C} (-1)^{u · v}` is `|C|` if `v ∈ C^⊥` and `0`
otherwise. -/
theorem sum_sgn_dotProduct (C : LinearCode (ZMod 2) ι) (v : ι → ZMod 2) :
    ∑ u ∈ words C, sgn (u ⬝ᵥ v) = if v ∈ C.dual then (#(words C) : ℂ) else 0 := by
  split_ifs with hv
  · have : ∀ u ∈ words C, sgn (u ⬝ᵥ v) = 1 := fun u hu => by
      rw [mem_dual.1 hv u (mem_words.1 hu), sgn_zero]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
  · obtain ⟨u₀, hu₀, h⟩ : ∃ u₀ ∈ C, u₀ ⬝ᵥ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (mem_dual.2 h)
    have h1 : u₀ ⬝ᵥ v = 1 := eq_one_of_ne_zero h
    set S := ∑ u ∈ words C, sgn (u ⬝ᵥ v) with hSdef
    have hS : S = ∑ u ∈ words C, sgn ((u + u₀) ⬝ᵥ v) := by
      refine sum_nbij' (· + u₀) (· + u₀) (fun u hu => ?_) (fun u hu => ?_)
        (fun u _ => add_add_cancel u u₀) (fun u _ => add_add_cancel u u₀) (fun u _ => ?_)
      · exact mem_words.2 (C.add_mem (mem_words.1 hu) hu₀)
      · exact mem_words.2 (C.add_mem (mem_words.1 hu) hu₀)
      · rw [add_add_cancel]
    have hneg : S = -S := by
      conv_lhs => rw [hS]
      simp only [add_dotProduct, sgn_add, h1, sgn_one, mul_neg, mul_one, sum_neg_distrib]
      rfl
    have : (2 : ℂ) * S = 0 := by linear_combination hneg
    simpa using this

omit [DecidableEq ι] in
/-- The weight monomial `x^{n - wt v} y^{wt v}` as a product over coordinates. -/
theorem prod_ite_eq {R : Type*} [CommMonoid R] (x y : R) (v : ι → ZMod 2) :
    ∏ i, (if v i = 0 then x else y) =
      x ^ (Fintype.card ι - hammingNorm v) * y ^ hammingNorm v := by
  rw [prod_ite, prod_const, prod_const]
  have := card_filter_add_card_filter_not (s := univ) fun i => v i = 0
  rw [card_univ] at this
  have h2 : hammingNorm v = #(univ.filter fun i => ¬ v i = 0) := rfl
  rw [h2]
  congr 2
  omega

theorem univ_zmod2 : (univ : Finset (ZMod 2)) = {0, 1} := by decide

/-- **Expansion of the transformed monomial.**
`(x + y)^{n - wt u} (x - y)^{wt u} = ∑_v (-1)^{u · v} x^{n - wt v} y^{wt v}`. -/
theorem expand (x y : ℂ) (u : ι → ZMod 2) :
    (x + y) ^ (Fintype.card ι - hammingNorm u) * (x - y) ^ hammingNorm u =
      ∑ v, sgn (u ⬝ᵥ v) * ∏ i, (if v i = 0 then x else y) := by
  rw [← prod_ite_eq]
  have h2 : ∀ i, (if u i = 0 then x + y else x - y) =
      ∑ a : ZMod 2, sgn (u i * a) * (if a = 0 then x else y) := by
    intro i
    rw [univ_zmod2, sum_pair (show (0 : ZMod 2) ≠ 1 by decide)]
    rcases zmod2_cases (u i) with h | h <;> rw [h] <;>
      simp [show (1 : ZMod 2) ≠ 0 from by decide, sub_eq_add_neg]
  rw [prod_congr rfl fun i _ => h2 i, Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_mul_distrib, dotProduct, sgn_sum]

/-- **The MacWilliams identity for binary codes.**
`|C| ∑_{v ∈ C^⊥} x^{n - wt v} y^{wt v} = ∑_{u ∈ C} (x + y)^{n - wt u} (x - y)^{wt u}`. -/
theorem binaryMacWilliams (C : LinearCode (ZMod 2) ι) (x y : ℂ) :
    (#(words C) : ℂ) * ∑ v ∈ words C.dual,
        x ^ (Fintype.card ι - hammingNorm v) * y ^ hammingNorm v =
      ∑ u ∈ words C, (x + y) ^ (Fintype.card ι - hammingNorm u) * (x - y) ^ hammingNorm u := by
  simp only [expand]
  rw [sum_comm]
  classical
  simp only [← sum_mul, sum_sgn_dotProduct, ite_mul, zero_mul]
  rw [mul_sum, ← sum_filter]
  refine sum_congr ?_ fun v _ => by rw [prod_ite_eq]
  ext v
  simp [words]

end LinearCode

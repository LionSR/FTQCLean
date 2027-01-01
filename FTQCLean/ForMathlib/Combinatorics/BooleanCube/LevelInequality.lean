/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.MonotoneInfluence

/-!
# The level-`d` inequality

**Theorem** (`Level.level_sq_le`, the level-`d` inequality, weak form). Let `f : {0,1}ⁿ → {0,1}`
be the indicator of a set of density `α`. Its Fourier weight up to degree `d` satisfies

`(∑_{|S| ≤ d} f̂(S)²)² ≤ 9^d α³`,  i.e.  `W^{≤d}[f] ≤ 3^d α^{3/2}`.

So a small set has little Fourier weight at low levels: almost all of its mass `α` sits at
high degree. This is the weak form of the level-`d` inequality (the sharp form gives
`O(α² log(1/α)^d)`). For `d = 1` it bounds `∑ᵢ f̂({i})²`, the input to Chang's lemma
(`Level.level_one_sq_le`).

**Proof.** Let `g = f^{≤d}`. Then `W = 𝔼[f g]`, and `f² = f`. Cauchy–Schwarz twice gives
`𝔼[f g]⁴ ≤ 𝔼[f]² 𝔼[f g²]² ≤ 𝔼[f]³ 𝔼[g⁴]`. Bonami's lemma gives
`𝔼[g⁴] ≤ 9^d 𝔼[g²]² = 9^d W²`.
The general statement (`Level.weight_sq_le`, proved in `KKL.lean`) allows any `f` with values in
`{0, ±1}`. Then `𝔼[f²]` replaces `α`; this is the form behind the KKL theorem.

## References

* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113 (2002).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §9.5.
-/

open Finset Real Bonami KKL

namespace Level

variable {n : ℕ}

/-- **The level-`d` inequality** (weak form): for the indicator `f` of a set of density `α`,
`W^{≤d}[f]² ≤ 9^d α³`. -/
theorem level_sq_le {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) (d : ℕ) :
    weight d f ^ 2 ≤ 9 ^ d * expect f ^ 3 := by
  have h := weight_sq_le (fun x => (hf x).elim Or.inl fun h => Or.inr (Or.inl h)) d
  have : (fun x => f x ^ 2) = f := funext fun x => by rcases hf x with h | h <;> simp [h]
  rwa [this] at h

/-- **Level-1 inequality** (weak form): for the indicator of a set of density `α`,
`(∑ᵢ f̂({i})²)² ≤ 9 α³`. -/
theorem level_one_sq_le {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∑ i, fhat f (single i) ^ 2) ^ 2 ≤ 9 * expect f ^ 3 := by
  have h := level_sq_le hf 1
  rw [pow_one] at h
  refine le_trans (pow_le_pow_left₀ (sum_nonneg fun i _ => sq_nonneg _) ?_ 2) h
  -- the singletons are among the sets of size at most one
  have hwt : ∀ i : Fin n, wt (single i) ≤ 1 := fun i => by
    simp only [wt, Fintype.trueSet, single]
    refine card_le_one.mpr fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at ha hb
    rw [ha, hb]
  calc ∑ i, fhat f (single i) ^ 2
      = ∑ y ∈ univ.map ⟨single, single_injective⟩, fhat f y ^ 2 := by rw [sum_map]; rfl
    _ = ∑ y ∈ univ.map ⟨single, single_injective⟩,
          if wt y ≤ 1 then fhat f y ^ 2 else 0 := by
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨i, -, rfl⟩ := mem_map.mp hy
        have := hwt i
        simp only [Function.Embedding.coeFn_mk] at this ⊢
        simp only [this, ↓reduceIte]
    _ ≤ weight 1 f :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => by
          split_ifs <;> simp [sq_nonneg]

end Level

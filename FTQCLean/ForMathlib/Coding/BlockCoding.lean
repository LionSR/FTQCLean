/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.NoiselessCoding

/-!
# Block coding of a memoryless source

For a source emitting i.i.d. symbols with distribution `p`, blocks of length `n` have the
product distribution `P x = ∏ i, p (x i)`. Its entropy is `n · H(p)`. Applying Shannon's
noiseless coding theorem to blocks gives a prefix-free code for `n`-blocks whose expected
length per source symbol lies in `[H(p), H(p) + 1/n)`, so per-symbol rate approaches entropy.

## Main results

* `NoiselessCoding.sum_prodDist`: the product distribution sums to one.
* `NoiselessCoding.sum_prodDist_mul`: the marginal of each coordinate is `p`.
* `NoiselessCoding.entropy_prodDist`: entropy is additive, `H(P) = n · H(p)`.
* `NoiselessCoding.exists_block_code`: an `n`-block prefix code with
  `n · H(p) ≤ E[len] < n · H(p) + 1`.
-/

open Finset Real InformationTheory

namespace NoiselessCoding

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- The product (i.i.d.) distribution on blocks of length `n`. -/
def prodDist (n : ℕ) (p : ι → ℝ) (x : Fin n → ι) : ℝ := ∏ i, p (x i)

omit [Fintype ι] in
theorem prodDist_pos {n : ℕ} {p : ι → ℝ} (hp : ∀ i, 0 < p i) (x : Fin n → ι) :
    0 < prodDist n p x :=
  prod_pos fun i _ => hp (x i)

theorem sum_prodDist {n : ℕ} {p : ι → ℝ} (hp1 : ∑ i, p i = 1) :
    ∑ x, prodDist n p x = 1 := by
  classical
  unfold prodDist
  rw [← Fintype.prod_sum (fun (_ : Fin n) a => p a)]
  simp [hp1]

/-- The marginal of coordinate `i` of the product distribution is `p`. -/
theorem sum_prodDist_mul {n : ℕ} {p : ι → ℝ} (hp1 : ∑ i, p i = 1) (i : Fin n)
    (f : ι → ℝ) : ∑ x, prodDist n p x * f (x i) = ∑ a, p a * f a := by
  classical
  have h : ∀ x : Fin n → ι, prodDist n p x * f (x i) =
      ∏ j, (p (x j) * if j = i then f (x j) else 1) := by
    intro x
    rw [prod_mul_distrib, prod_ite_eq' univ i]
    simp only [mem_univ, ↓reduceIte]
    rfl
  simp_rw [h]
  rw [← Fintype.prod_sum (fun j a => p a * if j = i then f a else 1)]
  rw [← prod_erase_mul _ _ (mem_univ i)]
  rw [prod_eq_one]
  · simp
  · intro j hj
    simp [ne_of_mem_erase hj, hp1]

/-- Entropy is additive over i.i.d. blocks: `H(pⁿ) = n · H(p)`. -/
theorem entropy_prodDist {n : ℕ} {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    entropy D (prodDist n p) = n * entropy D p := by
  unfold entropy
  rw [← sum_div, ← sum_div, mul_div_assoc']
  congr 1
  have h : ∀ x : Fin n → ι, negMulLog (prodDist n p x) =
      ∑ i, prodDist n p x * (-log (p (x i))) := by
    intro x
    rw [negMulLog, ← mul_sum, sum_neg_distrib, prodDist,
      log_prod (fun i _ => (hp (x i)).ne')]
    ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [sum_prodDist_mul hp1 _ (fun a => -log (p a))]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  exact sum_congr rfl fun a _ => by rw [negMulLog]; ring

/-- **Block coding theorem.** For every block length `n`, an i.i.d. source has a prefix-free
code on `n`-blocks with `n · H(p) ≤ E[len] < n · H(p) + 1`; per symbol the expected length is
within `1/n` of the entropy. -/
theorem exists_block_code [Nonempty ι] (hD : 2 ≤ D) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) (n : ℕ) :
    ∃ c : (Fin n → ι) → List (Fin D), Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      n * entropy D p ≤ ∑ x, prodDist n p x * (c x).length ∧
      ∑ x, prodDist n p x * (c x).length < n * entropy D p + 1 := by
  obtain ⟨c, hc, hpf, hlt⟩ :=
    exists_prefixFree_lt hD (prodDist_pos (n := n) hp) (sum_prodDist hp1)
  rw [entropy_prodDist hp hp1] at hlt
  refine ⟨c, hc, hpf, ?_, hlt⟩
  rw [← entropy_prodDist (D := D) hp hp1]
  exact entropy_le_expected_length_of_prefixFree hD (fun x => (prodDist_pos hp x).le)
    (sum_prodDist hp1) hc hpf

/-- Per-symbol form: for `n ≥ 1`, the expected length per symbol is in `[H, H + 1/n)`. -/
theorem exists_block_code_rate [Nonempty ι] (hD : 2 ≤ D) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) {n : ℕ} (hn : 0 < n) :
    ∃ c : (Fin n → ι) → List (Fin D), Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      entropy D p ≤ (∑ x, prodDist n p x * (c x).length) / n ∧
      (∑ x, prodDist n p x * (c x).length) / n < entropy D p + 1 / n := by
  obtain ⟨c, hc, hpf, hle, hlt⟩ := exists_block_code hD hp hp1 n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨c, hc, hpf, ?_, ?_⟩
  · rw [le_div_iff₀ hn']
    linarith
  · rw [div_lt_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith

end NoiselessCoding

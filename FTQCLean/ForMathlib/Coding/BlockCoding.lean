/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChannelCoding
import FTQCLean.ForMathlib.Coding.NoiselessCoding

/-!
# Block coding of a memoryless source

For a source emitting i.i.d. symbols with distribution `p`, blocks of length `n` have the
product distribution `P x = ∏ i, p (x i)`. Its entropy is `n · H(p)`. Applying Shannon's
noiseless coding theorem to blocks gives a prefix-free code for `n`-blocks whose expected
length per source symbol lies in `[H(p), H(p) + 1/n)`, so per-symbol rate approaches entropy.

## Main results

* `NoiselessCoding.entropy_iid`: entropy is additive, `H(P) = n · H(p)`.
* `NoiselessCoding.exists_block_code`: an `n`-block prefix code with
  `n · H(p) ≤ E[len] < n · H(p) + 1`.
-/

open Finset Real InformationTheory

namespace NoiselessCoding

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- Entropy is additive over i.i.d. blocks: `H(pⁿ) = n · H(p)`. -/
theorem entropy_iid {n : ℕ} {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    entropy D (DiscreteEntropy.iid (M := Fin n) p) = n * entropy D p := by
  unfold entropy
  rw [← sum_div, ← sum_div, mul_div_assoc']
  congr 1
  have h : ∀ x : Fin n → ι, negMulLog (DiscreteEntropy.iid p x) =
      ∑ i, DiscreteEntropy.iid p x * (-log (p (x i))) := by
    intro x
    rw [negMulLog, ← mul_sum, sum_neg_distrib, DiscreteEntropy.iid,
      log_prod (fun i _ => (hp (x i)).ne')]
    ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [DiscreteEntropy.sum_iid_mul_one hp1 _ (fun a => -log (p a))]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  exact sum_congr rfl fun a _ => by rw [negMulLog]; ring

/-- **Block coding theorem.** For every block length `n`, an i.i.d. source has a prefix-free
code on `n`-blocks with `n · H(p) ≤ E[len] < n · H(p) + 1`; per symbol the expected length is
within `1/n` of the entropy. -/
theorem exists_block_code [Nonempty ι] (hD : 2 ≤ D) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) (n : ℕ) :
    ∃ c : (Fin n → ι) → List (Fin D), Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      n * entropy D p ≤ ∑ x, DiscreteEntropy.iid p x * (c x).length ∧
      ∑ x, DiscreteEntropy.iid p x * (c x).length < n * entropy D p + 1 := by
  obtain ⟨c, hc, hpf, hlt⟩ :=
    exists_prefixFree_lt hD (DiscreteEntropy.iid_pos (M := Fin n) hp) (DiscreteEntropy.sum_iid hp1)
  rw [entropy_iid hp hp1] at hlt
  refine ⟨c, hc, hpf, ?_, hlt⟩
  rw [← entropy_iid (D := D) hp hp1]
  exact entropy_le_expected_length_of_prefixFree hD (fun x => (DiscreteEntropy.iid_pos hp x).le)
    (DiscreteEntropy.sum_iid hp1) hc hpf

/-- Per-symbol form: for `n ≥ 1`, the expected length per symbol is in `[H, H + 1/n)`. -/
theorem exists_block_code_rate [Nonempty ι] (hD : 2 ≤ D) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) {n : ℕ} (hn : 0 < n) :
    ∃ c : (Fin n → ι) → List (Fin D), Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      entropy D p ≤ (∑ x, DiscreteEntropy.iid p x * (c x).length) / n ∧
      (∑ x, DiscreteEntropy.iid p x * (c x).length) / n < entropy D p + 1 / n := by
  obtain ⟨c, hc, hpf, hle, hlt⟩ := exists_block_code hD hp hp1 n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨c, hc, hpf, ?_, ?_⟩
  · rw [le_div_iff₀ hn']
    linarith
  · rw [div_lt_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith

end NoiselessCoding

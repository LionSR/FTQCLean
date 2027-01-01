/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Weights.AssmusMattson
import FTQCLean.Classical.ReedMuller.ExtendedHammingDesign

/-!
# Binomial moments and extremal doubly-even self-dual codes

**Pless power moments of every order** (`ExtremalTypeII.two_pow_mul_sum_choose_words`). If the dual
of a binary linear code `D` has no nonzero word of weight `≤ j`, then

`2^j ∑_{u ∈ D} C(wt u, j) = C(n, j) |D|`.

This is the case `T = ∅` of `AssmusMattson.two_pow_mul_sum_choose`: the words of `D` take every
pattern on `j` positions equally often.

**Self-dual codes.** For a self-dual code of minimum weight `d` these are `d` linear equations on
the weight distribution. For doubly-even codes the weights are multiples of `4` in
`{0} ∪ [d, n - d] ∪ {n}` (`ExtremalTypeII.weight_cases`).

* **No doubly-even self-dual `[32, 16, 12]` code** (`ExtremalTypeII.not_exists_32_12`). The
  weights lie in `{0, 12, 16, 20, 32}`, and the moments of orders `0, 1, 2` force
  `A₁₂ = A₂₀ = 16368`, `A₁₆ = 32798`, which violates the moment of order `4`. (The Mallows–Sloane
  bound `d ≤ 4 ⌊n / 24⌋ + 4` gives `d ≤ 8` for `n = 32`.)
* **The weight distribution of a doubly-even self-dual `[48, 24, 12]` code** is forced
  (`ExtremalTypeII.weights_48`): `A₁₂ = 17296`, `A₁₆ = 535095`, `A₂₀ = 3995376`,
  `A₂₄ = 7681680`, symmetric about `24`. The extended quadratic residue code of length `48` is such
  a code. By the Assmus–Mattson theorem its minimum-weight words form a `5-(48, 12, 8)` design
  (`ExtremalTypeII.design_48`).

## References

* V. Pless, *Power moment identities on weight distributions in error correcting codes*, Inform.
  and Control 6 (1963).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 5, §4 and
  Ch. 19, §6.
-/

open Finset Module GolayDesign

namespace LinearCode.ExtremalTypeII

open AssmusMattson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Pless power moments, binomial form.** If `D^⊥` has no nonzero word of weight `≤ j`, then
`2^j ∑_{u ∈ D} C(wt u, j) = C(n, j) |D|`. -/
theorem two_pow_mul_sum_choose_words {D : LinearCode (ZMod 2) ι} {j : ℕ}
    (hR : ∀ x ∈ D.dual, x ≠ 0 → j < hammingNorm x) :
    2 ^ j * ∑ u ∈ words D, (hammingNorm u).choose j = (Fintype.card ι).choose j * #(words D) := by
  have h := two_pow_mul_sum_choose (D := D) (T := ∅) (j := j) (by simpa using hR)
  have hv : vanishing D ∅ = words D := by
    rw [vanishing]
    exact filter_true_of_mem fun _ _ _ h => absurd h (notMem_empty _)
  simpa [hv] using h

/-- Sums over the codewords grouped by weight. -/
theorem sum_eq_sum_A (C : LinearCode (ZMod 2) ι) {S : Finset ℕ}
    (hS : ∀ x ∈ C, hammingNorm x ∈ S) (f : ℕ → ℕ) :
    ∑ u ∈ words C, f (hammingNorm u) = ∑ w ∈ S, weightDistribution C w * f w := by
  rw [← sum_fiberwise_of_maps_to (g := hammingNorm) (t := S)
    fun u hu => hS u (mem_words.1 hu)]
  refine sum_congr rfl fun w _ => ?_
  rw [weightDistribution, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]

variable {C : LinearCode (ZMod 2) ι}

/-- The binomial moments of a self-dual code of minimum weight `d`. -/
theorem moment {m d : ℕ} (hk : finrank (ZMod 2) C = m) (hsd : C.IsSelfDual)
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) {S : Finset ℕ}
    (hS : ∀ x ∈ C, hammingNorm x ∈ S) {j : ℕ} (hj : j < d) :
    2 ^ j * ∑ w ∈ S, weightDistribution C w * w.choose j = (Fintype.card ι).choose j * 2 ^ m := by
  have h := two_pow_mul_sum_choose_words (D := C) (j := j) fun x hx hne => by
    rw [hsd] at hx
    have := hd x hx hne
    omega
  rw [sum_eq_sum_A C hS (fun w => w.choose j), card_words, hk] at h
  exact h

omit [DecidableEq ι] in
/-- The weights of a binary self-dual code of minimum weight `d`. -/
theorem weight_cases {d : ℕ} (hsd : C.IsSelfDual)
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) {x : ι → ZMod 2} (hx : x ∈ C) :
    hammingNorm x = 0 ∨ hammingNorm x = Fintype.card ι ∨
      (d ≤ hammingNorm x ∧ hammingNorm x + d ≤ Fintype.card ι) := by
  classical
  have hle : hammingNorm x ≤ Fintype.card ι := hammingNorm_le_card_fintype
  by_cases h0 : x = 0
  · left
    rw [h0, hammingNorm_zero]
  have hc := C.add_mem hx hsd.one_mem
  have hw := hammingNorm_add_one x
  by_cases h1 : x + 1 = 0
  · right; left
    rw [h1, hammingNorm_zero] at hw
    omega
  · right; right
    have := hd _ hc h1
    have := hd x hx h0
    omega

omit [DecidableEq ι] in
/-- **There is no doubly-even self-dual `[32, 16, 12]` code.** -/
theorem not_exists_32_12 (h32 : Fintype.card ι = 32) (hk : finrank (ZMod 2) C = 16)
    (hsd : C.IsSelfDual) (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x)
    (h12 : ∀ x ∈ C, x ≠ 0 → 12 ≤ hammingNorm x) : False := by
  classical
  have hS : ∀ x ∈ C, hammingNorm x ∈ ({0, 12, 16, 20, 32} : Finset ℕ) := by
    intro x hx
    have h := weight_cases hsd h12 hx
    obtain ⟨k, hk⟩ := h4 x hx
    rw [h32] at h
    simp only [mem_insert, mem_singleton]
    omega
  have hA0 : weightDistribution C 0 = 1 := A_zero
  have hA32 : weightDistribution C 32 = 1 := h32 ▸ BinaryDesign.A_card hsd
  have e0 := moment hk hsd h12 hS (j := 0) (by norm_num)
  have e1 := moment hk hsd h12 hS (j := 1) (by norm_num)
  have e2 := moment hk hsd h12 hS (j := 2) (by norm_num)
  have e4 := moment hk hsd h12 hS (j := 4) (by norm_num)
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial, h32] at e0 e1 e2 e4
  omega

/-- **The weight distribution of a doubly-even self-dual `[48, 24, 12]` code.** -/
theorem weights_48 (h48 : Fintype.card ι = 48) (hk : finrank (ZMod 2) C = 24)
    (hsd : C.IsSelfDual) (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x)
    (h12 : ∀ x ∈ C, x ≠ 0 → 12 ≤ hammingNorm x) :
    weightDistribution C 12 = 17296 ∧ weightDistribution C 16 = 535095 ∧
      weightDistribution C 20 = 3995376 ∧ weightDistribution C 24 = 7681680 ∧
      weightDistribution C 28 = 3995376 ∧ weightDistribution C 32 = 535095 ∧
      weightDistribution C 36 = 17296 := by
  have hS : ∀ x ∈ C, hammingNorm x ∈
      ({0, 12, 16, 20, 24, 28, 32, 36, 48} : Finset ℕ) := by
    intro x hx
    have h := weight_cases hsd h12 hx
    obtain ⟨k, hk⟩ := h4 x hx
    rw [h48] at h
    simp only [mem_insert, mem_singleton]
    omega
  have hA0 : weightDistribution C 0 = 1 := A_zero
  have hA48 : weightDistribution C 48 = 1 := h48 ▸ BinaryDesign.A_card hsd
  have e0 := moment hk hsd h12 hS (j := 0) (by norm_num)
  have e1 := moment hk hsd h12 hS (j := 1) (by norm_num)
  have e2 := moment hk hsd h12 hS (j := 2) (by norm_num)
  have e3 := moment hk hsd h12 hS (j := 3) (by norm_num)
  have e4 := moment hk hsd h12 hS (j := 4) (by norm_num)
  have e5 := moment hk hsd h12 hS (j := 5) (by norm_num)
  have e6 := moment hk hsd h12 hS (j := 6) (by norm_num)
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial, h48] at e0 e1 e2 e3 e4 e5 e6
  omega

/-- **The minimum-weight words of a doubly-even self-dual `[48, 24, 12]` code form a
`5-(48, 12, 8)` design**, by the Assmus–Mattson theorem: the nonzero weights `≤ 43` are the seven
values `12, 16, …, 36`, and `7 ≤ 12 - 5`. -/
theorem design_48 (h48 : Fintype.card ι = 48) (hk : finrank (ZMod 2) C = 24)
    (hsd : C.IsSelfDual) (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x)
    (h12 : ∀ x ∈ C, x ≠ 0 → 12 ≤ hammingNorm x) (T : Finset ι) (hT : #T = 5) :
    through C 12 T = 8 := by
  have hdual : C.dual = C := hsd
  have hW : lowWeights C.dual 5 ⊆ {12, 16, 20, 24, 28, 32, 36} := by
    intro v hv
    simp only [lowWeights, mem_image, mem_filter, mem_words, hdual] at hv
    obtain ⟨u, ⟨hu, hne, hle⟩, rfl⟩ := hv
    have h := weight_cases hsd h12 hu
    obtain ⟨k, hk⟩ := h4 u hu
    have h0 : hammingNorm u ≠ 0 := by rwa [Ne, hammingNorm_eq_zero]
    rw [h48] at h hle
    simp only [mem_insert, mem_singleton]
    omega
  have hcard : #(lowWeights C.dual 5) + 5 ≤ 12 := by
    have := card_le_card hW
    have h7 : #({12, 16, 20, 24, 28, 32, 36} : Finset ℕ) = 7 := by decide
    omega
  obtain ⟨T₀, -, hT₀⟩ := exists_subset_card_eq (n := 5) (s := (univ : Finset ι))
    (by rw [card_univ, h48]; omega)
  have hall : ∀ S : Finset ι, #S = 5 → through C 12 S = through C 12 T₀ := by
    intro S hS
    have := assmusMattson h12 hcard 12 hS hT₀
    rwa [hdual] at this
  have := mul_choose_eq hall
  rw [(weights_48 h48 hk hsd h4 h12).1, h48] at this
  have hc1 : (48 : ℕ).choose 5 = 1712304 := by
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide
  have hc2 : (12 : ℕ).choose 5 = 792 := by decide
  rw [hc1, hc2] at this
  rw [hall T hT]
  omega

end LinearCode.ExtremalTypeII

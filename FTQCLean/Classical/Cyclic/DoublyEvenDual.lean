/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.Dual
import FTQCLean.Classical.Cyclic.BCHBound
import FTQCLean.Binary.F2

/-!
# Self-orthogonal binary cyclic codes of odd length are doubly even (Steane's conjecture)

Steane, *Efficient fault-tolerant quantum computing*, Nature 399 (1999), arXiv:quant-ph/9809054,
§4, writes: "It can be shown that the dual of double- and triple-error correcting BCH codes of
length 2^m − 1 is doubly even when m > 3 [31], and I conjecture that the dual of a BCH code of
length 2^m −1 is doubly even whenever the code contains its dual. I have checked that this
conjecture is satisfied for n ≤ 127 by examining the parity check matrices."

This file proves the conjecture, for every binary cyclic code of odd length, BCH or not.

## Main statements

* `CyclicCode.four_dvd_of_orthogonal_shifts`: for odd `n`, a binary word `x` of length `n`
  orthogonal to all its cyclic shifts, itself included, has weight divisible by `4`.
* `CyclicCode.four_dvd_hammingNorm`: every word of a binary cyclic code of odd length contained
  in its dual has weight divisible by `4`.
* `CyclicCode.four_dvd_hammingNorm_dual`: if a binary cyclic code of odd length contains its
  dual, the dual is doubly even.
* `CyclicCode.steane_conjecture`: Steane's statement, for the BCH codes `gen n (bchGen 𝔽₂ α b δ)`
  of length `n = 2^m − 1`, `m ≥ 1`.

## Proof

Let `a_i ∈ {0, 1}` lift `x_i` to `ℕ` and `c_k = ∑_i a_i a_{i+k}` for `k ∈ ℤ/n`. Then:
- `∑_k c_k = wt(x)²` and `c_0 = wt(x)`;
- `c_k ≡ x · σ^k x ≡ 0 (mod 2)` for every `k`;
- `c_{−k} = c_k`.

Since `n` is odd, `k ↦ −k` has no fixed point except `0`. So the `k ≠ 0` split into the classes
`{k, −k}`, and their contributions together are divisible by `4`. Hence `wt² ≡ wt (mod 4)`, and
`wt` is even (`k = 0`). So `4 ∣ wt`.

## What is stronger and what is not proved

* Stronger than the source: any binary cyclic code of odd length, not only BCH codes. For a word
  orthogonal to its non-trivial shifts but of odd weight, the same argument gives `wt ≡ 1 (mod 4)`;
  this is not stated here.
* Not proved: Steane's consequence that `[[255, 143, 15]]` has the transversal gates of his
  Lemma 4. That needs the parameters of that BCH code, which are not computed here.
* Prior art: the statement also follows from McEliece's divisibility theorem for cyclic codes
  (1972). I did not find it stated as a theorem in Huffman–Pless or MacWilliams–Sloane in a web
  search, and did not check the books themselves; it is probably folklore.
-/

open Finset Polynomial

namespace CyclicCode

/-- The `0/1` lift of a binary word. -/
def lift01 {n : ℕ} (x : ZMod n → ZMod 2) (i : ZMod n) : ℕ := if x i = 0 then 0 else 1

theorem cast_lift01 {n : ℕ} (x : ZMod n → ZMod 2) (i : ZMod n) :
    ((lift01 x i : ℕ) : ZMod 2) = x i := by
  unfold lift01
  generalize x i = y
  fin_cases y <;> rfl

theorem lift01_mul_self {n : ℕ} (x : ZMod n → ZMod 2) (i : ZMod n) :
    lift01 x i * lift01 x i = lift01 x i := by
  unfold lift01; split_ifs <;> rfl

variable {n : ℕ} [NeZero n]

theorem sum_lift01 (x : ZMod n → ZMod 2) : ∑ i, lift01 x i = hammingNorm x := by
  rw [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold lift01
  split_ifs <;> simp_all

/-- The cyclic autocorrelation `c_k = ∑_i a_i a_{i+k}`. -/
def corr (x : ZMod n → ZMod 2) (k : ZMod n) : ℕ := ∑ i, lift01 x i * lift01 x (i + k)

theorem sum_corr (x : ZMod n → ZMod 2) : ∑ k, corr x k = (hammingNorm x) ^ 2 := by
  rw [← sum_lift01, sq, Finset.sum_mul_sum]
  simp only [corr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Fintype.sum_equiv (Equiv.addLeft i) _ _ fun k => rfl

theorem corr_zero (x : ZMod n → ZMod 2) : corr x 0 = hammingNorm x := by
  rw [corr, ← sum_lift01]
  exact Finset.sum_congr rfl fun i _ => by rw [add_zero, lift01_mul_self]

theorem corr_neg (x : ZMod n → ZMod 2) (k : ZMod n) : corr x (-k) = corr x k := by
  refine Fintype.sum_equiv (Equiv.addRight (-k)) _ _ fun i => ?_
  simp only [Equiv.coe_addRight, neg_add_cancel_right]
  ring

theorem two_dvd_corr {x : ZMod n → ZMod 2} {k : ZMod n}
    (hk : x ⬝ᵥ (fun i => x (i + k)) = 0) : 2 ∣ corr x k := by
  rw [← ZMod.natCast_eq_zero_iff, corr, Nat.cast_sum]
  simpa only [Nat.cast_mul, cast_lift01, dotProduct] using hk

/-- The classes `{k, −k}`, `k ≠ 0`, of `ℤ/n` for odd `n`: their representatives with
`2 k.val < n`. -/
def half (n : ℕ) [NeZero n] : Finset (ZMod n) := univ.filter fun k => k ≠ 0 ∧ 2 * k.val < n

theorem sum_ne_zero_eq (hn : Odd n) (f : ZMod n → ℕ) (hf : ∀ k, f (-k) = f k) :
    ∑ k ∈ univ.erase 0, f k = 2 * ∑ k ∈ half n, f k := by
  have hdisj : Disjoint (half n) ((half n).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk'
    simp only [half, Finset.mem_filter, Finset.mem_univ, true_and] at hk hj
    rw [ZMod.neg_val] at hk
    simp only [hj.1, ↓reduceIte] at hk
    have := ZMod.val_lt j
    omega
  have hunion : univ.erase (0 : ZMod n) = half n ∪ (half n).image Neg.neg := by
    ext k
    simp only [half, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, Finset.mem_image]
    constructor
    · intro hk
      by_cases h2 : 2 * k.val < n
      · exact Or.inl ⟨hk, h2⟩
      · refine Or.inr ⟨-k, ⟨neg_ne_zero.2 hk, ?_⟩, neg_neg k⟩
        rw [ZMod.neg_val]
        simp only [hk, ↓reduceIte]
        obtain ⟨r, hr⟩ := hn
        have := ZMod.val_lt k
        omega
    · rintro (⟨hk, -⟩ | ⟨j, ⟨hj, -⟩, rfl⟩)
      · exact hk
      · exact neg_ne_zero.2 hj
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image fun a _ b _ h => neg_injective h, two_mul]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => hf k)

/-- **Doubly even weight.** For odd `n`, a binary word orthogonal to all its cyclic shifts
(itself included) has weight divisible by `4`. -/
theorem four_dvd_of_orthogonal_shifts (hn : Odd n) {x : ZMod n → ZMod 2}
    (hx : ∀ k : ZMod n, x ⬝ᵥ (fun i => x (i + k)) = 0) : 4 ∣ hammingNorm x := by
  have hsum := sum_corr x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), corr_zero,
    sum_ne_zero_eq hn _ (corr_neg x)] at hsum
  have hhalf : 2 ∣ ∑ k ∈ half n, corr x k := Finset.dvd_sum fun k _ => two_dvd_corr (hx k)
  have h0 : 2 ∣ hammingNorm x := corr_zero x ▸ two_dvd_corr (hx 0)
  obtain ⟨u, hu⟩ := h0
  obtain ⟨b, hb⟩ := hhalf
  rw [hu, hb] at hsum
  have h4 : 4 * (u * u) = 2 * u + 4 * b := by
    have h2 : (2 * u) ^ 2 = 4 * (u * u) := by ring
    omega
  rw [hu]
  generalize u * u = v at h4
  omega

/-- A shift of a codeword of a cyclic code, written with `+ k`, is a codeword. -/
theorem shift_add_mem {C : LinearCode (ZMod 2) (ZMod n)} (hC : IsCyclic C) {x : ZMod n → ZMod 2}
    (hx : x ∈ C) (k : ZMod n) : (fun i => x (i + k)) ∈ C := by
  have h := shift_iterate_mem hC (-k).val hx
  rw [shift_iterate] at h
  simpa only [ZMod.natCast_zmod_val, sub_neg_eq_add] using h

/-- **Self-orthogonal binary cyclic codes of odd length are doubly even.** -/
theorem four_dvd_hammingNorm (hn : Odd n) {C : LinearCode (ZMod 2) (ZMod n)} (hC : IsCyclic C)
    (hso : C ≤ C.dual) {x : ZMod n → ZMod 2} (hx : x ∈ C) : 4 ∣ hammingNorm x :=
  four_dvd_of_orthogonal_shifts hn fun k =>
    LinearCode.mem_dual.1 (hso (shift_add_mem hC hx k)) x hx

/-- **The dual of a dual-containing binary cyclic code of odd length is doubly even.** -/
theorem four_dvd_hammingNorm_dual (hn : Odd n) {C : LinearCode (ZMod 2) (ZMod n)}
    (hC : IsCyclic C) (hdc : C.dual ≤ C) {y : ZMod n → ZMod 2} (hy : y ∈ C.dual) :
    4 ∣ hammingNorm y := by
  refine four_dvd_hammingNorm hn hC.dual ?_ hy
  rw [LinearCode.dual_dual]
  exact hdc

end CyclicCode

namespace CyclicCode

variable {L : Type*} [Field L] [Algebra (ZMod 2) L]

/-- **Steane's conjecture** (arXiv:quant-ph/9809054, §4): "the dual of a BCH code of length
2^m −1 is doubly even whenever the code contains its dual." Here the BCH code is
`gen n (bchGen 𝔽₂ α b δ)`, with `n = 2^m − 1`, any `α` in an extension of `𝔽₂`, any `b`, `δ`.
The instance `NeZero (2 ^ m - 1)`, needed to form the dual on `ZMod (2 ^ m - 1)`, follows from
`1 ≤ m`. -/
theorem steane_conjecture {m : ℕ} (hm : 1 ≤ m) [NeZero (2 ^ m - 1)] (α : L) (b δ : ℕ)
    (hdc : (gen (2 ^ m - 1) (bchGen (ZMod 2) α b δ)).dual ≤ gen (2 ^ m - 1) (bchGen (ZMod 2) α b δ))
    {y : ZMod (2 ^ m - 1) → ZMod 2} (hy : y ∈ (gen (2 ^ m - 1) (bchGen (ZMod 2) α b δ)).dual) :
    4 ∣ hammingNorm y := by
  have hn : Odd (2 ^ m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨2 ^ k - 1, ?_⟩
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ]
    omega
  exact four_dvd_hammingNorm_dual hn (isCyclic_gen _) hdc hy

end CyclicCode

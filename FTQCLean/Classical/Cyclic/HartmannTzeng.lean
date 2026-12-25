/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Hartmann–Tzeng bound

The BCH bound says that a cyclic code whose generator has `δ - 1` consecutive zeros
`α^b, …, α^{b+δ-2}` has minimum distance at least `δ`. The **Hartmann–Tzeng bound**
(Hartmann–Tzeng 1972) allows several such runs: if the zeros include
`α^{b + i c₁ + j c₂}` for `0 ≤ i ≤ δ - 2` and `0 ≤ j ≤ s`, with `gcd(n, c₁) = 1` and
`gcd(n, c₂) < δ`, then every nonzero codeword has weight at least `δ + s`.

## Main results

* `CyclicCode.eq_zero_of_sum_pow`: if `∑_i w_i β_i^j = 0` for `j < s` with distinct nodes `β_i`
  and at most `s` nonzero weights, all weights vanish: the nonzero weights solve a Vandermonde
  system.
* `CyclicCode.aeval_toPoly_eq_zero`: a codeword `c` of `gen g` has `c(β) = ∑_i c_i β^i = 0` at
  every root `β` of `g` with `β^n = 1`, since `c(X) ≡ g(X) f(X)` modulo `X^n - 1`. At
  `β = α^{b + j}` this is a power sum in the distinct nodes `α^i` with weights `c_i α^{b i}`.
* `CyclicCode.eq_zero_of_sum_pow_pow`: the field-level statement. If
  `∑_k w_k u_k^i v_k^j = 0` for `i < δ - 1` and `j ≤ s`, the nodes `u_k` are distinct, every fibre
  of `v` has fewer than `δ` points, and fewer than `δ + s` weights are nonzero, then all weights
  vanish. The proof is by induction on `s`; multiplying by `v_k - v_{k₀}` removes one run of zeros
  and the whole fibre of `k₀`.
* `CyclicCode.card_fiber_le`: in `ZMod n` the fibres of `k ↦ α^{c k}` have at most `gcd(n, c)`
  points.
* `CyclicCode.le_hammingNorm_of_aeval_eq_zero`: the bound for the zeros of the polynomial of one
  word, times a constant `β`; `CyclicCode.hartmannTzeng_bound`: the Hartmann–Tzeng bound.
* `CyclicCode.bch_bound_coprime`: the BCH bound for zeros in arithmetic progression with step
  coprime to `n`.
-/

open Polynomial Finset Module

namespace CyclicCode

variable {L : Type*} [Field L]

/-- **Power sums with few nonzero weights vanish.** If `∑_i w_i β_i^j = 0` for all `j < s`, the
nodes `β_i` are distinct and at most `s` weights are nonzero, then all weights vanish. -/
theorem eq_zero_of_sum_pow [DecidableEq L] {ι : Type*} [Fintype ι] {β : ι → L}
    (hβ : Function.Injective β) {w : ι → L} {s : ℕ}
    (h : ∀ j < s, ∑ i, w i * β i ^ j = 0) (hw : #{i | w i ≠ 0} ≤ s) : w = 0 := by
  classical
  -- a Vandermonde system for the nonzero weights
  set T : Finset ι := {i | w i ≠ 0}
  have h0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (f := fun j => β (T.equivFin.symm j)) (v := fun j => w (T.equivFin.symm j))
    (hβ.comp (Subtype.val_injective.comp T.equivFin.symm.injective)) fun j => by
      rw [T.equivFin.symm.sum_comp fun i : T => w i * β i ^ (j : ℕ),
        Finset.sum_coe_sort T fun i => w i * β i ^ (j : ℕ), ← h j (j.isLt.trans_le hw)]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        rw [show w i = 0 by simpa [T] using hi, zero_mul]
  funext i
  by_contra hi
  have := congrFun h0 (T.equivFin ⟨i, by simpa [T] using hi⟩)
  exact hi (by simpa using this)

/-- **Power sums in two variables.** If `∑_k w_k u_k^i v_k^j = 0` for all `i < δ - 1` and
`j ≤ s`, the nodes `u_k` are distinct, every fibre of `v` has fewer than `δ` points and fewer than
`δ + s` weights are nonzero, then all weights vanish. -/
theorem eq_zero_of_sum_pow_pow [DecidableEq L] {ι : Type*} [Fintype ι] {u v : ι → L}
    (hu : Function.Injective u) {δ : ℕ} (hfib : ∀ k, #{k' | v k' = v k} < δ) (s : ℕ)
    {w : ι → L} (h : ∀ i < δ - 1, ∀ j ≤ s, ∑ k, w k * u k ^ i * v k ^ j = 0)
    (hw : #{k | w k ≠ 0} < δ + s) : w = 0 := by
  induction s generalizing w with
  | zero =>
    refine eq_zero_of_sum_pow (s := δ - 1) hu (fun i hi => ?_) (by omega)
    simpa using h i hi 0 le_rfl
  | succ s ih =>
    by_contra hne
    obtain ⟨k₀, hk₀⟩ : ∃ k, w k ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hne (funext h')
    set w' : ι → L := fun k => w k * (v k - v k₀)
    have hw' : w' = 0 := by
      refine ih (fun i hi j hj => ?_) ?_
      · have h1 := h i hi (j + 1) (by omega)
        have h2 := h i hi j (by omega)
        calc ∑ k, w' k * u k ^ i * v k ^ j
            = ∑ k, w k * u k ^ i * v k ^ (j + 1) - v k₀ * ∑ k, w k * u k ^ i * v k ^ j := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [w']
              ring
          _ = 0 := by rw [h1, h2, mul_zero, sub_zero]
      · have hss : Finset.filter (fun k => w' k ≠ 0) univ ⊂
            Finset.filter (fun k => w k ≠ 0) univ := by
          refine (Finset.ssubset_iff_of_subset fun k hk => ?_).2 ⟨k₀, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w'] at hk ⊢
            exact left_ne_zero_of_mul hk
          · simpa using hk₀
          · simp [w']
        have := Finset.card_lt_card hss
        omega
    have hsub : Finset.filter (fun k => w k ≠ 0) univ ⊆
        Finset.filter (fun k' => v k' = v k₀) univ := fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have := congrFun hw' k
      simpa only [w', Pi.zero_apply, mul_eq_zero, hk, false_or, sub_eq_zero] using this
    exact hne (eq_zero_of_sum_pow hu (fun i hi => by simpa using h i hi 0 (Nat.zero_le _))
      ((Finset.card_le_card hsub).trans (by have := hfib k₀; omega)))

variable {n : ℕ} [NeZero n]

/-- The fibres of `k ↦ (α^k)^c` on `ZMod n` have at most `gcd(n, c)` points. -/
theorem card_fiber_le [DecidableEq L] {α : L} (hα : IsPrimitiveRoot α n) (c : ℕ) (k : ZMod n) :
    #{k' : ZMod n | (α ^ k'.val) ^ c = (α ^ k.val) ^ c} ≤ n.gcd c := by
  classical
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hn : 0 < n.gcd c := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne n))
  have hk0 : α ^ k.val ≠ 0 := pow_ne_zero _ hα0
  refine (Finset.card_le_card_of_injOn (t := nthRootsFinset (n.gcd c) (1 : L))
    (fun k' => α ^ k'.val * (α ^ k.val)⁻¹)
    (fun k' hk' => ?_) fun k₁ _ k₂ _ h12 => ?_).trans ?_
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk'
    rw [Finset.mem_coe, mem_nthRootsFinset hn, pow_gcd_eq_one]
    refine ⟨?_, ?_⟩
    · rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm k'.val, mul_comm k.val, pow_mul,
        pow_mul α n, hα.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    · rw [mul_pow, inv_pow, hk', mul_inv_cancel₀ (pow_ne_zero _ hk0)]
  · have := mul_right_cancel₀ (inv_ne_zero hk0) h12
    exact ZMod.val_injective n (hα.pow_inj (ZMod.val_lt k₁) (ZMod.val_lt k₂) this)
  · rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

variable {K : Type*} [Field K] [Algebra K L]

omit [NeZero n] in
/-- Evaluating the polynomial of a word at `β`. -/
theorem aeval_toPoly [NeZero n] (c : ZMod n → K) (β : L) :
    aeval β (toPoly K c) = ∑ i, algebraMap K L (c i) * β ^ i.val := by
  simp [toPoly, map_sum, aeval_monomial]

/-- **Roots of codewords.** A codeword of `gen g` vanishes at every root `β` of `g` with
`β^n = 1`. -/
theorem aeval_toPoly_eq_zero {g : K[X]} {c : ZMod n → K} (hc : c ∈ gen n g) {β : L}
    (hβn : β ^ n = 1) (hβ : aeval β g = 0) : aeval β (toPoly K c) = 0 := by
  obtain ⟨f, hf⟩ := mem_gen.1 hc
  have h1 : fold K n (toPoly K c - g * f) = 0 := by rw [map_sub, fold_toPoly, hf, sub_self]
  obtain ⟨q, hq⟩ := (fold_eq_zero_iff _).1 h1
  have h2 : aeval β (toPoly K c - g * f) = 0 := by
    rw [hq, map_mul]
    simp [hβn]
  rw [map_sub, map_mul, hβ, zero_mul, sub_zero] at h2
  exact h2

/-- **Weight from zeros.** Let `α` be a primitive `n`-th root of unity, `β ≠ 0`,
`gcd(n, c₁) = 1` and `gcd(n, c₂) < δ`. If the polynomial of a nonzero word vanishes at
`β α^{i c₁ + j c₂}` for all `i < δ - 1` and `j ≤ s`, the word has weight at least `δ + s`. -/
theorem le_hammingNorm_of_aeval_eq_zero [DecidableEq K] {α β : L} (hα : IsPrimitiveRoot α n)
    (hβ : β ≠ 0) {c₁ c₂ δ : ℕ} (s : ℕ) (hc₁ : n.Coprime c₁) (hc₂ : n.gcd c₂ < δ) {c : ZMod n → K}
    (h : ∀ i < δ - 1, ∀ j ≤ s, aeval (β * α ^ (i * c₁ + j * c₂)) (toPoly K c) = 0)
    (hne : c ≠ 0) : δ + s ≤ hammingNorm c := by
  classical
  by_contra hlt
  push Not at hlt
  have hu : Function.Injective fun k : ZMod n => (α ^ k.val) ^ c₁ := by
    intro k k' h
    simp only at h
    rw [← pow_mul, ← pow_mul, mul_comm k.val, mul_comm k'.val, pow_mul, pow_mul] at h
    exact ZMod.val_injective n
      ((hα.pow_of_coprime c₁ hc₁.symm).pow_inj (ZMod.val_lt k) (ZMod.val_lt k') h)
  have hw0 := eq_zero_of_sum_pow_pow (w := fun k => algebraMap K L (c k) * β ^ k.val) hu
    (fun k => (card_fiber_le hα c₂ k).trans_lt hc₂) s (fun i hi j hj => by
      rw [← h i hi j hj, aeval_toPoly]
      exact Finset.sum_congr rfl fun k _ => by ring) (by simpa [hβ, hammingNorm] using hlt)
  exact hne (funext fun k => by simpa [hβ] using congrFun hw0 k)

/-- Weight from one run of zeros `β, β α^c, …, β α^{(δ-2) c}` with `gcd(n, c) = 1`. -/
theorem le_hammingNorm_of_progression [DecidableEq K] {α β : L} (hα : IsPrimitiveRoot α n)
    (hβ : β ≠ 0) {c δ : ℕ} (hc : n.Coprime c) {x : ZMod n → K}
    (h : ∀ i < δ - 1, aeval (β * α ^ (i * c)) (toPoly K x) = 0) (hne : x ≠ 0) :
    δ ≤ hammingNorm x := by
  rcases Nat.lt_or_ge δ 2 with hδ | hδ
  · have : 0 < hammingNorm x := hammingNorm_pos_iff.2 hne
    omega
  refine le_hammingNorm_of_aeval_eq_zero (c₂ := 1) hα hβ 0 hc (by rw [Nat.gcd_one_right]; omega)
    (fun i hi j hj => ?_) hne
  obtain rfl : j = 0 := by omega
  simpa using h i hi

omit [NeZero n] in
theorem pow_pow_eq_one {α : L} (hα : IsPrimitiveRoot α n) (m : ℕ) : (α ^ m) ^ n = 1 := by
  rw [pow_right_comm, hα.pow_eq_one, one_pow]

/-- **The Hartmann–Tzeng bound.** Let `α` be a primitive `n`-th root of unity, `gcd(n, c₁) = 1`
and `gcd(n, c₂) < δ`. If `g` vanishes at `α^{b + i c₁ + j c₂}` for all `i < δ - 1` and `j ≤ s`,
every nonzero codeword of the cyclic code generated by `g` has weight at least `δ + s`. -/
theorem hartmannTzeng_bound [DecidableEq K] {α : L} (hα : IsPrimitiveRoot α n) {g : K[X]}
    {b c₁ c₂ δ : ℕ} (s : ℕ) (hc₁ : n.Coprime c₁) (hc₂ : n.gcd c₂ < δ)
    (hroots : ∀ i < δ - 1, ∀ j ≤ s, aeval (α ^ (b + i * c₁ + j * c₂)) g = 0)
    {c : ZMod n → K} (hc : c ∈ gen n g) (hne : c ≠ 0) : δ + s ≤ hammingNorm c :=
  le_hammingNorm_of_aeval_eq_zero hα (pow_ne_zero b (hα.ne_zero (NeZero.ne n))) s hc₁ hc₂
    (fun i hi j hj => by
      rw [← pow_add, ← add_assoc]
      exact aeval_toPoly_eq_zero hc (pow_pow_eq_one hα _) (hroots i hi j hj)) hne

/-- **The BCH bound with a coprime step.** If `gcd(n, c) = 1` and `g` vanishes at
`α^b, α^{b+c}, …, α^{b + (δ-2)c}`, every nonzero codeword of `gen g` has weight at least `δ`. -/
theorem bch_bound_coprime [DecidableEq K] {α : L} (hα : IsPrimitiveRoot α n) {g : K[X]}
    {b c δ : ℕ} (hc : n.Coprime c) (hroots : ∀ i < δ - 1, aeval (α ^ (b + i * c)) g = 0)
    {x : ZMod n → K} (hx : x ∈ gen n g) (hne : x ≠ 0) : δ ≤ hammingNorm x :=
  le_hammingNorm_of_progression hα (pow_ne_zero b (hα.ne_zero (NeZero.ne n))) hc
    (fun i hi => by
      rw [← pow_add]
      exact aeval_toPoly_eq_zero hx (pow_pow_eq_one hα _) (hroots i hi)) hne

end CyclicCode

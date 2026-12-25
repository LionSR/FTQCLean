/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.IQPSparseAnticoncentration
import Mathlib.Algebra.BigOperators.Field

/-!
# Anticoncentration of sparse random IQP circuits at depth `O(n log n)`

Hangleiter et al., arXiv:2404.19005, App. *Statistical model for second moment quantities of IQP
circuits*, Theorem `lem:ac`. From the exact second moment `IQP.Sparse.avgCollisionSparse_eq`,

`χ̄ + 1 = 2^n E ∑_x p(x)² = 2^{-n} ∑_{S ∈ {0,1,2,3}^n} (1 - pqw(S) / binom(n, 2))^ℓ`,

this file proves an upper bound that gives anticoncentration at depth of order `n log n`, the
order claimed by the source.

For a string `S`, let `nnz(S)` be its number of non-identity letters, `cnt_c(S)` the number of
letters equal to `c`, and `dev_c(S)` the number of non-identity letters different from `c`.
Every pair of a letter `c` and a non-identity letter `≠ c` is counted by `pqw`, so
`pqw(S) ≥ cnt_c(S) · dev_c(S)` (`IQP.Sparse.cnt_mul_dev_le_pqw`). A string with `pqw(S) > 0`
either has fewer than `3t` non-identity letters, or its most frequent letter `c` has
`cnt_c(S) ≥ t` and `dev_c(S) ≥ 1`, so that its term is at most `e^{-ℓ t dev_c(S) / binom(n, 2)}`.
Both families are summed by product formulas over the letters.

## Main statements

* `IQP.Sparse.two_pow_mul_avgCollisionSparse_le_split`: for `n ≥ 2`, `0 < x ≤ 1` and every
  `t, ℓ`,
  `2^n E ∑_x p(x)² ≤ 3 - 2^{1-n} + ((1 + 3x)/2)^n / x^{3t} + 3 ((1 + y)^n - 1)` with
  `y = exp (-ℓ t / binom(n, 2))`.
* `IQP.Sparse.two_pow_mul_avgCollisionSparse_le_of_depth`: for `n ≥ 30`, `0 < ε ≤ 1` and
  `ℓ ≥ 30 n log (12 n / ε)`, `2^n E ∑_x p(x)² ≤ 3 + ε/2 + 200^{-⌊n/30⌋}`.
* `IQP.Sparse.eventually_two_pow_mul_avgCollisionSparse_le`: **anticoncentration at depth
  `O(n log n)`**: for every `0 < ε ≤ 1` there is `N` with `2^n E ∑_x p(x)² ≤ 3 + ε`
  (`χ̄ ≤ 2 + ε`) for all `n ≥ N` and `ℓ ≥ 30 n log (12 n / ε)`.
* `IQP.Sparse.two_pow_mul_avgCollisionSparse_le_of_linear`: for `n ≥ 30` and `ℓ ≥ κ n`,
  `2^n E ∑_x p(x)² ≤ 4 + 3 (1 + e^{-κ/30})^n`; consequently
  `IQP.Sparse.tendsto_avgCollisionSparse_of_linear`: for `κ > 0` and `ℓ(n) ≥ κ n`, the average
  collision probability tends to `0`, so `χ̄ ∉ Ω(2^n)` at linear depth.

**Local fix (rate and constant of `lem:ac`):** the source states
`χ̄ ∈ 2 - 2^{-n+1} + p(n) 2^{-2ℓ/n}` for `ℓ ≥ (11/4) n log n`. The rate is false
(`FT/IQPSparseDivergence.lean`); what is proved here is `χ̄ ≤ 2 + ε` for
`ℓ ≥ 30 n log (12 n/ε)` and `n ≥ N(ε)`, with an explicit but larger constant than the source's.
The condition `n ≥ N(ε)` comes from the bound `200^{-⌊n/30⌋}` on the strings with fewer than
`3 ⌊n/30⌋` non-identity letters. The order `n log n` is necessary
(`IQP.Sparse.le_depth_of_two_pow_mul_avgCollisionSparse_le`, `FT/IQPSparseDivergence.lean`).
Documented in `docs/paper-gaps/bluvstein24_iqp_scope.tex`.
-/

open Finset Filter Topology

namespace IQP

namespace Sparse

variable {n : ℕ}

/-- The number of non-identity letters of a string `S ∈ {0,1,2,3}^n` (arXiv:2404.19005, proof of
`lem:ac`, `n_ℙ + n_𝕊 + n_ℚ`). -/
def nnz (S : Fin n → Fin 4) : ℕ := #{i | S i ≠ 0}

/-- The number of letters of `S` equal to `c` (arXiv:2404.19005, proof of `lem:ac`, the
`Q`-Hamming weight `n_Q(S)`). -/
def cnt (c : Fin 4) (S : Fin n → Fin 4) : ℕ := #{i | S i = c}

/-- The number of non-identity letters of `S` different from `c`. -/
def dev (c : Fin 4) (S : Fin n → Fin 4) : ℕ := #{i | S i ≠ 0 ∧ S i ≠ c}

/-- `pqw(S)` as a count of ordered pairs `i < j`. -/
theorem pqw_eq_card_prod (S : Fin n → Fin 4) :
    pqw S = #{q : Fin n × Fin n | q.1 < q.2 ∧ S q.1 ≠ 0 ∧ S q.2 ≠ 0 ∧ S q.1 ≠ S q.2} := by
  rw [pqw]
  refine card_bij (fun p _ => p.val) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨p.property, hp⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    exact ⟨⟨q, hq.1⟩, by simpa using hq.2, rfl⟩

/-- **Every pair of a letter `c` and a non-identity letter `≠ c` is counted by `pqw`**:
`cnt_c(S) · dev_c(S) ≤ pqw(S)` for `c ≠ 0` (arXiv:2404.19005, proof of `lem:ac`:
`pqw(S) = n_ℙ n_𝕊 + n_ℙ n_ℚ + n_𝕊 n_ℚ`). -/
theorem cnt_mul_dev_le_pqw {c : Fin 4} (hc : c ≠ 0) (S : Fin n → Fin 4) :
    cnt c S * dev c S ≤ pqw S := by
  rw [cnt, dev, pqw_eq_card_prod, ← card_product]
  refine card_le_card_of_injOn (fun q => (min q.1 q.2, max q.1 q.2)) ?_ ?_
  · intro q hq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    have hne : q.1 ≠ q.2 := by
      intro h; rw [h] at h1; exact h3 h1
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨min_lt_max.2 hne, ?_⟩
    rcases le_total q.1 q.2 with h | h
    · rw [min_eq_left h, max_eq_right h, h1]
      exact ⟨hc, h2, Ne.symm h3⟩
    · rw [min_eq_right h, max_eq_left h, h1]
      exact ⟨h2, hc, h3⟩
  · intro q hq q' hq' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hq hq'
    simp only [Prod.mk.injEq] at h
    obtain ⟨hm, hM⟩ := h
    have a1 := hq.1
    have a2 := hq.2.2
    have b1 := hq'.1
    have b2 := hq'.2.2
    rcases le_total q.1 q.2 with h | h <;> rcases le_total q'.1 q'.2 with h' | h'
    · rw [min_eq_left h, min_eq_left h'] at hm
      rw [max_eq_right h, max_eq_right h'] at hM
      exact Prod.ext hm hM
    · rw [min_eq_left h, min_eq_right h'] at hm
      rw [hm] at a1; exact absurd a1 b2
    · rw [min_eq_right h, min_eq_left h'] at hm
      rw [hm] at a2; exact absurd b1 a2
    · rw [min_eq_right h, min_eq_right h'] at hm
      rw [max_eq_left h, max_eq_left h'] at hM
      exact Prod.ext hM hm

/-- If every non-identity letter of `S` equals `c`, then `pqw(S) = 0`. -/
theorem pqw_eq_zero_of_dev_eq_zero {c : Fin 4} {S : Fin n → Fin 4} (h : dev c S = 0) :
    pqw S = 0 := by
  rw [dev, card_eq_zero, filter_eq_empty_iff] at h
  rw [pqw, card_eq_zero, filter_eq_empty_iff]
  rintro p - ⟨h1, h2, h3⟩
  have e1 : S p.val.1 = c := by by_contra e; exact h (mem_univ _) ⟨h1, e⟩
  have e2 : S p.val.2 = c := by by_contra e; exact h (mem_univ _) ⟨h2, e⟩
  exact h3 (e1.trans e2.symm)

/-- **The most frequent letter**: some non-identity letter `c` has `nnz(S) ≤ 3 cnt_c(S)`. -/
theorem exists_nnz_le_three_mul_cnt (S : Fin n → Fin 4) :
    ∃ c : Fin 4, c ≠ 0 ∧ nnz S ≤ 3 * cnt c S := by
  have hsplit : nnz S = cnt 1 S + cnt 2 S + cnt 3 S := by
    simp only [nnz, cnt, card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    generalize S i = a
    revert a; decide
  by_cases h1 : nnz S ≤ 3 * cnt 1 S
  · exact ⟨1, by decide, h1⟩
  by_cases h2 : nnz S ≤ 3 * cnt 2 S
  · exact ⟨2, by decide, h2⟩
  exact ⟨3, by decide, by omega⟩

/-- **Product formula over the letters**: `∑_S ∏_i g(S_i) = (∑_a g(a))^n`. -/
theorem sum_prod_letters (g : Fin 4 → ℝ) :
    ∑ S : Fin n → Fin 4, ∏ i, g (S i) = (∑ a, g a) ^ n := by
  rw [sum_pow', Fintype.piFinset_univ]

/-- `y^{#{i | P(S_i)}}` is the product of the letterwise weights `if P a then y else 1`. -/
theorem pow_card_filter_eq_prod (P : Fin 4 → Prop) [DecidablePred P] (y : ℝ)
    (S : Fin n → Fin 4) :
    y ^ #{i | P (S i)} = ∏ i, if P (S i) then y else 1 := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]

/-- `∑_S x^{nnz(S)} = (1 + 3x)^n`. -/
theorem sum_pow_nnz (x : ℝ) : ∑ S : Fin n → Fin 4, x ^ nnz S = (1 + 3 * x) ^ n := by
  simp only [nnz]
  simp_rw [pow_card_filter_eq_prod (fun a : Fin 4 => a ≠ 0) x]
  have h := sum_prod_letters (n := n) (fun a : Fin 4 => if a ≠ 0 then x else 1)
  rw [h]
  simp [Fin.sum_univ_four]
  ring

/-- `∑_S y^{dev_c(S)} = (2 + 2y)^n` for `c ≠ 0`. -/
theorem sum_pow_dev {c : Fin 4} (hc : c ≠ 0) (y : ℝ) :
    ∑ S : Fin n → Fin 4, y ^ dev c S = (2 + 2 * y) ^ n := by
  simp only [dev]
  simp_rw [pow_card_filter_eq_prod (fun a : Fin 4 => a ≠ 0 ∧ a ≠ c) y]
  have h := sum_prod_letters (n := n) (fun a : Fin 4 => if a ≠ 0 ∧ a ≠ c then y else 1)
  rw [h]
  congr 1
  fin_cases c
  · exact absurd rfl hc
  all_goals simp [Fin.sum_univ_four]; ring

/-- `y^d - 0^d` is `y^d` for `d ≥ 1` and `0` for `d = 0`; it is nonnegative for `y ≥ 0`. -/
theorem pow_sub_zero_pow_nonneg {y : ℝ} (hy : 0 ≤ y) (d : ℕ) : 0 ≤ y ^ d - 0 ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [zero_pow hd.ne', sub_zero]; exact pow_nonneg hy d

/-- **The termwise bound**: for `n ≥ 2`, `0 < x ≤ 1` and a string with `pqw(S) ≠ 0`,
`(1 - pqw(S)/binom(n, 2))^ℓ ≤ x^{nnz(S)} / x^{3t} + ∑_{c ∈ {1,2,3}} (y^{dev_c(S)} - 0^{dev_c(S)})`
with `y = exp (-ℓ t / binom(n, 2))` (arXiv:2404.19005, proof of `lem:ac`). -/
theorem term_le (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (t ℓ : ℕ)
    {S : Fin n → Fin 4} (hS : pqw S ≠ 0) :
    (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤ x ^ nnz S / x ^ (3 * t) +
      ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)),
        (Real.exp (-(ℓ * t / (n.choose 2 : ℝ))) ^ dev c S - 0 ^ dev c S) := by
  set y := Real.exp (-(ℓ * t / (n.choose 2 : ℝ))) with hy
  have hC : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hle : (pqw S : ℝ) ≤ n.choose 2 := by
    rw [← card_pair, pqw, ← Finset.card_univ]
    exact_mod_cast card_filter_le _ _
  have hb0 : 0 ≤ 1 - (pqw S : ℝ) / n.choose 2 := by
    rw [sub_nonneg, div_le_one hC]; exact hle
  have hb1 : 1 - (pqw S : ℝ) / n.choose 2 ≤ 1 := by
    have : 0 ≤ (pqw S : ℝ) / n.choose 2 := by positivity
    linarith
  have hsum0 : 0 ≤ ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)), (y ^ dev c S - 0 ^ dev c S) :=
    sum_nonneg fun c _ => pow_sub_zero_pow_nonneg (Real.exp_pos _).le _
  have hxt : 0 < x ^ (3 * t) := pow_pos hx0 _
  have hx' : 0 ≤ x ^ nnz S / x ^ (3 * t) := by positivity
  by_cases hsmall : nnz S < 3 * t
  · have h1 : 1 ≤ x ^ nnz S / x ^ (3 * t) := by
      rw [one_le_div hxt]
      exact pow_le_pow_of_le_one hx0.le hx1 hsmall.le
    have := pow_le_one₀ hb0 hb1 (n := ℓ)
    linarith
  · obtain ⟨c, hc, hmaj⟩ := exists_nnz_le_three_mul_cnt S
    have hcnt : t ≤ cnt c S := by omega
    have hdev : dev c S ≠ 0 := fun h => hS (pqw_eq_zero_of_dev_eq_zero h)
    have hpqw : t * dev c S ≤ pqw S :=
      (Nat.mul_le_mul_right _ hcnt).trans (cnt_mul_dev_le_pqw hc S)
    have hmem : c ∈ ({1, 2, 3} : Finset (Fin 4)) := by
      have h3 : ∀ c : Fin 4, c ≠ 0 → c ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
      exact h3 c hc
    have hone : y ^ dev c S - 0 ^ dev c S ≤
        ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)), (y ^ dev c S - 0 ^ dev c S) :=
      single_le_sum (f := fun c => y ^ dev c S - 0 ^ dev c S)
        (fun c _ => pow_sub_zero_pow_nonneg (Real.exp_pos _).le _) hmem
    have hkey : (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤ y ^ dev c S := by
      calc (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ
          ≤ Real.exp (-((pqw S : ℝ) / n.choose 2)) ^ ℓ :=
            pow_le_pow_left₀ hb0 (Real.one_sub_le_exp_neg _) ℓ
        _ = Real.exp (-(ℓ * (pqw S : ℝ) / n.choose 2)) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp (-(ℓ * ((t : ℝ) * dev c S) / n.choose 2)) := by
            apply Real.exp_le_exp.2
            have : (t : ℝ) * dev c S ≤ pqw S := by exact_mod_cast hpqw
            have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
            have := mul_le_mul_of_nonneg_left this hl
            have := div_le_div_of_nonneg_right this hC.le
            linarith
        _ = y ^ dev c S := by
            rw [hy, ← Real.exp_natCast_mul]; congr 1; ring
    rw [zero_pow hdev, sub_zero] at hone
    linarith

/-- **The split bound on the exact sum** (arXiv:2404.19005, proof of `lem:ac`): for `n ≥ 2`,
`0 < x ≤ 1` and every `t, ℓ`, with `y = exp (-ℓ t / binom(n, 2))`,
`∑_S (1 - pqw(S)/binom(n, 2))^ℓ ≤ (3 · 2^n - 2) + (1 + 3x)^n / x^{3t} + 3 ((2 + 2y)^n - 2^n)`. -/
theorem sum_le_split (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (t ℓ : ℕ) :
    ∑ S : Fin n → Fin 4, (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤
      (3 * 2 ^ n - 2) + (1 + 3 * x) ^ n / x ^ (3 * t) +
        3 * ((2 + 2 * Real.exp (-(ℓ * t / (n.choose 2 : ℝ)))) ^ n - 2 ^ n) := by
  set y := Real.exp (-(ℓ * t / (n.choose 2 : ℝ))) with hy
  set g : (Fin n → Fin 4) → ℝ := fun S => x ^ nnz S / x ^ (3 * t) +
    ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)), (y ^ dev c S - 0 ^ dev c S) with hg
  have hg0 : ∀ S, 0 ≤ g S := fun S => by
    have : 0 ≤ ∑ c ∈ ({1, 2, 3} : Finset (Fin 4)), (y ^ dev c S - 0 ^ dev c S) :=
      sum_nonneg fun c _ => pow_sub_zero_pow_nonneg (Real.exp_pos _).le _
    have : 0 ≤ x ^ nnz S / x ^ (3 * t) := by positivity
    simp only [hg]; linarith
  rw [← sum_filter_add_sum_filter_not univ (fun S : Fin n → Fin 4 => pqw S = 0)]
  have h0 : ∑ S ∈ univ.filter (fun S : Fin n → Fin 4 => pqw S = 0),
      (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ = 3 * 2 ^ n - 2 := by
    have h1 : ∀ S ∈ univ.filter (fun S : Fin n → Fin 4 => pqw S = 0),
        (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ = 1 := fun S hS => by
      rw [(mem_filter.1 hS).2]; simp
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, card_pqw_eq_zero]
    have h2 : 2 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
    rw [Nat.cast_sub h2]
    norm_num
  have h1 : ∑ S ∈ univ.filter (fun S : Fin n → Fin 4 => ¬ pqw S = 0),
      (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤ ∑ S, g S :=
    (sum_le_sum fun S hS => term_le hn hx0 hx1 t ℓ (mem_filter.1 hS).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => hg0 S)
  have h2 : ∑ S, g S = (1 + 3 * x) ^ n / x ^ (3 * t) + 3 * ((2 + 2 * y) ^ n - 2 ^ n) := by
    simp only [hg]
    rw [sum_add_distrib, ← Finset.sum_div, sum_pow_nnz, sum_comm]
    have h3 : ∀ c ∈ ({1, 2, 3} : Finset (Fin 4)),
        ∑ S : Fin n → Fin 4, (y ^ dev c S - 0 ^ dev c S) = (2 + 2 * y) ^ n - 2 ^ n := by
      intro c hc
      have hc0 : c ≠ 0 := by
        have h4 : ∀ c ∈ ({1, 2, 3} : Finset (Fin 4)), c ≠ 0 := by decide
        exact h4 c hc
      rw [sum_sub_distrib, sum_pow_dev hc0, sum_pow_dev hc0]
      norm_num
    rw [sum_congr rfl h3, sum_const]
    simp
  linarith

/-- **Explicit upper bound for sparse random IQP circuits** (arXiv:2404.19005, Theorem `lem:ac`,
non-asymptotic form): for `n ≥ 2`, `0 < x ≤ 1` and every `t, ℓ`,
`2^n E ∑_x p(x)² ≤ 3 - 2^{1-n} + ((1 + 3x)/2)^n / x^{3t} + 3 ((1 + y)^n - 1)` with
`y = exp (-ℓ t / binom(n, 2))`.

**Local fix (rate and constant of `lem:ac`):** replaces the printed rate `p(n) 2^{-2ℓ/n}`; see
`docs/paper-gaps/bluvstein24_iqp_scope.tex`. -/
theorem two_pow_mul_avgCollisionSparse_le_split (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) (t ℓ : ℕ) :
    2 ^ n * avgCollisionSparse n ℓ ≤ 3 - 2 / 2 ^ n + ((1 + 3 * x) / 2) ^ n / x ^ (3 * t) +
      3 * ((1 + Real.exp (-(ℓ * t / (n.choose 2 : ℝ)))) ^ n - 1) := by
  set y := Real.exp (-(ℓ * t / (n.choose 2 : ℝ))) with hy
  rw [avgCollisionSparse_eq ℓ hn]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  calc ((2 : ℝ) ^ n)⁻¹ * ∑ S : Fin n → Fin 4, (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ
      ≤ ((2 : ℝ) ^ n)⁻¹ * ((3 * 2 ^ n - 2) + (1 + 3 * x) ^ n / x ^ (3 * t) +
        3 * ((2 + 2 * y) ^ n - 2 ^ n)) :=
        mul_le_mul_of_nonneg_left (sum_le_split hn hx0 hx1 t ℓ) (by positivity)
    _ = 3 - 2 / 2 ^ n + ((1 + 3 * x) / 2) ^ n / x ^ (3 * t) + 3 * ((1 + y) ^ n - 1) := by
        have e1 : (2 + 2 * y) ^ n = 2 ^ n * (1 + y) ^ n := by rw [← mul_pow]; ring
        have e2 : ((1 + 3 * x) / 2) ^ n = (1 + 3 * x) ^ n / 2 ^ n := div_pow _ _ _
        rw [e1, e2]
        have hx : (0 : ℝ) < x ^ (3 * t) := pow_pos hx0 _
        field_simp

/-- The polynomial term at `x = 1/9`, `t = ⌊n/30⌋`: `((1 + 3/9)/2)^n / 9^{-3t} ≤ 200^{-t}`. -/
theorem few_letters_le (n : ℕ) :
    ((1 + 3 * (1 / 9 : ℝ)) / 2) ^ n / (1 / 9 : ℝ) ^ (3 * (n / 30)) ≤ (1 / 200 : ℝ) ^ (n / 30) := by
  set t := n / 30
  have ht : 30 * t ≤ n := by omega
  have e : (1 + 3 * (1 / 9 : ℝ)) / 2 = 2 / 3 := by norm_num
  rw [e, pow_mul]
  have h1 : ((2 : ℝ) / 3) ^ n ≤ ((2 : ℝ) / 3) ^ (30 * t) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
  have h9 : (0 : ℝ) < ((1 / 9 : ℝ) ^ 3) ^ t := by positivity
  rw [div_le_iff₀ h9, ← mul_pow]
  calc ((2 : ℝ) / 3) ^ n ≤ (((2 : ℝ) / 3) ^ 30) ^ t := by rw [← pow_mul]; exact h1
    _ ≤ (1 / 200 * (1 / 9) ^ 3 : ℝ) ^ t :=
        pow_le_pow_left₀ (by positivity) (by norm_num) t

/-- For `n ≥ 30` and `t = ⌊n/30⌋`: `ℓ / (30 n) ≤ ℓ t / binom(n, 2)`. -/
theorem div_thirty_le (hn : 30 ≤ n) (ℓ : ℕ) :
    (ℓ : ℝ) / (30 * n) ≤ ℓ * (n / 30 : ℕ) / (n.choose 2 : ℝ) := by
  have hC : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hCn : n.choose 2 ≤ 30 * n * (n / 30) := by
    have h1 : n.choose 2 * 2 ≤ n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_le_self _ _
    have h2 : n ≤ 60 * (n / 30) := by omega
    have h3 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  have hCn' : (n.choose 2 : ℝ) ≤ 30 * n * (n / 30 : ℕ) := by exact_mod_cast hCn
  rw [div_le_div_iff₀ (by positivity) hC]
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hCn' hl]

/-- **Anticoncentration of sparse random IQP circuits at depth `O(n log n)`, explicit form**
(arXiv:2404.19005, Theorem `lem:ac`, first conclusion): for `n ≥ 30`, `0 < ε ≤ 1` and
`ℓ ≥ 30 n log (12 n / ε)` layers, `2^n E ∑_x p(x)² ≤ 3 + ε/2 + 200^{-⌊n/30⌋}`.

**Local fix (rate and constant of `lem:ac`):** the depth `30 n log (12 n/ε)` and the additive
`200^{-⌊n/30⌋}` replace the printed `(11/4) n log n` and `p(n) 2^{-2ℓ/n}`; see
`docs/paper-gaps/bluvstein24_iqp_scope.tex`. -/
theorem two_pow_mul_avgCollisionSparse_le_of_depth (hn : 30 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {ℓ : ℕ} (hℓ : 30 * n * Real.log (12 * n / ε) ≤ ℓ) :
    2 ^ n * avgCollisionSparse n ℓ ≤ 3 + ε / 2 + (1 / 200 : ℝ) ^ (n / 30) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set y := Real.exp (-(ℓ * (n / 30 : ℕ) / (n.choose 2 : ℝ))) with hy
  have hbound := two_pow_mul_avgCollisionSparse_le_split (n := n) (by omega)
    (x := 1 / 9) (by norm_num) (by norm_num) (n / 30) ℓ
  rw [← hy] at hbound
  have hp := few_letters_le n
  -- `n y ≤ ε / 12`
  have hlog : Real.log (12 * n / ε) ≤ ℓ * (n / 30 : ℕ) / (n.choose 2 : ℝ) := by
    refine le_trans ?_ (div_thirty_le hn ℓ)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hy1 : y ≤ ε / (12 * n) := by
    rw [hy]
    calc Real.exp (-(ℓ * (n / 30 : ℕ) / (n.choose 2 : ℝ)))
        ≤ Real.exp (-Real.log (12 * n / ε)) := Real.exp_le_exp.2 (by linarith)
      _ = ε / (12 * n) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hny : n * y ≤ ε / 12 := by
    calc (n : ℝ) * y ≤ n * (ε / (12 * n)) := mul_le_mul_of_nonneg_left hy1 hn0.le
      _ = ε / 12 := by field_simp
  have hpow : (1 + y) ^ n ≤ Real.exp (n * y) := by
    calc (1 + y) ^ n ≤ Real.exp y ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) n
      _ = Real.exp (n * y) := by rw [← Real.exp_natCast_mul]
  have hexp : Real.exp (n * y) - 1 ≤ 2 * (n * y) := by
    have hny0 : 0 ≤ (n : ℝ) * y := by positivity
    have habs : |(n : ℝ) * y| ≤ 1 := by rw [abs_of_nonneg hny0]; linarith
    have := Real.abs_exp_sub_one_le habs
    rw [abs_of_nonneg hny0] at this
    linarith [le_abs_self (Real.exp (n * y) - 1)]
  have h2n : 0 ≤ 2 / (2 : ℝ) ^ n := by positivity
  linarith

/-- **Anticoncentration of sparse random IQP circuits at depth `O(n log n)`** (arXiv:2404.19005,
Theorem `lem:ac`, first conclusion, corrected): for every `0 < ε ≤ 1` there is `N` such that for
all `n ≥ N` and `ℓ ≥ 30 n log (12 n / ε)`, `2^n E ∑_x p(x)² ≤ 3 + ε`, i.e. `χ̄ ≤ 2 + ε`.

**Local fix (rate and constant of `lem:ac`):** see
`two_pow_mul_avgCollisionSparse_le_of_depth` and `docs/paper-gaps/bluvstein24_iqp_scope.tex`. -/
theorem eventually_two_pow_mul_avgCollisionSparse_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ℓ : ℕ, 30 * n * Real.log (12 * n / ε) ≤ ℓ →
      2 ^ n * avgCollisionSparse n ℓ ≤ 3 + ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 200 : ℝ) < 1 by norm_num)
  refine ⟨30 * (k + 1), fun n hn ℓ hℓ => ?_⟩
  have h := two_pow_mul_avgCollisionSparse_le_of_depth (n := n) (by omega) hε hε1 hℓ
  have hk' : (1 / 200 : ℝ) ^ (n / 30) ≤ (1 / 200) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- **The collision probability at linear depth** (arXiv:2404.19005, Theorem `lem:ac`, second
conclusion `eq:diverging`): for `n ≥ 30` and `ℓ ≥ κ n`,
`2^n E ∑_x p(x)² ≤ 4 + 3 (1 + e^{-κ/30})^n`. For `κ > 0` this is `o(2^n)`.

**Local fix (the order of divergence in `eq:diverging`):** the source states `χ̄ ∈ Ω(2^n)` for
`ℓ ∈ O(n)`; at `ℓ ≥ κ n` with `κ > 0` the growth is at most `(1 + e^{-κ/30})^n`; see
`docs/paper-gaps/bluvstein24_iqp_scope.tex`. -/
theorem two_pow_mul_avgCollisionSparse_le_of_linear (hn : 30 ≤ n) {κ : ℝ} {ℓ : ℕ}
    (hℓ : κ * n ≤ ℓ) :
    2 ^ n * avgCollisionSparse n ℓ ≤ 4 + 3 * (1 + Real.exp (-(κ / 30))) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set y := Real.exp (-(ℓ * (n / 30 : ℕ) / (n.choose 2 : ℝ))) with hy
  have hbound := two_pow_mul_avgCollisionSparse_le_split (n := n) (by omega)
    (x := 1 / 9) (by norm_num) (by norm_num) (n / 30) ℓ
  rw [← hy] at hbound
  have hp := few_letters_le n
  have hp1 : (1 / 200 : ℝ) ^ (n / 30) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hκ : κ / 30 ≤ ℓ * (n / 30 : ℕ) / (n.choose 2 : ℝ) := by
    refine le_trans ?_ (div_thirty_le hn ℓ)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hy1 : y ≤ Real.exp (-(κ / 30)) := Real.exp_le_exp.2 (by linarith)
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hpow : (1 + y) ^ n ≤ (1 + Real.exp (-(κ / 30))) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith) n
  have h2n : 0 ≤ 2 / (2 : ℝ) ^ n := by positivity
  linarith

/-- The average collision probability is nonnegative. -/
theorem avgCollisionSparse_nonneg (n ℓ : ℕ) : 0 ≤ avgCollisionSparse n ℓ := by
  unfold avgCollisionSparse
  positivity

/-- **`χ̄ ∉ Ω(2^n)` at linear depth** (arXiv:2404.19005, Theorem `lem:ac`, `eq:diverging`): for
`κ > 0` and depths `ℓ(n) ≥ κ n`, the average collision probability `E ∑_x p(x)²` tends to `0`,
so `χ̄ + 1 = 2^n E ∑_x p(x)²` is not bounded below by a positive multiple of `2^n`.

**Local fix (the order of divergence in `eq:diverging`):** see
`two_pow_mul_avgCollisionSparse_le_of_linear`; the exponential divergence that does hold at
linear depth is `IQP.Sparse.exists_two_pow_div_le_of_linear`
(`FT/IQPSparseDivergence.lean`). Documented in `docs/paper-gaps/bluvstein24_iqp_scope.tex`. -/
theorem tendsto_avgCollisionSparse_of_linear {κ : ℝ} (hκ : 0 < κ) {ℓ : ℕ → ℕ}
    (hℓ : ∀ n, κ * n ≤ ℓ n) :
    Tendsto (fun n => avgCollisionSparse n (ℓ n)) atTop (𝓝 0) := by
  set q := (1 + Real.exp (-(κ / 30))) / 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have : Real.exp (-(κ / 30)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    rw [hq]; linarith
  have hlim : Tendsto (fun n : ℕ => 4 * (1 / 2 : ℝ) ^ n + 3 * q ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    simpa using (h1.const_mul 4).add (h2.const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => avgCollisionSparse_nonneg n (ℓ n)) ?_
  filter_upwards [eventually_ge_atTop 30] with n hn
  have h := two_pow_mul_avgCollisionSparse_le_of_linear hn (hℓ n)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : 4 * (1 / 2 : ℝ) ^ n + 3 * q ^ n =
      (4 + 3 * (1 + Real.exp (-(κ / 30))) ^ n) / 2 ^ n := by
    rw [hq, div_pow, div_pow, one_pow]
    field_simp
  rw [e, le_div_iff₀ h2, mul_comm]
  exact h

end Sparse

end IQP

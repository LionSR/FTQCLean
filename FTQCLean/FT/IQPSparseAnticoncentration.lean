/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.IQPSparseCollision
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An explicit anticoncentration bound for sparse random IQP circuits

Hangleiter et al., arXiv:2404.19005, App. *Statistical model for second moment quantities of IQP
circuits*, Theorem `lem:ac`. From the exact second moment `IQP.Sparse.avgCollisionSparse_eq`,

`χ̄ + 1 = 2^n E ∑_x p(x)² = 2^{-n} ∑_{S ∈ {0,1,2,3}^n} (1 - pqw(S) / binom(n, 2))^ℓ`,

this file proves a non-asymptotic upper bound with explicit constants. The strings with
`pqw(S) = 0` (all non-identity letters equal) number at most `3 · 2^n - 2` and contribute `1`
each; every other string has `1 ≤ pqw(S) ≤ binom(n, 2)` and contributes at most
`(1 - 1/binom(n, 2))^ℓ`. Hence

`2^n E ∑_x p(x)² ≤ 3 - 2^{1-n} + (2^n - 3 + 2^{1-n}) (1 - 1/binom(n, 2))^ℓ`,

and `2^n E ∑_x p(x)² ≤ 3 + ε` (anticoncentration, `χ̄ ≤ 2 + ε`) as soon as
`ℓ ≥ binom(n, 2) (n log 2 + log (1/ε))`.

## Main statements

* `IQP.Sparse.card_pqw_eq_zero`: exactly `3 · 2^n - 2` strings have `pqw(S) = 0`.
* `IQP.Sparse.two_pow_mul_avgCollisionSparse_le`: the explicit bound above, for every `n ≥ 2`
  and every `ℓ`.
* `IQP.Sparse.two_pow_mul_avgCollisionSparse_le_three_add`: `2^n E ∑_x p(x)² ≤ 3 + ε` for
  `ℓ ≥ binom(n, 2) (n log 2 + log (1/ε))`.
* `IQP.Sparse.le_two_pow_mul_avgCollisionSparse`: the lower bound
  `2^n E ∑_x p(x)² ≥ 3 - 2^{1-n} + 2^{-n} (1 - 1/binom(n, 2))^ℓ`, which shows that the rate
  `(1 - 1/binom(n, 2))^ℓ` cannot be improved to the printed `2^{-2ℓ/n}`.

**Local fix (printed rate of `lem:ac`):** the source states
`χ̄ ∈ 2 - 2^{-n+1} + p(n) 2^{-2ℓ/n}` for `ℓ ≥ (11/4) n log n`. By
`le_two_pow_mul_avgCollisionSparse` the excess over `2 - 2^{1-n}` is at least
`2^{-n} (1 - 1/binom(n, 2))^ℓ`, which for `ℓ = n³` exceeds `p(n) 2^{-2ℓ/n} = p(n) 2^{-2n²}` for
large `n` and every polynomial `p` (`IQP.Sparse.mul_pow_div_four_pow_lt_excess` and
`printed_rate_lt_excess`, `FT/IQPSparseDivergence.lean`); the printed rate is too fast. The
bound proved here has rate `(1 - 1/binom(n, 2))^ℓ` and needs `ℓ` of order `n³` for
anticoncentration; the `n log n` regime of the source is `FT/IQPSparseDepth.lean`. Documented in
`docs/paper-gaps/bluvstein24_iqp_scope.tex`.
-/

open Finset

namespace IQP

namespace Sparse

variable {n : ℕ}

/-- The strings whose non-identity letters are all equal to `c`, minus the identity string. -/
private def flatSet (n : ℕ) (c : Fin 4) : Finset (Fin n → Fin 4) :=
  (Fintype.piFinset fun _ => ({0, c} : Finset (Fin 4))).erase 0

/-- `2^n - 1` nonzero strings have all their letters in `{0, c}`. -/
private theorem card_flatSet {c : Fin 4} (hc : c ≠ 0) : #(flatSet n c) = 2 ^ n - 1 := by
  have hmem : (0 : Fin n → Fin 4) ∈ Fintype.piFinset fun _ => ({0, c} : Finset (Fin 4)) :=
    Fintype.mem_piFinset.2 fun _ => mem_insert_self _ _
  rw [flatSet, card_erase_of_mem hmem, Fintype.card_piFinset_const, Finset.card_pair (Ne.symm hc)]

/-- A string with `pqw(S) = 0` has all its non-identity letters equal. -/
private theorem mem_flat_of_pqw_eq_zero {S : Fin n → Fin 4} (hS : pqw S = 0) (h0 : S ≠ 0) :
    S ∈ insert 0 (({1, 2, 3} : Finset (Fin 4)).biUnion (flatSet n)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  refine mem_insert_of_mem (mem_biUnion.2 ⟨S i, ?_, ?_⟩)
  · have : ∀ c : Fin 4, c ≠ 0 → c ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
    exact this _ hi
  · refine mem_erase.2 ⟨h0, Fintype.mem_piFinset.2 fun j => ?_⟩
    by_contra hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    have hpos : 0 < pqw S := by
      rw [pqw, card_pos]
      rcases lt_or_gt_of_ne (show i ≠ j by rintro rfl; exact hj.2 rfl) with h | h
      · exact ⟨⟨(i, j), h⟩, mem_filter.2 ⟨mem_univ _, hi, hj.1, Ne.symm hj.2⟩⟩
      · exact ⟨⟨(j, i), h⟩, mem_filter.2 ⟨mem_univ _, hj.1, hi, hj.2⟩⟩
    omega

/-- **At most `3 · 2^n - 2` strings have `pqw(S) = 0`** (arXiv:2404.19005, proof of `lem:ac`:
the strings whose non-identity letters are all equal). -/
theorem card_pqw_eq_zero_le (n : ℕ) :
    #{S : Fin n → Fin 4 | pqw S = 0} ≤ 3 * 2 ^ n - 2 := by
  have hsub : ({S : Fin n → Fin 4 | pqw S = 0} : Finset _) ⊆
      insert 0 (({1, 2, 3} : Finset (Fin 4)).biUnion (flatSet n)) := by
    intro S hS
    by_cases h0 : S = 0
    · exact h0 ▸ mem_insert_self _ _
    · exact mem_flat_of_pqw_eq_zero (mem_filter.1 hS).2 h0
  have hU : #(({1, 2, 3} : Finset (Fin 4)).biUnion (flatSet n)) ≤ 3 * (2 ^ n - 1) := by
    refine (card_biUnion_le).trans ?_
    have hc : ∀ c ∈ ({1, 2, 3} : Finset (Fin 4)), #(flatSet n c) = 2 ^ n - 1 := by
      intro c hc
      exact card_flatSet (by revert hc; revert c; decide)
    rw [sum_congr rfl hc, sum_const, smul_eq_mul]
    rfl
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have := (card_le_card hsub).trans (card_insert_le _ _)
  omega

/-- A nonzero string with all its letters in `{0, c}` has `pqw(S) = 0`. -/
private theorem pqw_eq_zero_of_mem_flatSet {c : Fin 4} {S : Fin n → Fin 4}
    (hS : S ∈ flatSet n c) : pqw S = 0 := by
  have h := Fintype.mem_piFinset.1 (mem_erase.1 hS).2
  rw [pqw, card_eq_zero, filter_eq_empty_iff]
  rintro p - ⟨h1, h2, h3⟩
  have a := h p.val.1
  have b := h p.val.2
  simp only [mem_insert, mem_singleton] at a b
  rcases a with a | a <;> rcases b with b | b
  · exact h1 a
  · exact h1 a
  · exact h2 b
  · exact h3 (a.trans b.symm)

/-- **Exactly `3 · 2^n - 2` strings have `pqw(S) = 0`** (arXiv:2404.19005, proof of `lem:ac`:
the strings of zero `PQ`-weight "contribute exactly the ideal score"). -/
theorem card_pqw_eq_zero (n : ℕ) : #{S : Fin n → Fin 4 | pqw S = 0} = 3 * 2 ^ n - 2 := by
  refine le_antisymm (card_pqw_eq_zero_le n) ?_
  have hsub : insert 0 (({1, 2, 3} : Finset (Fin 4)).biUnion (flatSet n)) ⊆
      ({S : Fin n → Fin 4 | pqw S = 0} : Finset _) := by
    intro S hS
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_insert.1 hS with rfl | hS
    · rw [pqw, card_eq_zero, filter_eq_empty_iff]
      rintro p - ⟨h1, -, -⟩
      exact h1 rfl
    · obtain ⟨c, -, hc⟩ := mem_biUnion.1 hS
      exact pqw_eq_zero_of_mem_flatSet hc
  have h0 : (0 : Fin n → Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)).biUnion (flatSet n) := by
    intro h
    obtain ⟨c, -, hc⟩ := mem_biUnion.1 h
    exact (mem_erase.1 hc).1 rfl
  have hdisj : (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (flatSet n) := by
    intro c _ d _ hcd
    refine disjoint_left.2 fun S hSc hSd => hcd ?_
    obtain ⟨hne, hc⟩ := mem_erase.1 hSc
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have a := Fintype.mem_piFinset.1 hc i
    have b := Fintype.mem_piFinset.1 (mem_erase.1 hSd).2 i
    simp only [mem_insert, mem_singleton] at a b
    rcases a with a | a
    · exact absurd a hi
    · rcases b with b | b
      · exact absurd b hi
      · exact a.symm.trans b
  have hU : #(({1, 2, 3} : Finset (Fin 4)).biUnion (flatSet n)) = 3 * (2 ^ n - 1) := by
    rw [card_biUnion hdisj]
    have hc : ∀ c ∈ ({1, 2, 3} : Finset (Fin 4)), #(flatSet n c) = 2 ^ n - 1 := by
      intro c hc
      exact card_flatSet (by revert hc; revert c; decide)
    rw [sum_congr rfl hc, sum_const, smul_eq_mul]
    rfl
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have := card_le_card hsub
  rw [card_insert_of_notMem h0, hU] at this
  omega

/-- The string with letters `1, 2` on the first two qubits and `I` elsewhere. -/
private def twoLetter (n : ℕ) : Fin n → Fin 4 := fun i =>
  if i.val = 0 then 1 else if i.val = 1 then 2 else 0

/-- `twoLetter` has `PQ`-weight one: only the pair `(0, 1)` carries two different
non-identity letters. -/
private theorem pqw_twoLetter (hn : 2 ≤ n) : pqw (twoLetter n) = 1 := by
  rw [pqw, card_eq_one]
  refine ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩, ?_⟩
  ext ⟨⟨i, j⟩, hij⟩
  have hij' : i.val < j.val := hij
  rw [Finset.mem_filter_univ, mem_singleton]
  simp only [twoLetter, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2, -⟩
    split_ifs at h1 h2 <;> omega
  · rintro ⟨h1, h2⟩
    simp only [h1, h2]
    decide

/-- **A lower bound showing the printed rate of `lem:ac` is too fast** (arXiv:2404.19005,
Theorem `lem:ac`): for `n ≥ 2`,
`2^n E ∑_x p(x)² ≥ 3 - 2^{1-n} + 2^{-n} (1 - 1/binom(n, 2))^ℓ`, from the strings of zero
`PQ`-weight and one string of `PQ`-weight one. At `ℓ = n³` the excess `2^{-n} e^{-2n + O(1)}`
is larger than `p(n) 2^{-2ℓ/n} = p(n) 2^{-2n²}` for large `n` and every polynomial `p`; see
`docs/paper-gaps/bluvstein24_iqp_scope.tex`. -/
theorem le_two_pow_mul_avgCollisionSparse (ℓ : ℕ) (hn : 2 ≤ n) :
    3 - 2 / 2 ^ n + (1 - 1 / (n.choose 2 : ℝ)) ^ ℓ / 2 ^ n ≤ 2 ^ n * avgCollisionSparse n ℓ := by
  have hC : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hnn : ∀ S : Fin n → Fin 4, 0 ≤ (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ := by
    intro S
    refine pow_nonneg ?_ ℓ
    have hle : (pqw S : ℝ) ≤ n.choose 2 := by
      rw [← card_pair, pqw, ← Finset.card_univ]
      exact_mod_cast card_filter_le _ _
    rw [sub_nonneg, div_le_one hC]; exact hle
  set A : Finset (Fin n → Fin 4) := {S | pqw S = 0} with hA
  have hS₀ : twoLetter n ∉ A := by
    simp [hA, pqw_twoLetter hn]
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ (insert (twoLetter n) A))
    (fun S _ _ => hnn S)
  rw [sum_insert hS₀, pqw_twoLetter hn] at hsub
  have hAsum : ∑ S ∈ A, (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ = 3 * 2 ^ n - 2 := by
    have h1 : ∀ S ∈ A, (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ = 1 := fun S hS => by
      rw [(mem_filter.1 hS).2]; simp
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, hA, card_pqw_eq_zero]
    have h2 : 2 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
    rw [Nat.cast_sub h2]
    norm_num
  rw [hAsum, Nat.cast_one] at hsub
  rw [avgCollisionSparse_eq ℓ hn]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have key : 3 - 2 / 2 ^ n + (1 - 1 / (n.choose 2 : ℝ)) ^ ℓ / 2 ^ n =
      ((2 : ℝ) ^ n)⁻¹ * ((1 - 1 / (n.choose 2 : ℝ)) ^ ℓ + (3 * 2 ^ n - 2)) := by
    field_simp
    ring
  rw [key]
  gcongr

/-- **Explicit second-moment bound for sparse random IQP circuits** (arXiv:2404.19005,
Theorem `lem:ac`, non-asymptotic form): for `n ≥ 2` and every number of layers `ℓ`,
`2^n E ∑_x p(x)² ≤ 3 - 2^{1-n} + (2^n - 3 + 2^{1-n}) (1 - 1/binom(n, 2))^ℓ`.

**Local fix (printed rate of `lem:ac`):** the rate `(1 - 1/binom(n, 2))^ℓ` replaces the printed
`p(n) 2^{-2ℓ/n}`, which is too fast; see `docs/paper-gaps/bluvstein24_iqp_scope.tex`. -/
theorem two_pow_mul_avgCollisionSparse_le (ℓ : ℕ) (hn : 2 ≤ n) :
    2 ^ n * avgCollisionSparse n ℓ ≤
      3 - 2 / 2 ^ n + (2 ^ n - 3 + 2 / 2 ^ n) * (1 - 1 / (n.choose 2 : ℝ)) ^ ℓ := by
  have hC1 : (1 : ℝ) ≤ n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hC : (0 : ℝ) < n.choose 2 := by linarith
  set q : ℝ := (1 - 1 / (n.choose 2 : ℝ)) ^ ℓ with hq
  have hq0 : 0 ≤ 1 - 1 / (n.choose 2 : ℝ) := by
    rw [sub_nonneg, div_le_one hC]; exact hC1
  have hq1 : q ≤ 1 := pow_le_one₀ hq0 (by have := one_div_pos.2 hC; linarith)
  have hterm : ∀ S : Fin n → Fin 4, (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ ≤
      q + (if pqw S = 0 then 1 - q else 0) := by
    intro S
    by_cases h : pqw S = 0
    · simp [h]
    · simp only [h, ↓reduceIte, add_zero, hq]
      have hle : (pqw S : ℝ) ≤ n.choose 2 := by
        rw [← card_pair, pqw, ← Finset.card_univ]
        exact_mod_cast card_filter_le _ _
      have h1 : (1 : ℝ) ≤ pqw S := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      refine pow_le_pow_left₀ ?_ ?_ ℓ
      · rw [sub_nonneg, div_le_one hC]; exact hle
      · gcongr
  have hsum := sum_le_sum fun S (_ : S ∈ (univ : Finset (Fin n → Fin 4))) => hterm S
  rw [sum_add_distrib, sum_const, card_univ, sum_ite, sum_const_zero, add_zero, sum_const,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hA : (#{S : Fin n → Fin 4 | pqw S = 0} : ℝ) ≤ 3 * 2 ^ n - 2 := by
    have h := card_pqw_eq_zero_le n
    have h2 : 2 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
    calc (#{S : Fin n → Fin 4 | pqw S = 0} : ℝ) ≤ ((3 * 2 ^ n - 2 : ℕ) : ℝ) := by
          exact_mod_cast h
      _ = 3 * 2 ^ n - 2 := by rw [Nat.cast_sub h2]; push_cast; ring
  have hA' : (#{S : Fin n → Fin 4 | pqw S = 0} : ℝ) * (1 - q) ≤ (3 * 2 ^ n - 2) * (1 - q) :=
    mul_le_mul_of_nonneg_right hA (by linarith)
  rw [avgCollisionSparse_eq ℓ hn]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h4 : ((4 ^ n : ℕ) : ℝ) = 2 ^ n * 2 ^ n := by
    push_cast; rw [← mul_pow]; norm_num
  rw [h4] at hsum
  have key : 3 - 2 / 2 ^ n + (2 ^ n - 3 + 2 / 2 ^ n) * q =
      ((2 : ℝ) ^ n)⁻¹ * (2 ^ n * 2 ^ n * q + (3 * 2 ^ n - 2) * (1 - q)) := by
    field_simp
    ring
  rw [key]
  gcongr
  linarith

/-- **Anticoncentration of sparse random IQP circuits with explicit depth** (arXiv:2404.19005,
Theorem `lem:ac`, non-asymptotic form): for `n ≥ 2`, `ε > 0` and
`ℓ ≥ binom(n, 2) (n log 2 + log (1/ε))` layers, `2^n E ∑_x p(x)² ≤ 3 + ε`, i.e. `χ̄ ≤ 2 + ε`.

**Local fix (printed rate of `lem:ac`):** the depth `binom(n, 2) (n log 2 + log (1/ε))`, of order
`n³`, replaces the printed `(11/4) n log n`; see `docs/paper-gaps/bluvstein24_iqp_scope.tex`. -/
theorem two_pow_mul_avgCollisionSparse_le_three_add {ℓ : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : 2 ≤ n)
    (hℓ : (n.choose 2 : ℝ) * (n * Real.log 2 + Real.log (1 / ε)) ≤ ℓ) :
    2 ^ n * avgCollisionSparse n ℓ ≤ 3 + ε := by
  have hC1 : (1 : ℝ) ≤ n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hC : (0 : ℝ) < n.choose 2 := by linarith
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hq0 : 0 ≤ 1 - 1 / (n.choose 2 : ℝ) := by
    rw [sub_nonneg, div_le_one hC]; exact hC1
  -- `(1 - 1/C)^ℓ ≤ exp (-ℓ / C)`
  have hexp : (1 - 1 / (n.choose 2 : ℝ)) ^ ℓ ≤ Real.exp (-(ℓ / (n.choose 2 : ℝ))) := by
    calc (1 - 1 / (n.choose 2 : ℝ)) ^ ℓ ≤ Real.exp (-(1 / (n.choose 2 : ℝ))) ^ ℓ :=
          pow_le_pow_left₀ hq0 (Real.one_sub_le_exp_neg _) ℓ
      _ = Real.exp (-(ℓ / (n.choose 2 : ℝ))) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
  -- `2^n exp (-ℓ / C) ≤ ε`
  have hlog : (n : ℝ) * Real.log 2 - ℓ / (n.choose 2 : ℝ) ≤ Real.log ε := by
    have h := (le_div_iff₀' hC).2 hℓ
    rw [one_div, Real.log_inv] at h
    linarith
  have hsmall : (2 : ℝ) ^ n * Real.exp (-(ℓ / (n.choose 2 : ℝ))) ≤ ε := by
    have h2n : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
    rw [h2n, ← Real.exp_add, ← Real.exp_log hε]
    exact Real.exp_le_exp.2 (by linarith)
  have hcoef : (0 : ℝ) ≤ 2 ^ n - 3 + 2 / 2 ^ n := by
    have : (4 : ℝ) ≤ 2 ^ n := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have : 0 ≤ 2 / (2 : ℝ) ^ n := by positivity
    linarith
  have hcoef' : (2 : ℝ) ^ n - 3 + 2 / 2 ^ n ≤ 2 ^ n := by
    have : 2 / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one h2]
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hpos : 0 ≤ (1 - 1 / (n.choose 2 : ℝ)) ^ ℓ := pow_nonneg hq0 ℓ
  have hdiv : 0 ≤ 2 / (2 : ℝ) ^ n := by positivity
  calc 2 ^ n * avgCollisionSparse n ℓ
      ≤ 3 - 2 / 2 ^ n + (2 ^ n - 3 + 2 / 2 ^ n) * (1 - 1 / (n.choose 2 : ℝ)) ^ ℓ :=
        two_pow_mul_avgCollisionSparse_le ℓ hn
    _ ≤ 3 + 2 ^ n * Real.exp (-(ℓ / (n.choose 2 : ℝ))) := by
        have := mul_le_mul hcoef' hexp hpos h2.le
        linarith
    _ ≤ 3 + ε := by linarith

end Sparse

end IQP

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.IQPSparseAnticoncentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lower bounds for sparse random IQP circuits: divergence and the printed rate

Hangleiter et al., arXiv:2404.19005, App. *Statistical model for second moment quantities of IQP
circuits*, Theorem `lem:ac`. From the exact second moment `IQP.Sparse.avgCollisionSparse_eq`,

`χ̄ + 1 = 2^n E ∑_x p(x)² = 2^{-n} ∑_{S ∈ {0,1,2,3}^n} (1 - pqw(S) / binom(n, 2))^ℓ`,

this file proves two lower bounds.

* **Divergence at linear depth** (`eq:diverging`). For a set `M` of `m` qubits, the `2^{n-m}`
  strings with letter `2` exactly on `M` and letters `0, 1` elsewhere have
  `pqw(S) ≤ m n`. Hence `2^n E ∑_x p(x)² ≥ binom(n, m) 2^{-m} (1 - 2m/(n-1))^ℓ`
  (`IQP.Sparse.choose_div_two_pow_mul_le`), and for every `κ ≥ 0` there is `R` with
  `2^n E ∑_x p(x)² ≥ 2^{⌊n/R⌋}` whenever `ℓ ≤ κ n` (`IQP.Sparse.exists_two_pow_div_le_of_linear`):
  `χ̄` diverges exponentially at every linear depth.
* **The printed rate is false.** At `ℓ = n³` the excess of `2^n E ∑_x p(x)²` over
  `3 - 2^{1-n}` is larger than `K n^a 2^{-2ℓ/n} = K n^a 4^{-n²}` once `n ≥ max(22, K, a)`
  (`IQP.Sparse.mul_pow_div_four_pow_lt_excess`), in particular larger than the printed
  `p(n) 2^{-2ℓ/n}` with `p(n) = n^{11/2}/(2π)^{3/2}` for every `n ≥ 22`
  (`IQP.Sparse.printed_rate_lt_excess`).

**Local fix (rate of `lem:ac` and the order of divergence in `eq:diverging`):** the source
claims `χ̄ ∈ 2 - 2^{-n+1} + p(n) 2^{-2ℓ/n}` for `ℓ ≥ (11/4) n log n` and `χ̄ ∈ Ω(2^n)` for
`ℓ ∈ O(n)`. The first rate is refuted here; for the second, the divergence at linear depth is
exponential (proved here) but not of order `2^n` (`IQP.Sparse.tendsto_avgCollisionSparse_of_linear`
in `FT/IQPSparseDepth.lean`). Documented in `docs/paper-gaps/bluvstein_iqp_scope.tex`.
-/

open Finset

namespace IQP

namespace Sparse

variable {n : ℕ}

/-- The strings with letter `2` exactly on `M` and letters `0, 1` elsewhere. -/
def minorityStrings (M : Finset (Fin n)) : Finset (Fin n → Fin 4) :=
  Fintype.piFinset fun i => if i ∈ M then ({2} : Finset (Fin 4)) else {0, 1}

theorem mem_minorityStrings {M : Finset (Fin n)} {S : Fin n → Fin 4} :
    S ∈ minorityStrings M ↔ ∀ i, (i ∈ M → S i = 2) ∧ (i ∉ M → S i = 0 ∨ S i = 1) := by
  rw [minorityStrings, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ M <;> simp [h]

/-- On `minorityStrings M`, `S i = 2` exactly for `i ∈ M`. -/
theorem eq_two_iff_of_mem_minorityStrings {M : Finset (Fin n)} {S : Fin n → Fin 4}
    (hS : S ∈ minorityStrings M) (i : Fin n) : S i = 2 ↔ i ∈ M := by
  have h := (mem_minorityStrings.1 hS) i
  by_cases hi : i ∈ M
  · simp [hi, h.1 hi]
  · rcases h.2 hi with h' | h' <;> simp [hi, h']

/-- `minorityStrings M` has `2^{n - |M|}` elements. -/
theorem card_minorityStrings (M : Finset (Fin n)) : #(minorityStrings M) = 2 ^ (n - #M) := by
  rw [minorityStrings, Fintype.card_piFinset]
  have h : ∀ i : Fin n, #(if i ∈ M then ({2} : Finset (Fin 4)) else {0, 1}) =
      if i ∈ M then 1 else 2 := fun i => by
    by_cases hi : i ∈ M <;> simp [hi]
  simp_rw [h]
  rw [prod_ite, prod_const_one, prod_const, one_mul, filter_not, card_sdiff_of_subset
    (filter_subset _ _), card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter]

/-- On `minorityStrings M`, `pqw(S) ≤ |M| n`: every counted pair contains a qubit of `M`. -/
theorem pqw_le_of_mem_minorityStrings {M : Finset (Fin n)} {S : Fin n → Fin 4}
    (hS : S ∈ minorityStrings M) : pqw S ≤ #M * n := by
  have h2 := eq_two_iff_of_mem_minorityStrings hS
  have h01 : ∀ i, i ∉ M → S i = 0 ∨ S i = 1 := fun i => ((mem_minorityStrings.1 hS) i).2
  rw [pqw]
  refine le_trans ?_ (le_of_eq (show #(M ×ˢ (univ : Finset (Fin n))) = #M * n by
    rw [card_product, card_univ, Fintype.card_fin]))
  refine card_le_card_of_injOn
    (fun p => if p.1.1 ∈ M then (p.1.1, p.1.2) else (p.1.2, p.1.1)) ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨a1, a2, a3⟩ := hp
    simp only [coe_product, coe_univ, Set.mem_prod, mem_coe, Set.mem_univ, and_true]
    split_ifs with h
    · exact h
    · by_contra h'
      rcases h01 _ h with e | e
      · exact a1 e
      rcases h01 _ h' with e' | e'
      · exact a2 e'
      · exact a3 (e.trans e'.symm)
  · intro p hp q hq h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    have lp := p.2
    have lq := q.2
    have lp' := Fin.lt_def.1 lp
    have lq' := Fin.lt_def.1 lq
    simp only at h
    split_ifs at h with h1 h2 h2 <;> rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff] at h <;>
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> omega

/-- **Exponentially many strings of small `PQ`-weight** (arXiv:2404.19005, proof of `lem:ac`,
`eq:diverging`: "we can find constants `ε, δ` such that `2Cεδ < H(ε) + H(δ)`"): for `n ≥ 2` and
`2m ≤ n - 1`,
`binom(n, m) 2^{-m} (1 - 2m/(n - 1))^ℓ ≤ 2^n E ∑_x p(x)²`. -/
theorem choose_div_two_pow_mul_le (hn : 2 ≤ n) {m : ℕ} (hm : 2 * m ≤ n - 1) (ℓ : ℕ) :
    (n.choose m : ℝ) / 2 ^ m * (1 - 2 * m / ((n : ℝ) - 1)) ^ ℓ ≤
      2 ^ n * avgCollisionSparse n ℓ := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hC : (n.choose 2 : ℝ) = n * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  have hCpos : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hmn : m ≤ n := by omega
  have hb0 : 0 ≤ 1 - 2 * m / ((n : ℝ) - 1) := by
    rw [sub_nonneg, div_le_one hn1]
    have : (2 * m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm
    rw [Nat.cast_sub (by omega)] at this
    simpa using this
  set b := 1 - 2 * m / ((n : ℝ) - 1) with hb
  -- the termwise bound on `minorityStrings M`
  have hterm : ∀ M ∈ powersetCard m (univ : Finset (Fin n)), ∀ S ∈ minorityStrings M,
      b ^ ℓ ≤ (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ := by
    intro M hM S hS
    have hcard := (mem_powersetCard.1 hM).2
    have hp : (pqw S : ℝ) ≤ m * n := by
      have := pqw_le_of_mem_minorityStrings hS
      rw [hcard] at this
      exact_mod_cast this
    refine pow_le_pow_left₀ hb0 ?_ ℓ
    rw [hb, hC]
    have hn0 : (0 : ℝ) < n := by linarith
    have : (pqw S : ℝ) / (n * ((n : ℝ) - 1) / 2) ≤ 2 * m / ((n : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by positivity) hn1]
      nlinarith
    linarith
  have hdisj : ((powersetCard m (univ : Finset (Fin n)) : Set (Finset (Fin n)))).PairwiseDisjoint
      minorityStrings := by
    intro M _ M' _ hMM'
    refine disjoint_left.2 fun S hS hS' => hMM' ?_
    ext i
    rw [← eq_two_iff_of_mem_minorityStrings hS, eq_two_iff_of_mem_minorityStrings hS']
  have hnn : ∀ S : Fin n → Fin 4, 0 ≤ (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ := by
    intro S
    refine pow_nonneg ?_ ℓ
    have hle : (pqw S : ℝ) ≤ n.choose 2 := by
      rw [← card_pair, pqw, ← Finset.card_univ]
      exact_mod_cast card_filter_le _ _
    rw [sub_nonneg, div_le_one hCpos]; exact hle
  have hsum : (n.choose m : ℝ) * 2 ^ (n - m) * b ^ ℓ ≤
      ∑ S : Fin n → Fin 4, (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ := by
    calc (n.choose m : ℝ) * 2 ^ (n - m) * b ^ ℓ
        = ∑ M ∈ powersetCard m (univ : Finset (Fin n)), ∑ _S ∈ minorityStrings M, b ^ ℓ := by
          rw [sum_congr rfl fun M hM => by
            rw [sum_const, card_minorityStrings, (mem_powersetCard.1 hM).2, nsmul_eq_mul]]
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ ∑ M ∈ powersetCard m (univ : Finset (Fin n)), ∑ S ∈ minorityStrings M,
            (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ :=
          sum_le_sum fun M hM => sum_le_sum fun S hS => hterm M hM S hS
      _ = ∑ S ∈ (powersetCard m univ).biUnion minorityStrings,
            (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ := (sum_biUnion hdisj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => hnn S
  rw [avgCollisionSparse_eq ℓ hn]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : (n.choose m : ℝ) / 2 ^ m * b ^ ℓ =
      ((2 : ℝ) ^ n)⁻¹ * ((n.choose m : ℝ) * 2 ^ (n - m) * b ^ ℓ) := by
    have : (2 : ℝ) ^ n = 2 ^ (n - m) * 2 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [this]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- `e^{-2u} ≤ 1 - u` for `0 ≤ u ≤ 1/2`. -/
theorem exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp (-(2 * u)) ≤ 1 - u := by
  rw [Real.exp_neg]
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  calc (Real.exp (2 * u))⁻¹ ≤ (1 + 2 * u)⁻¹ := inv_anti₀ (by positivity) h1
    _ = 1 / (1 + 2 * u) := by rw [one_div]
    _ ≤ 1 - u := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

/-- **Exponential divergence at every linear depth** (arXiv:2404.19005, Theorem `lem:ac`,
`eq:diverging`, corrected): for every `κ ≥ 0` there is `R ≥ 1` such that
`2^{⌊n/R⌋} ≤ 2^n E ∑_x p(x)²` for all `n ≥ 2` and `ℓ ≤ κ n`.

**Local fix (the order of divergence in `eq:diverging`):** the growth is exponential, not
`Ω(2^n)` (`IQP.Sparse.tendsto_avgCollisionSparse_of_linear`); see
`docs/paper-gaps/bluvstein_iqp_scope.tex`. -/
theorem exists_two_pow_div_le_of_linear {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ R : ℕ, 0 < R ∧ ∀ n : ℕ, 2 ≤ n → ∀ ℓ : ℕ, (ℓ : ℝ) ≤ κ * n →
      (2 : ℝ) ^ (n / R) ≤ 2 ^ n * avgCollisionSparse n ℓ := by
  set R := ⌈4 * Real.exp (8 * κ)⌉₊ + 9 with hR
  refine ⟨R, by omega, fun n hn ℓ hℓ => ?_⟩
  set m := n / R with hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, pow_zero]
    have := three_sub_le_two_pow_mul_avgCollisionSparse ℓ hn
    have h4 : (2 : ℝ) / 2 ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hRm : R * m ≤ n := Nat.mul_div_le n R
  have hR9 : 9 ≤ R := by omega
  have h9m : 9 * m ≤ n := le_trans (Nat.mul_le_mul_right _ hR9) hRm
  have hm2 : 2 * m ≤ n - 1 := by omega
  have hb := choose_div_two_pow_mul_le hn hm2 ℓ
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hpos
  -- the binomial factor: `binom(n, m) / 2^m ≥ ((R - 1)/2)^m`
  have hRm' : (R : ℝ) * m ≤ n := by exact_mod_cast hRm
  have hbin : (((R : ℝ) - 1) / 2) ^ m ≤ (n.choose m : ℝ) / 2 ^ m := by
    have hpc := Nat.pow_le_choose (α := ℝ) m n
    have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    have hsub : ((n + 1 - m : ℕ) : ℝ) = n + 1 - m := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub] at hpc
    have hge : ((R : ℝ) - 1) * m ≤ n + 1 - m := by nlinarith
    have hR1 : (0 : ℝ) ≤ (R : ℝ) - 1 := by
      have : (9 : ℝ) ≤ R := by exact_mod_cast hR9
      linarith
    calc (((R : ℝ) - 1) / 2) ^ m = (((R : ℝ) - 1) * m) ^ m / ((m : ℝ) ^ m * 2 ^ m) := by
          rw [mul_pow, div_pow]; field_simp
      _ ≤ ((n : ℝ) + 1 - m) ^ m / ((m.factorial : ℝ) * 2 ^ m) := by
          have hR1' : (0 : ℝ) ≤ ((R : ℝ) - 1) * m := mul_nonneg hR1 hmr.le
          apply div_le_div₀ (pow_nonneg (hR1'.trans hge) m) (pow_le_pow_left₀ hR1' hge m)
            (by positivity)
          exact mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = ((n : ℝ) + 1 - m) ^ m / (m.factorial : ℝ) / 2 ^ m := by rw [div_div]
      _ ≤ (n.choose m : ℝ) / 2 ^ m := div_le_div_of_nonneg_right hpc (by positivity)
  -- the depth factor: `(1 - 2m/(n-1))^ℓ ≥ e^{-8κ m}`
  set u := 2 * m / ((n : ℝ) - 1) with hu
  have hu0 : 0 ≤ u := div_nonneg (by positivity) hn1.le
  have hu2 : u ≤ 1 / 2 := by
    rw [hu, div_le_iff₀ hn1]
    have : (9 * m : ℝ) ≤ n := by exact_mod_cast h9m
    have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
    linarith
  have hnn1 : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdepth : Real.exp (-(8 * κ * m)) ≤ (1 - u) ^ ℓ := by
    calc Real.exp (-(8 * κ * m)) ≤ Real.exp (-(2 * u) * ℓ) := by
          apply Real.exp_le_exp.2
          have h1 : 2 * u * ℓ ≤ 2 * u * (κ * n) :=
            mul_le_mul_of_nonneg_left hℓ (by positivity)
          have h2 : 2 * u * (κ * n) ≤ 8 * κ * m := by
            rw [hu]
            have : 2 * (2 * m / ((n : ℝ) - 1)) * (κ * n) =
                4 * κ * m * (n / ((n : ℝ) - 1)) := by ring
            rw [this]
            have h3 : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hn1]; linarith
            have h4 : 0 ≤ 4 * κ * m := by positivity
            nlinarith
          linarith
      _ = Real.exp (-(2 * u)) ^ ℓ := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 - u) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos _).le
          (exp_neg_two_mul_le_one_sub hu0 hu2) ℓ
  -- combine: `((R - 1)/2 · e^{-8κ})^m ≥ 2^m`
  have hRκ : 4 * Real.exp (8 * κ) ≤ (R : ℝ) - 1 := by
    have h := Nat.le_ceil (4 * Real.exp (8 * κ))
    have : ((R : ℕ) : ℝ) = (⌈4 * Real.exp (8 * κ)⌉₊ : ℝ) + 9 := by rw [hR]; push_cast; ring
    linarith
  have hbase : (2 : ℝ) ≤ ((R : ℝ) - 1) / 2 * Real.exp (-(8 * κ)) := by
    have he : Real.exp (8 * κ) * Real.exp (-(8 * κ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (-(8 * κ)) := Real.exp_pos _
    nlinarith
  have hexpm : Real.exp (-(8 * κ * m)) = Real.exp (-(8 * κ)) ^ m := by
    rw [← Real.exp_nat_mul]; ring_nf
  calc (2 : ℝ) ^ m ≤ (((R : ℝ) - 1) / 2 * Real.exp (-(8 * κ))) ^ m :=
        pow_le_pow_left₀ (by norm_num) hbase m
    _ = (((R : ℝ) - 1) / 2) ^ m * Real.exp (-(8 * κ * m)) := by rw [mul_pow, hexpm]
    _ ≤ (n.choose m : ℝ) / 2 ^ m * (1 - u) ^ ℓ :=
        mul_le_mul hbin hdepth (Real.exp_pos _).le (by positivity)
    _ ≤ _ := hb

end Sparse

end IQP

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.IQP.SparseDepth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul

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
* **Bounded-depth `Ω(2^n)` divergence.** The average `PQ`-weight over all `4^n` strings is
  exactly `(3 / 8) binom(n, 2)` (`IQP.Sparse.sum_pqw_eq`), so Jensen's inequality on `x ↦ x^ℓ`
  gives `E ∑_x p(x)² ≥ (5 / 8)^ℓ` and hence `2^n E ∑_x p(x)² ≥ (5 / 8)^ℓ 2^n` for all `n ≥ 2`
  and all `ℓ` (`IQP.Sparse.five_eighths_pow_le_avgCollisionSparse`,
  `IQP.Sparse.five_eighths_pow_mul_two_pow_le`): `Ω(2^n)` holds at every bounded depth `ℓ ≤ L`.
* **Depth of order `n log n` is necessary.** The `n 2^{n-1}` strings with one letter `2` and
  letters `0, 1` elsewhere give
  `2^n E ∑_x p(x)² ≥ 3 - (n + 2)/2^n + (n/2) e^{-2ℓ/n}`
  (`IQP.Sparse.three_sub_add_le_two_pow_mul_avgCollisionSparse`), so `χ̄ ≤ 2 + ε` forces
  `ℓ ≥ (n/2) log (n / (2 (ε + (n + 2)/2^n)))`
  (`IQP.Sparse.le_depth_of_two_pow_mul_avgCollisionSparse_le`).

**Correction (rate of `lem:ac` and the order of divergence in `eq:diverging`):** the source
claims `χ̄ ∈ 2 - 2^{-n+1} + p(n) 2^{-2ℓ/n}` for `ℓ ≥ (11/4) n log n` and `χ̄ ∈ Ω(2^n)` for
`ℓ ∈ O(n)`. The first rate is refuted here; for the second, the divergence at linear depth is
exponential (proved here) but not of order `2^n` (`IQP.Sparse.tendsto_avgCollisionSparse_of_linear`
in `FT/Limits/IQP/SparseDepth.lean`).
-/

open Finset

namespace IQP

namespace Sparse

variable {n : ℕ}

/-- The strings with letter `2` exactly on `M` and letters `0, 1` elsewhere. -/
def minorityStrings (M : Finset (Fin n)) : Finset (Fin n → Fin 4) :=
  Fintype.piFinset fun i => if i ∈ M then ({2} : Finset (Fin 4)) else {0, 1}

/-- Membership in `minorityStrings M`: letter `2` on `M`, letters `0, 1` off `M`. -/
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
    (fun p => if p.val.1 ∈ M then (p.val.1, p.val.2) else (p.val.2, p.val.1)) ?_ ?_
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
    have lp := p.property
    have lq := q.property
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

**Correction (the order of divergence in `eq:diverging`):** the growth is exponential, not
`Ω(2^n)` (`IQP.Sparse.tendsto_avgCollisionSparse_of_linear`). -/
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
      _ = Real.exp (-(2 * u)) ^ ℓ := by rw [← Real.exp_natCast_mul]; ring_nf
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
    rw [← Real.exp_natCast_mul]; ring_nf
  calc (2 : ℝ) ^ m ≤ (((R : ℝ) - 1) / 2 * Real.exp (-(8 * κ))) ^ m :=
        pow_le_pow_left₀ (by norm_num) hbase m
    _ = (((R : ℝ) - 1) / 2) ^ m * Real.exp (-(8 * κ * m)) := by rw [mul_pow, hexpm]
    _ ≤ (n.choose m : ℝ) / 2 ^ m * (1 - u) ^ ℓ :=
        mul_le_mul hbin hdepth (Real.exp_pos _).le (by positivity)
    _ ≤ _ := hb

/-- `n^{n+1} 3^{8n} 2^n < 4^{n²}` for `n ≥ 16`. -/
theorem pow_mul_lt_four_pow (hn : 16 ≤ n) : n ^ (n + 1) * (3 ^ (8 * n) * 2 ^ n) < 4 ^ (n ^ 2) := by
  calc n ^ (n + 1) * (3 ^ (8 * n) * 2 ^ n) < (2 ^ n) ^ (n + 1) * (3 ^ (8 * n) * 2 ^ n) :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left n.lt_two_pow_self (by omega))
          (by positivity)
    _ ≤ (2 ^ n) ^ (n + 1) * ((2 ^ 13) ^ n * 2 ^ n) := by
        have h : 3 ^ (8 * n) ≤ (2 ^ 13) ^ n := by
          rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = 2 ^ (n * (n + 1) + (13 * n + n)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (2 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    _ = 4 ^ (n ^ 2) := by rw [pow_mul]; norm_num

/-- **The printed rate of `lem:ac` fails** (arXiv:2404.19005, Theorem `lem:ac`, first
conclusion): at depth `ℓ = n³ ≥ (11/4) n log n`, the printed error term `K n^a 2^{-2ℓ/n}` equals
`K n^a 4^{-n²}`, and it is strictly smaller than the excess
`2^n E ∑_x p(x)² - (3 - 2^{1-n}) = χ̄ - (2 - 2^{1-n})` as soon as `n ≥ 16`, `K ≤ n` and
`a ≤ n`. So `χ̄ ∈ 2 - 2^{-n+1} + p(n) 2^{-2ℓ/n}` fails at `ℓ = n³` for every polynomial `p` and
all large `n`. The excess is at least `2^{-n} (1 - 1/binom(n, 2))^{n³} ≥ 2^{-n} 3^{-8n}`. -/
theorem mul_pow_div_four_pow_lt_excess {K : ℝ} {a : ℕ} (hn : 16 ≤ n) (hK : K ≤ n)
    (ha : a ≤ n) :
    K * n ^ a / 4 ^ (n ^ 2) < 2 ^ n * avgCollisionSparse n (n ^ 3) - (3 - 2 / 2 ^ n) := by
  have hlow := le_two_pow_mul_avgCollisionSparse (n := n) (n ^ 3) (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hC : (n.choose 2 : ℝ) = n * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hC2 : (2 : ℝ) ≤ n.choose 2 := by rw [hC]; nlinarith
  have hCpos : (0 : ℝ) < n.choose 2 := by linarith
  -- `(1 - 1/C)^{n³} ≥ 3^{-8n}`
  have hu : 1 / (n.choose 2 : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hCpos (by norm_num)]; linarith
  have hexp1 : Real.exp (-1) ≥ 1 / 3 := by
    rw [Real.exp_neg, ge_iff_le, one_div]
    exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
  have hdepth : (1 / 3 : ℝ) ^ (8 * n) ≤ (1 - 1 / (n.choose 2 : ℝ)) ^ (n ^ 3) := by
    have h8 : 2 * ((n : ℝ) ^ 3 / n.choose 2) ≤ 8 * n := by
      rw [hC]
      have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      rw [show 2 * ((n : ℝ) ^ 3 / (n * ((n : ℝ) - 1) / 2)) = 4 * n ^ 2 / ((n : ℝ) - 1) by
        field_simp; norm_num]
      rw [div_le_iff₀ hn1']
      nlinarith
    calc (1 / 3 : ℝ) ^ (8 * n) ≤ Real.exp (-1) ^ (8 * n) :=
          pow_le_pow_left₀ (by norm_num) hexp1 _
      _ = Real.exp (-((8 * n : ℕ) : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(2 * (1 / (n.choose 2 : ℝ))) * ((n ^ 3 : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.2
          push_cast
          have : 2 * (1 / (n.choose 2 : ℝ)) * (n : ℝ) ^ 3 = 2 * ((n : ℝ) ^ 3 / n.choose 2) := by
            ring
          nlinarith
      _ = Real.exp (-(2 * (1 / (n.choose 2 : ℝ)))) ^ (n ^ 3) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ (1 - 1 / (n.choose 2 : ℝ)) ^ (n ^ 3) :=
          pow_le_pow_left₀ (Real.exp_pos _).le
            (exp_neg_two_mul_le_one_sub (by positivity) hu) _
  -- `K n^a 3^{8n} 2^n < 4^{n²}`
  have hKa : K * (n : ℝ) ^ a ≤ (n : ℝ) ^ (n + 1) := by
    calc K * (n : ℝ) ^ a ≤ n * (n : ℝ) ^ a := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ n * (n : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 ha) (by positivity)
      _ = (n : ℝ) ^ (n + 1) := by ring
  have hnat : ((n ^ (n + 1) * (3 ^ (8 * n) * 2 ^ n) : ℕ) : ℝ) < ((4 ^ (n ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast pow_mul_lt_four_pow hn
  push_cast at hnat
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : (0 : ℝ) < 3 ^ (8 * n) := by positivity
  have hkey : K * n ^ a / 4 ^ (n ^ 2) < (1 / 3 : ℝ) ^ (8 * n) / 2 ^ n := by
    rw [div_pow, one_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hKa
      (le_of_lt (by positivity : (0 : ℝ) < 3 ^ (8 * n) * 2 ^ n))
    linarith
  have := div_le_div_of_nonneg_right hdepth h2.le
  linarith

/-- **The printed statement of `lem:ac` is false at `ℓ = n³`** (arXiv:2404.19005, Theorem
`lem:ac`, first conclusion, with the printed `p(n) = n^{11/2}/(2π)^{3/2}`): for every `n ≥ 16`,
`ℓ = n³ ≥ (11/4) n log n` and
`χ̄ - (2 - 2^{1-n}) > p(n) 2^{-2ℓ/n}`. -/
theorem printed_rate_lt_excess (hn : 16 ≤ n) :
    (n : ℝ) ^ ((11 : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) *
        (2 : ℝ) ^ (-(2 * ((n ^ 3 : ℕ) : ℝ) / n)) <
      2 ^ n * avgCollisionSparse n (n ^ 3) - (3 - 2 / 2 ^ n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h6 : (n : ℝ) ^ ((11 : ℝ) / 2) ≤ (n : ℝ) ^ 6 := by
    have := Real.rpow_le_rpow_of_exponent_le hn1 (show (11 : ℝ) / 2 ≤ (6 : ℕ) by norm_num)
    rwa [Real.rpow_natCast] at this
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith [Real.two_le_pi]) (by norm_num)
  have hexp : (2 : ℝ) ^ (-(2 * ((n ^ 3 : ℕ) : ℝ) / n)) = 1 / 4 ^ (n ^ 2) := by
    have e : 2 * ((n ^ 3 : ℕ) : ℝ) / n = ((2 * n ^ 2 : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul]
    norm_num
  have hmain := mul_pow_div_four_pow_lt_excess (n := n) (K := 1) (a := 6) hn (by linarith)
    (by omega)
  rw [hexp]
  have h4 : (0 : ℝ) < 4 ^ (n ^ 2) := by positivity
  have hp0 : (0 : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 2) := by positivity
  calc (n : ℝ) ^ ((11 : ℝ) / 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) * (1 / 4 ^ (n ^ 2))
      ≤ (n : ℝ) ^ ((11 : ℝ) / 2) * (1 / 4 ^ (n ^ 2)) := by
        gcongr
        exact div_le_self hp0 hpi
    _ ≤ 1 * (n : ℝ) ^ 6 / 4 ^ (n ^ 2) := by
        rw [one_mul, mul_one_div]
        gcongr
    _ < _ := hmain

/-! ### Depth of order `n log n` is necessary -/

/-- On `minorityStrings {i}`, every counted pair is `i` together with a letter `1`. -/
theorem pqw_le_cnt_one_of_mem {i : Fin n} {S : Fin n → Fin 4}
    (hS : S ∈ minorityStrings {i}) : pqw S ≤ cnt 1 S := by
  have h2 := eq_two_iff_of_mem_minorityStrings hS
  have h01 : ∀ j, j ∉ ({i} : Finset (Fin n)) → S j = 0 ∨ S j = 1 :=
    fun j => ((mem_minorityStrings.1 hS) j).2
  -- in a counted pair, one index is `i` and the other carries the letter `1`
  have hpair : ∀ a b : Fin n, S a ≠ 0 → S b ≠ 0 → S a ≠ S b → a = i → S b = 1 := by
    intro a b ha hb hab hai
    have hSa : S a = 2 := (h2 a).2 (by simp [hai])
    have hbi : b ∉ ({i} : Finset (Fin n)) := by
      intro hb'; exact hab (hSa.trans ((h2 b).2 hb').symm)
    rcases h01 b hbi with e | e
    · exact absurd e hb
    · exact e
  have hone : ∀ a b : Fin n, S a ≠ 0 → S b ≠ 0 → S a ≠ S b → a = i ∨ b = i := by
    intro a b ha hb hab
    by_contra h
    rw [not_or] at h
    rcases h01 a (by simpa using h.1) with e | e
    · exact ha e
    rcases h01 b (by simpa using h.2) with e' | e'
    · exact hb e'
    · exact hab (e.trans e'.symm)
  rw [pqw, cnt]
  refine card_le_card_of_injOn (fun p => if p.val.1 = i then p.val.2 else p.val.1) ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨a1, a2, a3⟩ := hp
    split_ifs with h
    · exact hpair _ _ a1 a2 a3 h
    · rcases hone _ _ a1 a2 a3 with h' | h'
      · exact absurd h' h
      · exact hpair _ _ a2 a1 (Ne.symm a3) h'
  · intro p hp q hq h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    have op := hone _ _ hp.1 hp.2.1 hp.2.2
    have oq := hone _ _ hq.1 hq.2.1 hq.2.2
    have lp := Fin.lt_def.1 p.property
    have lq := Fin.lt_def.1 q.property
    simp only at h
    rw [Fin.ext_iff] at op oq
    split_ifs at h with h1 h2 h2 <;> rw [Fin.ext_iff] at h h1 h2 <;>
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> omega

/-- On `minorityStrings {i}`, a letter `1` forces `pqw(S) ≠ 0`. -/
theorem pqw_ne_zero_of_mem {i : Fin n} {S : Fin n → Fin 4}
    (hS : S ∈ minorityStrings {i}) (h1 : cnt 1 S ≠ 0) : pqw S ≠ 0 := by
  have h2 := eq_two_iff_of_mem_minorityStrings hS
  have hc : 0 < cnt 2 S := card_pos.2 ⟨i, by simp [(h2 i).2 (mem_singleton_self i)]⟩
  have hd : 0 < dev 2 S := by
    obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero h1)
    have hj' : S j = 1 := (mem_filter.1 hj).2
    exact card_pos.2 ⟨j, by simp [hj']⟩
  have := cnt_mul_dev_le_pqw (show (2 : Fin 4) ≠ 0 by decide) S
  have : 0 < cnt 2 S * dev 2 S := Nat.mul_pos hc hd
  omega

/-- At most one string of `minorityStrings {i}` has `pqw(S) = 0`. -/
theorem card_filter_pqw_eq_zero_le_one (i : Fin n) :
    #((minorityStrings {i}).filter fun S => pqw S = 0) ≤ 1 := by
  refine card_le_one.2 fun S hS T hT => ?_
  obtain ⟨hS, hS0⟩ := mem_filter.1 hS
  obtain ⟨hT, hT0⟩ := mem_filter.1 hT
  have zS : ∀ j, S j ≠ 1 := fun j hj => pqw_ne_zero_of_mem hS
    (Nat.pos_iff_ne_zero.1 (card_pos.2 ⟨j, by simp [hj]⟩)) hS0
  have zT : ∀ j, T j ≠ 1 := fun j hj => pqw_ne_zero_of_mem hT
    (Nat.pos_iff_ne_zero.1 (card_pos.2 ⟨j, by simp [hj]⟩)) hT0
  funext j
  have a := (mem_minorityStrings.1 hS) j
  have b := (mem_minorityStrings.1 hT) j
  by_cases hj : j ∈ ({i} : Finset (Fin n))
  · rw [a.1 hj, b.1 hj]
  · rcases a.2 hj with e | e
    · rcases b.2 hj with e' | e'
      · rw [e, e']
      · exact absurd e' (zT j)
    · exact absurd e (zS j)

/-- `∑_{S ∈ minorityStrings {i}} w^{cnt_1(S)} = (1 + w)^{n-1}`. -/
theorem sum_pow_cnt_one_minorityStrings (i : Fin n) (w : ℝ) :
    ∑ S ∈ minorityStrings {i}, w ^ cnt 1 S = (1 + w) ^ (n - 1) := by
  simp only [cnt]
  simp_rw [pow_card_filter_eq_prod (fun a : Fin 4 => a = 1) w]
  rw [minorityStrings, ← prod_univ_sum (fun j : Fin n =>
    if j ∈ ({i} : Finset (Fin n)) then ({2} : Finset (Fin 4)) else {0, 1})
    (fun _ a => if a = 1 then w else 1)]
  have h : ∀ j : Fin n, ∑ a ∈ (if j ∈ ({i} : Finset (Fin n)) then ({2} : Finset (Fin 4))
      else {0, 1}), (if a = 1 then w else 1) = if j ∈ ({i} : Finset (Fin n)) then 1 else 1 + w :=
    fun j => by
      by_cases hj : j ∈ ({i} : Finset (Fin n)) <;> simp [hj]
  simp_rw [h]
  rw [prod_ite, prod_const_one, prod_const, one_mul, filter_not, card_sdiff_of_subset
    (filter_subset _ _), card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter,
    card_singleton]

/-- **The strings with one letter `2` and letters `0, 1` elsewhere** (arXiv:2404.19005, proof of
`lem:ac`, the case `k = Θ(n)`, `l = 1`, `m = 0`): for `n ≥ 5`,
`2^n E ∑_x p(x)² ≥ 3 - (n + 2)/2^n + (n/2) e^{-2ℓ/n}`. -/
theorem three_sub_add_le_two_pow_mul_avgCollisionSparse (hn : 5 ≤ n) (ℓ : ℕ) :
    3 - (n + 2) / 2 ^ n + n / 2 * Real.exp (-(2 * ℓ / n)) ≤ 2 ^ n * avgCollisionSparse n ℓ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : (n.choose 2 : ℝ) = n * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  have hCpos : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  set f : (Fin n → Fin 4) → ℝ := fun S => (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ with hf
  set w := Real.exp (-(2 * ℓ / (n.choose 2 : ℝ))) with hw
  have hpqwle : ∀ S : Fin n → Fin 4, (pqw S : ℝ) ≤ n.choose 2 := fun S => by
    rw [← card_pair, pqw, ← Finset.card_univ]
    exact_mod_cast card_filter_le _ _
  have hf0 : ∀ S, 0 ≤ f S := fun S => pow_nonneg (by
    rw [sub_nonneg, div_le_one hCpos]; exact hpqwle S) ℓ
  have hf1 : ∀ S, f S ≤ 1 := fun S => pow_le_one₀ (by
    rw [sub_nonneg, div_le_one hCpos]; exact hpqwle S) (by
    have : 0 ≤ (pqw S : ℝ) / n.choose 2 := by positivity
    linarith)
  -- the termwise bound on `minorityStrings {i}`
  have hterm : ∀ i : Fin n, ∀ S ∈ minorityStrings {i}, w ^ cnt 1 S ≤ f S := by
    intro i S hS
    have hp : pqw S ≤ cnt 1 S := pqw_le_cnt_one_of_mem hS
    have hcn : cnt 1 S ≤ n := by
      rw [cnt]; exact (card_filter_le _ _).trans (by simp)
    have hu : (pqw S : ℝ) / n.choose 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ hCpos, hC]
      have : (pqw S : ℝ) ≤ n := by exact_mod_cast hp.trans hcn
      nlinarith
    calc w ^ cnt 1 S = Real.exp (-(2 * ((cnt 1 S : ℕ) : ℝ) / n.choose 2) * ℓ) := by
          rw [hw, ← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(2 * ((pqw S : ℕ) : ℝ) / n.choose 2) * ℓ) := by
          apply Real.exp_le_exp.2
          have : ((pqw S : ℕ) : ℝ) ≤ (cnt 1 S : ℕ) := by exact_mod_cast hp
          have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
          have : 2 * ((pqw S : ℕ) : ℝ) / n.choose 2 ≤ 2 * ((cnt 1 S : ℕ) : ℝ) / n.choose 2 :=
            div_le_div_of_nonneg_right (by linarith) hCpos.le
          nlinarith
      _ = Real.exp (-(2 * ((pqw S : ℝ) / n.choose 2))) ^ ℓ := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ f S := pow_le_pow_left₀ (Real.exp_pos _).le
          (exp_neg_two_mul_le_one_sub (by positivity) hu) ℓ
  -- disjointness
  have hdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => (minorityStrings {i}).filter fun S => pqw S ≠ 0) := by
    intro i _ j _ hij
    refine disjoint_left.2 fun S hS hS' => hij ?_
    have := (eq_two_iff_of_mem_minorityStrings (mem_filter.1 hS).1 i).2 (mem_singleton_self i)
    exact (mem_singleton.1 ((eq_two_iff_of_mem_minorityStrings (mem_filter.1 hS').1 i).1 this))
  set B := (univ : Finset (Fin n → Fin 4)).filter fun S => pqw S = 0 with hB
  set A := (univ : Finset (Fin n)).biUnion
    (fun i => (minorityStrings {i}).filter fun S => pqw S ≠ 0) with hA
  have hAB : Disjoint B A := by
    refine disjoint_left.2 fun S hS hS' => ?_
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hS'
    exact (mem_filter.1 hi).2 (mem_filter.1 hS).2
  have hBsum : ∑ S ∈ B, f S = 3 * 2 ^ n - 2 := by
    have h1 : ∀ S ∈ B, f S = 1 := fun S hS => by
      rw [hf]; simp only; rw [(mem_filter.1 hS).2]; simp
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, hB, card_pqw_eq_zero]
    have h2 : 2 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
    rw [Nat.cast_sub h2]
    norm_num
  have hAi : ∀ i : Fin n, (1 + w) ^ (n - 1) - 1 ≤
      ∑ S ∈ (minorityStrings {i}).filter (fun S => pqw S ≠ 0), f S := by
    intro i
    have hsplit := sum_filter_add_sum_filter_not (minorityStrings {i})
      (fun S => pqw S = 0) f
    have hz : ∑ S ∈ (minorityStrings {i}).filter (fun S => pqw S = 0), f S ≤ 1 := by
      calc ∑ S ∈ (minorityStrings {i}).filter (fun S => pqw S = 0), f S
          ≤ ∑ S ∈ (minorityStrings {i}).filter (fun S => pqw S = 0), (1 : ℝ) :=
            sum_le_sum fun S _ => hf1 S
        _ ≤ 1 := by
            rw [sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast card_filter_pqw_eq_zero_le_one i
    have hge : (1 + w) ^ (n - 1) ≤ ∑ S ∈ minorityStrings {i}, f S := by
      rw [← sum_pow_cnt_one_minorityStrings i w]
      exact sum_le_sum fun S hS => hterm i S hS
    linarith
  have hAsum : (n : ℝ) * ((1 + w) ^ (n - 1) - 1) ≤ ∑ S ∈ A, f S := by
    rw [hA, sum_biUnion hdisj]
    calc (n : ℝ) * ((1 + w) ^ (n - 1) - 1) = ∑ _i : Fin n, ((1 + w) ^ (n - 1) - 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i _ => hAi i
  have htot : 3 * 2 ^ n - 2 + (n : ℝ) * ((1 + w) ^ (n - 1) - 1) ≤ ∑ S, f S := by
    rw [← hBsum]
    calc ∑ S ∈ B, f S + (n : ℝ) * ((1 + w) ^ (n - 1) - 1) ≤ ∑ S ∈ B, f S + ∑ S ∈ A, f S := by
          linarith
      _ = ∑ S ∈ B ∪ A, f S := (sum_union hAB).symm
      _ ≤ ∑ S, f S := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => hf0 S
  -- `(1 + w)^{n-1} ≥ 2^{n-1} e^{-2ℓ/n}`
  set v := Real.exp (-(ℓ / (n.choose 2 : ℝ))) with hv
  have hwv : w = v ^ 2 := by rw [hw, hv, ← Real.exp_natCast_mul]; ring_nf
  have h1w : 2 * v ≤ 1 + w := by rw [hwv]; nlinarith [sq_nonneg (v - 1)]
  have hvpow : v ^ (n - 1) = Real.exp (-(2 * ℓ / n)) := by
    rw [hv, ← Real.exp_natCast_mul]
    congr 1
    rw [hC, Nat.cast_sub (by omega : 1 ≤ n)]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hpow : 2 ^ (n - 1) * Real.exp (-(2 * ℓ / n)) ≤ (1 + w) ^ (n - 1) := by
    rw [← hvpow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1w _
  rw [avgCollisionSparse_eq ℓ (by omega)]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h2n : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hmain : ((2 : ℝ) ^ n)⁻¹ * (3 * 2 ^ n - 2 + (n : ℝ) * ((1 + w) ^ (n - 1) - 1)) ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ S, f S := mul_le_mul_of_nonneg_left htot (by positivity)
  have hlhs : 3 - (n + 2) / 2 ^ n + n / 2 * Real.exp (-(2 * ℓ / n)) ≤
      ((2 : ℝ) ^ n)⁻¹ * (3 * 2 ^ n - 2 + (n : ℝ) * ((1 + w) ^ (n - 1) - 1)) := by
    have e : ((2 : ℝ) ^ n)⁻¹ * (3 * 2 ^ n - 2 + (n : ℝ) * ((1 + w) ^ (n - 1) - 1)) =
        3 - (n + 2) / 2 ^ n + n * (1 + w) ^ (n - 1) / 2 ^ n := by
      field_simp; ring
    rw [e]
    have : n / 2 * Real.exp (-(2 * ℓ / n)) ≤ n * (1 + w) ^ (n - 1) / 2 ^ n := by
      rw [h2n, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  exact hlhs.trans hmain

/-- **Depth of order `n log n` is necessary for anticoncentration** (arXiv:2404.19005,
Theorem `lem:ac`): for `n ≥ 5` and `ε > 0`, if `2^n E ∑_x p(x)² ≤ 3 + ε` then
`ℓ ≥ (n/2) log (n / (2 (ε + (n + 2)/2^n)))`. In particular the threshold `(11/4) n log n` of the
source is of the right order. -/
theorem le_depth_of_two_pow_mul_avgCollisionSparse_le (hn : 5 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (h : 2 ^ n * avgCollisionSparse n ℓ ≤ 3 + ε) :
    n / 2 * Real.log (n / (2 * (ε + (n + 2) / 2 ^ n))) ≤ ℓ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlow := three_sub_add_le_two_pow_mul_avgCollisionSparse hn ℓ
  set δ := ε + (n + 2) / 2 ^ n with hδ
  have hδ0 : 0 < δ := by positivity
  have he : Real.exp (-(2 * ℓ / n)) ≤ 2 * δ / n := by
    rw [le_div_iff₀ hn0]; linarith
  have hlog : -(2 * ℓ / n) ≤ Real.log (2 * δ / n) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]; exact he
  have hinv : Real.log (n / (2 * δ)) = -Real.log (2 * δ / n) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv]
  have : 2 * (ℓ : ℝ) / n = 2 / n * ℓ := by ring
  have hmul : n / 2 * (2 * ℓ / n) = (ℓ : ℝ) := by field_simp
  nlinarith

/-! ### Bounded-depth `Ω(2^n)` lower bound via Jensen's inequality -/

/-- **Exact sum of `PQ`-weights over all `4^n` strings**: for `n ≥ 2`, the average `PQ`-weight
is `(3 / 8) binom(n, 2)`, written in `ℕ` as `8 * ∑_S pqw(S) = 3 * 4^n * binom(n, 2)`. -/
theorem sum_pqw_eq (hn : 2 ≤ n) :
    8 * ∑ S : Fin n → Fin 4, pqw S = 3 * 4 ^ n * n.choose 2 := by
  have hswap : ∑ S : Fin n → Fin 4, pqw S =
      ∑ p : Pair n, #{S : Fin n → Fin 4 | S p.val.1 ≠ 0 ∧ S p.val.2 ≠ 0 ∧
        S p.val.1 ≠ S p.val.2} := by
    simp only [pqw, Finset.card_filter]
    rw [Finset.sum_comm]
  have hgoodPairs : #{ab : Fin 4 × Fin 4 | ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ ab.1 ≠ ab.2} = 6 := by decide
  have hpair : ∀ p : Pair n,
      #{S : Fin n → Fin 4 | S p.val.1 ≠ 0 ∧ S p.val.2 ≠ 0 ∧ S p.val.1 ≠ S p.val.2} =
        6 * 4 ^ (n - 2) := by
    intro p
    set i := p.val.1
    set j := p.val.2
    have hij : i ≠ j := p.property.ne
    let goodP : Finset (Fin 4 × Fin 4) :=
      univ.filter fun ab => ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ ab.1 ≠ ab.2
    have hfib : #{S : Fin n → Fin 4 | S i ≠ 0 ∧ S j ≠ 0 ∧ S i ≠ S j} =
        ∑ ab ∈ goodP, #{S : Fin n → Fin 4 | S i = ab.1 ∧ S j = ab.2} := by
      have hsub : (univ.filter fun S : Fin n → Fin 4 => S i ≠ 0 ∧ S j ≠ 0 ∧ S i ≠ S j) =
          goodP.biUnion fun ab => univ.filter fun S : Fin n → Fin 4 => S i = ab.1 ∧ S j = ab.2 := by
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, goodP]
        constructor
        · intro h; exact ⟨(S i, S j), h, rfl, rfl⟩
        · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩; exact hab
      rw [hsub, card_biUnion]
      intro ab _ ab' _ hne
      refine disjoint_left.2 fun S h1 h2 => hne ?_
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
    have hcard_ab : ∀ ab : Fin 4 × Fin 4,
        #{S : Fin n → Fin 4 | S i = ab.1 ∧ S j = ab.2} = 4 ^ (n - 2) := by
      intro ab
      have hset : (univ.filter fun S : Fin n → Fin 4 => S i = ab.1 ∧ S j = ab.2) =
          Fintype.piFinset fun k : Fin n =>
            if k = i then ({ab.1} : Finset (Fin 4))
            else if k = j then {ab.2} else univ := by
        ext S
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · rintro ⟨h1, h2⟩ k
          by_cases hki : k = i
          · subst hki; simp [h1]
          · by_cases hkj : k = j
            · subst hkj; simp [hki, h2]
            · simp [hki, hkj]
        · intro h
          refine ⟨?_, ?_⟩
          · simpa using h i
          · simpa [hij.symm] using h j
      rw [hset, Fintype.card_piFinset]
      have hterm : ∀ k : Fin n,
          #(if k = i then ({ab.1} : Finset (Fin 4)) else if k = j then {ab.2} else univ) =
            if k = i ∨ k = j then 1 else 4 := by
        intro k
        by_cases hki : k = i
        · simp [hki]
        · by_cases hkj : k = j
          · subst hkj; simp [hij.symm]
          · simp [hki, hkj]
      simp_rw [hterm]
      rw [prod_ite, prod_const_one, prod_const, one_mul, filter_not]
      have hpair_set : (univ.filter fun k : Fin n => k = i ∨ k = j) = {i, j} := by
        ext k; simp
      rw [card_sdiff_of_subset (filter_subset _ _), hpair_set, Finset.card_pair hij, card_univ,
        Fintype.card_fin]
    rw [hfib, sum_congr rfl fun ab _ => hcard_ab ab, sum_const, smul_eq_mul, hgoodPairs]
  rw [hswap, sum_congr rfl fun p _ => hpair p, sum_const, card_univ, card_pair, smul_eq_mul]
  have h4pow : 4 ^ n = 16 * 4 ^ (n - 2) := by
    calc 4 ^ n = 4 ^ (2 + (n - 2)) := by congr 1; omega
      _ = 16 * 4 ^ (n - 2) := by rw [pow_add]; norm_num
  rw [h4pow]
  ring

/-- **Bounded-depth lower bound on the sparse collision probability** (arXiv:2404.19005,
Theorem `lem:ac`): by Jensen's inequality on `x ↦ x^ℓ`,
`E ∑_x p(x)² ≥ (5 / 8)^ℓ` for all `n ≥ 2` and all depths `ℓ`. -/
theorem five_eighths_pow_le_avgCollisionSparse (hn : 2 ≤ n) (ℓ : ℕ) :
    (5 / 8 : ℝ) ^ ℓ ≤ avgCollisionSparse n ℓ := by
  have hCpos : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have h4pos : (0 : ℝ) < 4 ^ n := by positivity
  have hcard : (#(univ : Finset (Fin n → Fin 4)) : ℝ) = 4 ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_cast
  have hw0 : ∀ S ∈ (univ : Finset (Fin n → Fin 4)), (0 : ℝ) ≤ ((4 : ℝ) ^ n)⁻¹ :=
    fun _ _ => inv_nonneg.2 h4pos.le
  have hw1 : ∑ _S ∈ (univ : Finset (Fin n → Fin 4)), ((4 : ℝ) ^ n)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ h4pos.ne']
  have hmem : ∀ S ∈ (univ : Finset (Fin n → Fin 4)),
      1 - (pqw S : ℝ) / n.choose 2 ∈ Set.Ici (0 : ℝ) := by
    intro S _
    rw [Set.mem_Ici, sub_nonneg, div_le_one hCpos]
    rw [← card_pair, pqw, ← Finset.card_univ]
    exact_mod_cast card_filter_le _ _
  have hj := (convexOn_pow ℓ).map_sum_le hw0 hw1 hmem
  have havg : ∑ S ∈ (univ : Finset (Fin n → Fin 4)),
      ((4 : ℝ) ^ n)⁻¹ • (1 - (pqw S : ℝ) / n.choose 2) = 5 / 8 := by
    have hsumR : 8 * ∑ S : Fin n → Fin 4, (pqw S : ℝ) = 3 * (4 : ℝ) ^ n * n.choose 2 := by
      exact_mod_cast sum_pqw_eq hn
    simp only [smul_eq_mul, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      hcard, ← sum_div]
    field_simp [h4pos.ne', hCpos.ne']
    linarith
  have hrhs : ∑ S ∈ (univ : Finset (Fin n → Fin 4)),
      ((4 : ℝ) ^ n)⁻¹ • (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ = avgCollisionSparse n ℓ := by
    simp only [smul_eq_mul, ← mul_sum]
    have heq := avgCollisionSparse_eq (n := n) ℓ hn
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    have hdiv : avgCollisionSparse n ℓ =
        ((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ S : Fin n → Fin 4,
          (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ) := by
      rw [← heq, inv_mul_cancel_left₀ h2pos.ne']
    rw [hdiv, ← mul_assoc, ← mul_inv, ← h4]
  rw [havg, hrhs] at hj
  exact hj

/-- **Bounded-depth `Ω(2^n)` divergence** (arXiv:2404.19005, Theorem `lem:ac`, `eq:diverging`):
for every `n ≥ 2` and every depth `ℓ`, `2^n E ∑_x p(x)² ≥ (5 / 8)^ℓ 2^n`. In particular, for any
fixed depth bound `ℓ ≤ L`, `2^n E ∑_x p(x)² ≥ (5 / 8)^L 2^n = Ω(2^n)`. -/
theorem five_eighths_pow_mul_two_pow_le (hn : 2 ≤ n) (ℓ : ℕ) :
    (5 / 8 : ℝ) ^ ℓ * 2 ^ n ≤ 2 ^ n * avgCollisionSparse n ℓ := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (five_eighths_pow_le_avgCollisionSparse hn ℓ) (by positivity)

end Sparse

end IQP

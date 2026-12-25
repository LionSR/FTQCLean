/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ProductExpansion
import FTQCLean.Classical.Puncturing
import FTQCLean.Classical.RobustComplex

/-!
# Robustness from small covers, and the rank of row combinations

This file isolates the deterministic part of the Leverrier–Zémor proof that random local codes
give robust dual tensor codes (Appendix A of arXiv:2202.13641).

**Covers.** Let `C₁, C₂` have distances at least `D₁, D₂`, and let a word `x ∈ C₁ ⊞ C₂` vanish
off `(R × ι₂) ∪ (ι₁ × S)`. If `|R| ≤ D₁ / 2` and `|S| ≤ D₂ / 2`, then `x` vanishes off
`(R' × ι₂) ∪ (ι₁ × S')` with `|R'| D₂ ≤ |x|` and `|S'| D₁ ≤ |x|`
(`LinearCode.exists_small_cover_of_half`; Leverrier–Zémor, Lemma 31). If only `|R| < D₁` and
`|S| < D₂`, the same holds with `D₂ - |S|` and `D₁ - |R|` in place of `D₂` and `D₁`
(`LinearCode.exists_small_cover`). This variant covers words that Lemma 31 does not, and some loss
is needed there: for a weight-`d` word `u ∈ C₁` and a weight-`d` word `v ∈ C₂`, a position `i₀` in
the support of `u` and a position `j₀` in the support of `v`, the word
`u ⊗ e_{j₀} + 1_{supp u \ {i₀}} ⊗ v` is covered by `d - 1` rows and one column and has weight
`(d - 1)² + 1`, but no cover by `a` rows and `b` columns has `a d, b d ≤ |x|` once `d ≥ 3`.

**Rank of row combinations.** For an array `x`, write `x^T u = ∑ᵢ uᵢ xᵢ` for the combination of
its rows with coefficients `u`. If `x ∈ C₁ ⊞ C₂` then `x^T u ∈ C₂` for every `u ∈ C₁^⊥`
(`LinearCode.map_rowComb_dual_le`). If at least `(q - 1) ℓ + 1` rows of `x` are nonzero on the
columns of weight at most `ℓ`, and `q ℓ < D₁`, the space `x^T C₁^⊥` has dimension at least `q`
(`LinearCode.le_finrank_map_rowComb_dual`; Leverrier–Zémor, Lemma 24, Lemma 25 and Corollary 26).
This is what makes a fixed light word unlikely to lie in `C₁ ⊞ C₂` when `C₂` is random.

## Main results

* `LinearCode.exists_small_cover_of_half`, `LinearCode.exists_small_cover`,
  `LinearCode.isRobust_of_cover`,
  `LinearCode.IsRobust.improve`, `LinearCode.IsRobust.symm`.
* `LinearCode.rowComb`, `LinearCode.colSpace`, `LinearCode.map_rowComb_dual_le`,
  `LinearCode.finrank_map_rowComb_dual`: `dim (uᵀ x : u ∈ C₁^⊥) + dim (C₁ ∩ X) = dim X`,
  `LinearCode.le_finrank_map_rowComb_dual`.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, §3.5 and
  Appendix A.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

variable {K ι₁ ι₂ : Type*} [Field K]

/-! ### Small covers -/

section Cover

variable [DecidableEq K] [Fintype ι₁] [Fintype ι₂]

/-- **Small covers** (Leverrier–Zémor, Lemma 31). A word of `C₁ ⊞ C₂` covered by `R` rows and `S`
columns, with `|R| ≤ D₁ / 2` and `|S| ≤ D₂ / 2`, is covered by `R' ⊆ R` rows and `S' ⊆ S` columns
with `|R'| D₂ ≤ |x|` and `|S'| D₁ ≤ |x|`. -/
theorem exists_small_cover_of_half {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {D₁ D₂ : ℕ}
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a) (h₂ : ∀ b ∈ C₂, b ≠ 0 → D₂ ≤ hammingNorm b)
    {x : ι₁ × ι₂ → K} (hx : x ∈ dualTensor C₁ C₂) {R : Finset ι₁} {S : Finset ι₂}
    (hR : 2 * R.card ≤ D₁) (hS : 2 * S.card ≤ D₂)
    (hvan : ∀ i j, i ∉ R → j ∉ S → x (i, j) = 0) :
    ∃ R' : Finset ι₁, ∃ S' : Finset ι₂, R' ⊆ R ∧ S' ⊆ S ∧
      R'.card * D₂ ≤ hammingNorm x ∧ S'.card * D₁ ≤ hammingNorm x ∧
      ∀ i j, i ∉ R' → j ∉ S' → x (i, j) = 0 := by
  classical
  rcases D₁.eq_zero_or_pos with rfl | hD₁
  · obtain rfl : R = ∅ := card_eq_zero.1 (by omega)
    exact ⟨∅, S, subset_rfl, subset_rfl, by simp, by simp, hvan⟩
  rcases D₂.eq_zero_or_pos with rfl | hD₂
  · obtain rfl : S = ∅ := card_eq_zero.1 (by omega)
    exact ⟨R, ∅, subset_rfl, subset_rfl, by simp, by simp, hvan⟩
  obtain ⟨c, hc, r, hr, rfl, hcS, hrR⟩ := exists_split_of_vanish
    (inf_supp_eq_bot h₁ (by omega : R.card < D₁)) (inf_supp_eq_bot h₂ (by omega : S.card < D₂))
    hx hvan
  -- a nonzero column of `c` weighs at least `D₁`, twice the weight of that column of `r`
  have hrx : hammingNorm r ≤ hammingNorm (c + r) := by
    rw [hammingNorm_eq_sum_cols, hammingNorm_eq_sum_cols]
    refine sum_le_sum fun j _ => ?_
    have hadd : col (c + r) j = col c j + col r j := rfl
    by_cases hne : col c j = 0
    · rw [hadd, hne, zero_add]
    · have h1 := h₁ _ (hc.2 j) hne
      have h2 := RobustComplex.hammingNorm_col_le_of_vanish hrR j
      have h3 := hammingNorm_sub_le (col (c + r) j) (col r j)
      rw [hadd, add_sub_cancel_right] at h3
      rw [hadd]
      omega
  have hcx : hammingNorm c ≤ hammingNorm (c + r) := by
    rw [hammingNorm_eq_sum_rows, hammingNorm_eq_sum_rows]
    refine sum_le_sum fun i _ => ?_
    have hadd : row (c + r) i = row c i + row r i := rfl
    by_cases hne : row r i = 0
    · rw [hadd, hne, add_zero]
    · have h1 := h₂ _ (hr.1 i) hne
      have h2 := RobustComplex.hammingNorm_row_le_of_vanish hcS i
      have h3 := hammingNorm_sub_le (row (c + r) i) (row c i)
      rw [hadd, add_sub_cancel_left] at h3
      rw [hadd]
      omega
  refine ⟨rowSupp r, colSupp c, fun i hi => ?_, fun j hj => ?_, le_trans ?_ hrx, le_trans ?_ hcx,
    fun i j hi hj => ?_⟩
  · by_contra hiR
    exact (Finset.mem_filter.1 hi).2 (funext fun j => hrR i j hiR)
  · by_contra hjS
    exact (Finset.mem_filter.1 hj).2 (funext fun i => hcS i j hjS)
  · rw [hammingNorm_eq_sum_rows, ← smul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ fun i hi => h₂ _ (hr.1 i) (Finset.mem_filter.1 hi).2).trans
      (sum_le_sum_of_subset (subset_univ _))
  · rw [hammingNorm_eq_sum_cols, ← smul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ fun j hj => h₁ _ (hc.2 j) (Finset.mem_filter.1 hj).2).trans
      (sum_le_sum_of_subset (subset_univ _))
  · rw [Pi.add_apply, eq_zero_of_not_mem_colSupp hj i, eq_zero_of_not_mem_rowSupp hi j,
      add_zero]

/-- **Small covers**, a variant of Leverrier–Zémor, Lemma 31 (`exists_small_cover_of_half`) for
larger covers. A word of `C₁ ⊞ C₂` covered by `R` rows and `S` columns, with `|R| < D₁` and
`|S| < D₂`, is covered by `R' ⊆ R` rows and `S' ⊆ S` columns with `|R'| (D₂ - |S|) ≤ |x|` and
`|S'| (D₁ - |R|) ≤ |x|`. -/
theorem exists_small_cover {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {D₁ D₂ : ℕ}
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a) (h₂ : ∀ b ∈ C₂, b ≠ 0 → D₂ ≤ hammingNorm b)
    {x : ι₁ × ι₂ → K} (hx : x ∈ dualTensor C₁ C₂) {R : Finset ι₁} {S : Finset ι₂}
    (hR : R.card < D₁) (hS : S.card < D₂) (hvan : ∀ i j, i ∉ R → j ∉ S → x (i, j) = 0) :
    ∃ R' : Finset ι₁, ∃ S' : Finset ι₂, R' ⊆ R ∧ S' ⊆ S ∧
      R'.card * (D₂ - S.card) ≤ hammingNorm x ∧ S'.card * (D₁ - R.card) ≤ hammingNorm x ∧
      ∀ i j, i ∉ R' → j ∉ S' → x (i, j) = 0 := by
  classical
  obtain ⟨c, hc, r, hr, rfl, hcS, hrR⟩ := exists_split_of_vanish (inf_supp_eq_bot h₁ hR)
    (inf_supp_eq_bot h₂ hS) hx hvan
  refine ⟨rowSupp r, colSupp c, fun i hi => ?_, fun j hj => ?_, ?_, ?_, fun i j hi hj => ?_⟩
  · by_contra hiR
    refine (Finset.mem_filter.1 hi).2 ?_
    funext j
    exact hrR i j hiR
  · by_contra hjS
    refine (Finset.mem_filter.1 hj).2 ?_
    funext i
    exact hcS i j hjS
  · -- each nonzero row of `r` is a `C₂`-word, and `c` touches it only on `S`
    have hrow : ∀ i ∈ rowSupp r, D₂ - S.card ≤ hammingNorm (row (c + r) i) := by
      intro i hi
      have hne : row r i ≠ 0 := (Finset.mem_filter.1 hi).2
      have h1 := h₂ _ (hr.1 i) hne
      have h2 := RobustComplex.hammingNorm_row_le_of_vanish hcS i
      have h3 : row r i = row (c + r) i - row c i := by
        funext j; simp [row]
      have h4 := hammingNorm_sub_le (row (c + r) i) (row c i)
      rw [← h3] at h4
      omega
    calc (rowSupp r).card * (D₂ - S.card) = ∑ _i ∈ rowSupp r, (D₂ - S.card) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ rowSupp r, hammingNorm (row (c + r) i) := sum_le_sum hrow
      _ ≤ ∑ i, hammingNorm (row (c + r) i) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = hammingNorm (c + r) := (hammingNorm_eq_sum_rows _).symm
  · have hcol : ∀ j ∈ colSupp c, D₁ - R.card ≤ hammingNorm (col (c + r) j) := by
      intro j hj
      have hne : col c j ≠ 0 := (Finset.mem_filter.1 hj).2
      have h1 := h₁ _ (hc.2 j) hne
      have h2 := RobustComplex.hammingNorm_col_le_of_vanish hrR j
      have h3 : col c j = col (c + r) j - col r j := by
        funext i; simp [col]
      have h4 := hammingNorm_sub_le (col (c + r) j) (col r j)
      rw [← h3] at h4
      omega
    calc (colSupp c).card * (D₁ - R.card) = ∑ _j ∈ colSupp c, (D₁ - R.card) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ colSupp c, hammingNorm (col (c + r) j) := sum_le_sum hcol
      _ ≤ ∑ j, hammingNorm (col (c + r) j) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = hammingNorm (c + r) := (hammingNorm_eq_sum_cols _).symm
  · rw [Pi.add_apply, eq_zero_of_not_mem_colSupp hj i, eq_zero_of_not_mem_rowSupp hi j,
      add_zero]

/-- **Robustness from covers.** If every word of `C₁ ⊞ C₂` of weight at most `w` is covered by
at most `t₁ < D₁` rows and `t₂ < D₂` columns, then `C₁ ⊞ C₂` is `w`-robust with parameters
`D₁ - t₁` and `D₂ - t₂`. -/
theorem isRobust_of_cover {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {D₁ D₂ t₁ t₂ w : ℕ}
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a) (h₂ : ∀ b ∈ C₂, b ≠ 0 → D₂ ≤ hammingNorm b)
    (ht₁ : t₁ < D₁) (ht₂ : t₂ < D₂)
    (hcov : ∀ x ∈ dualTensor C₁ C₂, hammingNorm x ≤ w → ∃ R : Finset ι₁, ∃ S : Finset ι₂,
      R.card ≤ t₁ ∧ S.card ≤ t₂ ∧ ∀ i j, i ∉ R → j ∉ S → x (i, j) = 0) :
    IsRobust C₁ C₂ (D₁ - t₁) (D₂ - t₂) w := by
  intro x hx hxw
  obtain ⟨R, S, hR, hS, hvan⟩ := hcov x hx hxw
  obtain ⟨R', S', -, -, hR', hS', hvan'⟩ :=
    exists_small_cover h₁ h₂ hx (hR.trans_lt ht₁) (hS.trans_lt ht₂) hvan
  refine ⟨R', S', le_trans ?_ hR', le_trans ?_ hS', hvan'⟩
  · exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.mul_le_mul_left _ (by omega)

/-- **Improving robustness parameters.** If `C₁ ⊞ C₂` is `w`-robust with parameters `e₁, e₂`,
and `t₁, t₂` bound every `m` with `m e₂ ≤ w`, resp. `m e₁ ≤ w`, then it is `w`-robust with
parameters `D₁ - t₁` and `D₂ - t₂`, for distances `D₁ > t₁` and `D₂ > t₂`. -/
theorem IsRobust.improve {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {D₁ D₂ e₁ e₂ t₁ t₂ w : ℕ} (hrob : IsRobust C₁ C₂ e₁ e₂ w)
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a) (h₂ : ∀ b ∈ C₂, b ≠ 0 → D₂ ≤ hammingNorm b)
    (ht₁ : ∀ m, m * e₂ ≤ w → m ≤ t₁) (ht₂ : ∀ m, m * e₁ ≤ w → m ≤ t₂)
    (hD₁ : t₁ < D₁) (hD₂ : t₂ < D₂) :
    IsRobust C₁ C₂ (D₁ - t₁) (D₂ - t₂) w := by
  refine isRobust_of_cover h₁ h₂ hD₁ hD₂ fun x hx hxw => ?_
  obtain ⟨R, S, hR, hS, hvan⟩ := hrob x hx hxw
  exact ⟨R, S, ht₁ _ (hR.trans hxw), ht₂ _ (hS.trans hxw), hvan⟩

/-- **Robustness is symmetric** under transposition. -/
theorem IsRobust.symm {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {d₁ d₂ w : ℕ}
    (h : IsRobust C₁ C₂ d₁ d₂ w) : IsRobust C₂ C₁ d₂ d₁ w := by
  intro x hx hxw
  have hx' := transp_mem_dualTensor hx
  rw [← hammingNorm_transp] at hxw
  obtain ⟨R, S, hR, hS, hvan⟩ := h (transp x) hx' hxw
  rw [hammingNorm_transp] at hR hS
  exact ⟨S, R, hS, hR, fun i j hi hj => hvan j i hj hi⟩

end Cover

/-! ### Rank of row combinations -/

section Rank

variable [Fintype ι₁]

/-- The combination `u ↦ ∑ᵢ uᵢ xᵢ` of the rows of an array `x`. -/
def rowComb (x : ι₁ × ι₂ → K) : (ι₁ → K) →ₗ[K] (ι₂ → K) :=
  Matrix.vecMulLinear (Matrix.of fun i j => x (i, j))

theorem rowComb_apply (x : ι₁ × ι₂ → K) (u : ι₁ → K) (j : ι₂) :
    rowComb x u j = ∑ i, u i * x (i, j) := rfl

/-- **Row combinations of a dual tensor word** (Leverrier–Zémor, Appendix A): if
`x ∈ C₁ ⊞ C₂`, then `∑ᵢ uᵢ xᵢ ∈ C₂` for every `u ∈ C₁^⊥`. -/
theorem map_rowComb_dual_le {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {x : ι₁ × ι₂ → K} (hx : x ∈ dualTensor C₁ C₂) : C₁.dual.map (rowComb x) ≤ C₂ := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  have hsplit : rowComb (a + b) u = rowComb a u + ∑ i, u i • row b i := by
    funext j
    simp only [rowComb_apply, Pi.add_apply, mul_add, sum_add_distrib, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, row]
  have ha0 : rowComb a u = 0 := by
    funext j
    have := mem_dual.1 hu _ (ha.2 j)
    rw [rowComb_apply, Pi.zero_apply, ← this]
    simp only [dotProduct, col]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [hsplit, ha0, zero_add]
  exact C₂.sum_mem fun i _ => C₂.smul_mem _ (hb.1 i)

section ColSpace

variable [Fintype ι₂]

/-- The span of the columns of an array. -/
def colSpace (x : ι₁ × ι₂ → K) : LinearCode K ι₁ :=
  LinearMap.range (Matrix.mulVecLin (Matrix.of fun i j => x (i, j)))

omit [Fintype ι₁] in
theorem colSpace_eq_span (x : ι₁ × ι₂ → K) :
    colSpace x = Submodule.span K (Set.range (col x)) := by
  rw [colSpace, Matrix.range_mulVecLin]
  rfl

omit [Fintype ι₁] in
theorem col_mem_colSpace (x : ι₁ × ι₂ → K) (j : ι₂) : col x j ∈ colSpace x := by
  rw [colSpace_eq_span]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- The kernel of `u ↦ uᵀ x` is the dual of the column space. -/
theorem ker_rowComb (x : ι₁ × ι₂ → K) : LinearMap.ker (rowComb x) = (colSpace x).dual := by
  classical
  set M : Matrix ι₁ ι₂ K := Matrix.of fun i j => x (i, j)
  ext u
  rw [LinearMap.mem_ker, mem_dual]
  constructor
  · rintro hu _ ⟨y, rfl⟩
    rw [dotProduct_comm, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec]
    have : u ᵥ* M = rowComb x u := rfl
    rw [this, hu, zero_dotProduct]
  · intro hu
    funext j
    have := hu _ ⟨Pi.single j 1, rfl⟩
    rw [dotProduct_comm, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec,
      dotProduct_single, mul_one] at this
    exact this

/-- **Rank of `C₁^⊥`-combinations of rows.** -/
theorem finrank_map_rowComb_dual (C₁ : LinearCode K ι₁) (x : ι₁ × ι₂ → K) :
    finrank K (C₁.dual.map (rowComb x)) + finrank K (C₁ ⊓ colSpace x : LinearCode K ι₁) =
      finrank K (colSpace x) := by
  set P := colSpace x
  have hrn := LinearMap.finrank_range_add_finrank_ker ((rowComb x).domRestrict C₁.dual)
  rw [LinearMap.range_domRestrict] at hrn
  have hk : finrank K (LinearMap.ker ((rowComb x).domRestrict C₁.dual)) =
      finrank K (C₁.dual ⊓ P.dual : LinearCode K ι₁) := by
    rw [LinearMap.ker_domRestrict, ker_rowComb, ← Submodule.map_comap_subtype]
    exact (Submodule.equivMapOfInjective _ C₁.dual.injective_subtype _).finrank_eq
  rw [hk] at hrn
  have hdual : (C₁.dual ⊓ P.dual : LinearCode K ι₁) = (C₁ ⊔ P).dual := by
    rw [← dual_dual (C₁.dual ⊓ P.dual), dual_inf, dual_dual, dual_dual]
  rw [hdual] at hrn
  have e1 := finrank_dual_add_finrank C₁
  have e2 := finrank_dual_add_finrank (C₁ ⊔ P)
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq C₁ P
  omega

end ColSpace

variable [DecidableEq K]

/-- **Greedy independent columns** (Leverrier–Zémor, Lemma 25). If the columns in `L` have
weight at most `ℓ`, and the rows meeting them number more than `q' ℓ` for every `q' < q`, then
some columns in `L` span a space of dimension at least `q` whose words vanish off a set `U` of at
most `q ℓ` rows. -/
theorem exists_span_cols (x : ι₁ × ι₂ → K) (L : Finset ι₂) {ℓ : ℕ}
    (hL : ∀ j ∈ L, hammingNorm (col x j) ≤ ℓ) :
    ∀ q : ℕ, (∀ q' < q, q' * ℓ < #{i | ∃ j ∈ L, x (i, j) ≠ 0}) →
      ∃ J ⊆ L, ∃ U : Finset ι₁, U.card ≤ q * ℓ ∧
        Submodule.span K (col x '' (J : Set ι₂)) ≤ supp (U : Set ι₁) ∧
        q ≤ finrank K (Submodule.span K (col x '' (J : Set ι₂))) := by
  classical
  intro q
  induction q with
  | zero =>
    intro _
    exact ⟨∅, empty_subset _, ∅, by simp, by simp, Nat.zero_le _⟩
  | succ q ih =>
    intro hq
    obtain ⟨J, hJ, U, hU, hspan, hrank⟩ := ih fun q' hq' => hq q' (by omega)
    have hlt : U.card < #{i | ∃ j ∈ L, x (i, j) ≠ 0} := hU.trans_lt (hq q (by omega))
    obtain ⟨i, hiN, hiU⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨j, hjL, hij⟩ := (Finset.mem_filter.1 hiN).2
    set Uj : Finset ι₁ := {i' | x (i', j) ≠ 0}
    have hUj : Uj.card ≤ ℓ := hL j hjL
    have hnot : col x j ∉ Submodule.span K (col x '' (J : Set ι₂)) := by
      intro hmem
      exact hij (hspan hmem i (by simpa using hiU))
    refine ⟨insert j J, insert_subset hjL hJ, U ∪ Uj, ?_, ?_, ?_⟩
    · have := card_union_le U Uj
      rw [Nat.succ_mul]
      omega
    · rw [coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_le_iff]
      refine ⟨?_, hspan.trans fun y hy i' hi' => hy i' (by simp_all)⟩
      rw [Submodule.span_singleton_le_iff_mem]
      intro i' hi'
      by_contra h
      exact hi' (mem_coe.2 (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)))
    · have hlt' : Submodule.span K (col x '' (J : Set ι₂)) <
          Submodule.span K (col x '' ((insert j J : Finset ι₂) : Set ι₂)) := by
        refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (by simp))) fun h => hnot ?_
        rw [h]
        exact Submodule.subset_span ⟨j, by simp, rfl⟩
      exact Nat.succ_le_of_lt (hrank.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt'))

/-- **Rank of row combinations** (Leverrier–Zémor, Lemma 24 and Corollary 26). Let `C₁` have
distance at least `D₁`. If the columns in `L` have weight at most `ℓ`, more than `(q - 1) ℓ` rows
of `x` are nonzero on `L`, and `q ℓ < D₁`, then `x^T C₁^⊥` has dimension at least `q`. -/
theorem le_finrank_map_rowComb_dual [Finite ι₂] {C₁ : LinearCode K ι₁} {D₁ : ℕ}
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → D₁ ≤ hammingNorm a) (x : ι₁ × ι₂ → K) (L : Finset ι₂) {ℓ q : ℕ}
    (hL : ∀ j ∈ L, hammingNorm (col x j) ≤ ℓ)
    (hq : (q - 1) * ℓ < #{i | ∃ j ∈ L, x (i, j) ≠ 0}) (hqD : q * ℓ < D₁) :
    q ≤ finrank K (C₁.dual.map (rowComb x)) := by
  classical
  cases nonempty_fintype ι₂
  obtain ⟨J, -, U, hU, hspan, hrank⟩ := exists_span_cols x L hL q fun q' hq' =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hq
  set V := Submodule.span K (col x '' (J : Set ι₂))
  -- `V` lies in the column space and meets `C₁` trivially
  have hVP : V ≤ colSpace x := Submodule.span_le.2 fun y hy => by
    obtain ⟨j, -, rfl⟩ := hy
    exact col_mem_colSpace x j
  have hVC : C₁ ⊓ V = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_left _ hspan).trans (inf_supp_eq_bot h₁ (hU.trans_lt hqD)).le)
  have hdisj : V ⊓ (C₁ ⊓ colSpace x : LinearCode K ι₁) = ⊥ :=
    eq_bot_iff.2 fun y hy => hVC.le ⟨hy.2.1, hy.1⟩
  have h1 := finrank_map_rowComb_dual C₁ x
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq V (C₁ ⊓ colSpace x : LinearCode K ι₁)
  have h3 := Submodule.finrank_mono (sup_le hVP (inf_le_right : C₁ ⊓ colSpace x ≤ colSpace x))
  rw [hdisj, finrank_bot] at h2
  omega

end Rank

end LinearCode

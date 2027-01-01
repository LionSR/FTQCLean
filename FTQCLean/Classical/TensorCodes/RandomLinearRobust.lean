/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.RandomLocalCodesPE
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Random codes of fixed rates are linearly robust

For fixed rates `ρ_a, ρ_b ∈ (0, 1)` there are constants `δ₁, δ₂ > 0` such that, for every large
length `Δ`, some codes `C_A`, `C_B` of length `Δ` and dimensions `⌊ρ_a Δ⌋`, `⌊ρ_b Δ⌋` satisfy:

* `C_A`, `C_B`, `C_A^⊥`, `C_B^⊥` have distance at least `δ₁ Δ`;
* `(C_A, C_B)` and `(C_A^⊥, C_B^⊥)` are `δ₂ Δ`-robust.

This is Corollary `cor:robust-code-exist` of Dinur, Hsieh, Lin and Vidick. Robustness is
`LinearCode.IsProductExpanding`: at equal lengths `Δ`, product expansion with constant `δ₂` says
that every `x ∈ C_A ⊞ C_B` splits as `c + r` with `δ₂ Δ (‖c‖ + ‖r‖) ≤ |x|`, which is their
Definition `def:robust` with `d₂ = δ₂ Δ`.

## The proof

The source counts matrices of rank `r` with light rows and columns. We use the proof of
Kalachev and Panteleev instead, whose deterministic part and whose count of sparse-generic codes
are in the library (`LinearCode.isProductExpanding_of_sparseGeneric`,
`LinearCode.card_not_sparseGeneric_ofCheck_le`). All parameters are proportional to `Δ`:
sparsity `2 b`, rank `t` and weight `b (b + 1)`, with `b = Δ / (1024 E²)` and `t = Δ / (4 E)`,
when all four codes have dimension at least `Δ / E`.

`LinearCode.card_mem_dualTensor_mul_le` needs `4 k ≤ n`. Here any fixed rate is allowed
(`LinearCode.card_mem_dualTensor_trunc_le`): instead of the whole column space `X` of a word we
use a subspace `X' ≤ X` of dimension `t + 1`, since `X ∩ C` has at least the codimension in `X`
that `X' ∩ C` has in `X'`.

The constants are `δ₁ = 1 / (1024 E²)` and `δ₂ = 1 / (2²² E⁴)`. They are not those of the source,
whose Theorem `thm:random-tensor-codes-are-robust` gives a region of `(δ₁, δ₂)` through the
binary entropy. That region is not proved here.

## Main results

* `LinearCode.hammingBallCard_two_pow_le`: `V₂(n, d) ^ M ≤ 2 ^ n` when `8 M² d ≤ n`.
* `LinearCode.card_mem_dualTensor_trunc_le`: a word of high rank is rarely in a random dual tensor
  code, for all rates.
* `LinearCode.LinearlyRobust`, `LinearCode.LinearlyRobust.exists_split`: the properties of the
  codes, and robustness in the form of the source.
* `LinearCode.card_not_linearRobustPair_le`: at most a quarter of the pairs of matrices fail.
* `LinearCode.exists_linear_robust_of_le`: the codes, for all dimensions between `Δ / E` and
  `Δ - Δ / E`.
* `LinearCode.exists_linear_robust`: the corollary for fixed rates.
* `LinearCode.dhlv_condition_pos`, `LinearCode.exists_dhlv_local_codes`: the condition
  `d₁ d₂ - λ d₂ - 8 λ Δ > 0` holds for `λ ≤ c Δ`, with `c` depending only on the rates.

## References

* I. Dinur, M.-H. Hsieh, T.-C. Lin and T. Vidick, *Good quantum LDPC codes with linear time
  decoders*, arXiv:2206.07750, Definition `def:robust`, Corollary `cor:robust-code-exist`.
* G. Kalachev and P. Panteleev, *Two-sided robustly testable codes*, arXiv:2206.09973, Theorem 1.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

/-! ### Small Hamming balls -/

/-- **Balls of small linear radius are small**: `V₂(n, d) ^ M ≤ 2 ^ n` when `8 M² d ≤ n`. -/
theorem hammingBallCard_two_pow_le {M n d : ℕ} (hd : 8 * M ^ 2 * d ≤ n) :
    hammingBallCard 2 n d ^ M ≤ 2 ^ n := by
  obtain ⟨L, hLM⟩ : ∃ L, L = 4 * M := ⟨_, rfl⟩
  have hL : (0 : ℝ) < 2 ^ L := by positivity
  have h := hammingBallCard_two_mul_pow_le n d (t := 1 / 2 ^ L) (by positivity)
    (by rw [div_le_one hL]; exact one_le_pow₀ (by norm_num))
  have h4 : ((1 : ℝ) + 1 / 2 ^ L) ^ L ≤ 4 := by
    have h1 : (1 : ℝ) + 1 / 2 ^ L ≤ Real.exp (1 / 2 ^ L) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    calc ((1 : ℝ) + 1 / 2 ^ L) ^ L ≤ Real.exp (1 / 2 ^ L) ^ L :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp (L * (1 / 2 ^ L)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.2 ?_
          rw [mul_one_div, div_le_one hL]
          exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
      _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
  set V : ℝ := (hammingBallCard 2 n d : ℝ)
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have hV : V ≤ (1 + 1 / 2 ^ L) ^ n * 2 ^ (L * d) := by
    have e : ((1 : ℝ) / 2 ^ L) ^ d * 2 ^ (L * d) = 1 := by
      rw [pow_mul, ← mul_pow, one_div, inv_mul_cancel₀ hL.ne', one_pow]
    calc V = V * (1 / 2 ^ L) ^ d * 2 ^ (L * d) := by rw [mul_assoc, e, mul_one]
      _ ≤ _ := by gcongr
  have hsq : (V ^ M) ^ 4 ≤ ((2 : ℝ) ^ n) ^ 4 := by
    calc (V ^ M) ^ 4 = V ^ L := by rw [← pow_mul, mul_comm M 4, hLM]
      _ ≤ ((1 + 1 / 2 ^ L) ^ n * 2 ^ (L * d)) ^ L := pow_le_pow_left₀ hV0 hV _
      _ = ((1 + 1 / 2 ^ L) ^ L) ^ n * 2 ^ (L * d * L) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n L]
      _ ≤ 4 ^ n * 2 ^ (2 * n) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) h4 _)
            (pow_le_pow_right₀ (by norm_num) ?_) (by positivity) (by positivity)
          calc L * d * L = 2 * (8 * M ^ 2 * d) := by rw [hLM]; ring
            _ ≤ 2 * n := Nat.mul_le_mul_left _ hd
      _ = ((2 : ℝ) ^ n) ^ 4 := by
          rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1; ring
  have := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  simp only [V] at this
  exact_mod_cast this

/-- `V₂(n, d) ≤ 2 ^ (n / M + 1)` when `8 M² d ≤ n`. -/
theorem hammingBallCard_two_le_two_pow_div {M n d : ℕ} (hM : 1 ≤ M) (hd : 8 * M ^ 2 * d ≤ n) :
    hammingBallCard 2 n d ≤ 2 ^ (n / M + 1) := by
  refine le_of_pow_le_pow_left₀ (n := M) (by omega) (Nat.zero_le _)
    ((hammingBallCard_two_pow_le hd).trans ?_)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ n (by omega)).le

/-! ### Words of high rank -/

section Rank

variable {K : Type*} [Field K] {ι₁ ι₂ κ₁ κ₂ : Type*}

variable [Fintype K] [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]

open scoped Classical in
/-- **High-rank words are rarely in a random dual tensor code, for all rates.** Let `G` have `k₁`
rows, `H` have `k₂` rows, `t + 1 ≤ k₁`, `2 (t + 1) ≤ n - k₁`, `2 R ≤ n - k₁` and `R ≤ k₂`. A word
of column rank above `t` lies in `ofGenerator G ⊞ ofCheck H` for at most a `2 q ^ (-R ⌈(t+1)/2⌉)`
fraction of the pairs `(G, H)`. -/
theorem card_mem_dualTensor_trunc_le (x : ι₁ × ι₂ → K) {n k₁ k₂ t R : ℕ}
    (hι₁ : Fintype.card ι₁ = n) (hι₂ : Fintype.card ι₂ = n) (hκ₁ : Fintype.card κ₁ = k₁)
    (hκ₂ : Fintype.card κ₂ = k₂) (htk : t + 1 ≤ k₁) (htn : 2 * (t + 1) + k₁ ≤ n)
    (hR₁ : 2 * R + k₁ ≤ n) (hR₂ : R ≤ k₂) (hm : t < finrank K (colSpace x)) :
    #{p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K | x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2)} *
        Fintype.card K ^ (R * ((t + 2) / 2)) ≤ 2 * Fintype.card K ^ (n * k₁ + n * k₂) := by
  set q := Fintype.card K
  have hq : 1 ≤ q := Fintype.card_pos
  obtain ⟨w, hw, hwX⟩ := exists_linearIndependent_mem (j := t + 1) hm
  set X' := Submodule.span K (Set.range w)
  have hX' : X' ≤ colSpace x := Submodule.span_le.2 (Set.range_subset_iff.2 hwX)
  have hdim : finrank K X' = t + 1 := by
    rw [finrank_span_eq_card hw, Fintype.card_fin]
  set j := (t + 2) / 2
  have hj1 : 1 ≤ j := by omega
  have hjk : j ≤ k₁ := by omega
  have h := card_mem_dualTensor_sub_le (κ₁ := κ₁) (κ₂ := κ₂) x hX' hj1
  have hbad := card_le_finrank_inf_ofGenerator_le (κ := κ₁) X' j
  simp only [hι₁, hι₂, hκ₁, hκ₂, hdim] at h hbad
  have e1 : (q ^ (t + 1)) ^ j * ((q ^ k₁) ^ j * q ^ (n * (k₁ - j))) * q ^ (n * k₂) *
      q ^ (R * j) ≤ q ^ (n * k₁ + n * k₂) := by
    simp only [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right hq
    have h0 : n * (k₁ - j) + n * j = n * k₁ := by rw [← mul_add, Nat.sub_add_cancel hjk]
    have h2 : (t + 1 + k₁ + R) * j ≤ n * j := Nat.mul_le_mul_right _ (by omega)
    have h3 : (t + 1 + k₁ + R) * j = (t + 1) * j + k₁ * j + R * j := by ring
    omega
  have e2 : q ^ (n * k₁) * (q ^ (n + (j - 1) - (t + 1))) ^ k₂ * q ^ (R * j) ≤
      q ^ (n * k₁ + n * k₂) := by
    simp only [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right hq
    have h1 : n + (j - 1) - (t + 1) + j ≤ n := by omega
    have h2 := Nat.mul_le_mul_right k₂ h1
    rw [add_mul] at h2
    have h3 : R * j ≤ j * k₂ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hR₂
    omega
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [add_mul, two_mul]
  exact Nat.add_le_add
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbad)).trans e1) e2

end Rank

/-! ### The parameters -/

/-- The dimension `k` is at distance at least `n / E` from `0` and from `n`, and `n` is large. -/
structure RateRegime (E n k : ℕ) : Prop where
  pos : 1 ≤ E
  large : 64 * E ≤ n
  le : n ≤ E * k
  add_le : E * k + n ≤ E * n

/-- The sparsity scale `b = n / (1024 E²)`. -/
def linB (E n : ℕ) : ℕ := n / (1024 * E ^ 2)

/-- The rank threshold `t = n / (4 E)`. -/
def linT (E n : ℕ) : ℕ := n / (4 * E)

theorem mul_linB_le (E n : ℕ) : 1024 * E ^ 2 * linB E n ≤ n := Nat.mul_div_le _ _

theorem lt_mul_linB {E n : ℕ} (hE : 1 ≤ E) : n < 1024 * E ^ 2 * (linB E n + 1) :=
  Nat.lt_mul_div_succ n (by positivity)

namespace RateRegime

variable {E n k : ℕ}

/-- The complementary dimension is in the same regime. -/
theorem compl (h : RateRegime E n k) : RateRegime E n (n - k) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hk : k ≤ n := by
    by_contra hk
    have := Nat.mul_le_mul_left E (not_le.1 hk).le
    omega
  have e : E * (n - k) + E * k = E * n := by rw [← mul_add, Nat.sub_add_cancel hk]
  exact ⟨h1, h2, by omega, by omega⟩

theorem le_n (h : RateRegime E n k) : k ≤ n := by
  by_contra hk
  have := Nat.mul_le_mul_left E (not_le.1 hk).le
  have := h.add_le; have := h.large; have := h.pos
  omega

theorem ge (h : RateRegime E n k) : 64 ≤ k := by
  have h2 : E * 64 ≤ E * k := by have := h.large; have := h.le; omega
  exact Nat.le_of_mul_le_mul_left h2 h.pos

theorem four_mul_linT_le (h : RateRegime E n k) : 4 * linT E n ≤ k := by
  have h1 : 4 * E * linT E n ≤ n := Nat.mul_div_le _ _
  refine Nat.le_of_mul_le_mul_left (c := E) ?_ h.pos
  calc E * (4 * linT E n) = 4 * E * linT E n := by ring
    _ ≤ E * k := h1.trans h.le

theorem ball_exp_le (h : RateRegime E n k) : 4 * (n / (8 * E) + 1) + 16 ≤ k := by
  have h1 : 8 * E * (n / (8 * E)) ≤ n := Nat.mul_div_le _ _
  have h2 : 8 * (n / (8 * E)) ≤ k := by
    refine Nat.le_of_mul_le_mul_left (c := E) ?_ h.pos
    calc E * (8 * (n / (8 * E))) = 8 * E * (n / (8 * E)) := by ring
      _ ≤ E * k := h1.trans h.le
  have := h.ge
  omega

theorem two_mul_div_le (h : RateRegime E n k) : 2 * (n / (2 * E)) ≤ k := by
  have h1 : 2 * E * (n / (2 * E)) ≤ n := Nat.mul_div_le _ _
  refine Nat.le_of_mul_le_mul_left (c := E) ?_ h.pos
  calc E * (2 * (n / (2 * E))) = 2 * E * (n / (2 * E)) := by ring
    _ ≤ E * k := h1.trans h.le

theorem one_le_linT (h : RateRegime E n k) : 1 ≤ linT E n := by
  have := h.pos; have := h.large
  exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)

theorem ball_sparse_le (h : RateRegime E n k) :
    hammingBallCard 2 n (2 * linB E n) ≤ 2 ^ (n / (8 * E) + 1) := by
  have hE := h.pos
  refine hammingBallCard_two_le_two_pow_div (by omega) ?_
  calc 8 * (8 * E) ^ 2 * (2 * linB E n) = 1024 * E ^ 2 * linB E n := by ring
    _ ≤ n := mul_linB_le E n

/-- The exponent needed for the union bound on high-rank words. -/
theorem weight_count_le (h : RateRegime E n k) {w : ℕ}
    (hV : hammingBallCard 2 (n * n) w ≤ 2 ^ (n * n / (64 * E ^ 2) + 1)) :
    hammingBallCard 2 (n * n) w * 2 * 32 ≤
      2 ^ (n / (2 * E) * ((linT E n + 2) / 2)) := by
  have hE := h.pos
  have hn := h.large
  set R := n / (2 * E)
  set j := (linT E n + 2) / 2
  set u := n * n / (64 * E ^ 2)
  have hu : 64 * E ^ 2 * u ≤ n * n := Nat.mul_div_le _ _
  have hR : n < 2 * E * (R + 1) := Nat.lt_mul_div_succ n (by omega)
  have hT : n < 4 * E * (linT E n + 1) := Nat.lt_mul_div_succ n (by omega)
  have hj : n ≤ 8 * E * j := by
    have : linT E n + 1 ≤ 2 * j := by omega
    calc n ≤ 4 * E * (linT E n + 1) := hT.le
      _ ≤ 4 * E * (2 * j) := Nat.mul_le_mul_left _ this
      _ = 8 * E * j := by ring
  have hR32 : 32 ≤ R := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hj8 : 8 ≤ j := by
    refine Nat.le_of_mul_le_mul_left (c := 8 * E) ?_ (by omega)
    calc 8 * E * 8 = 64 * E := by ring
      _ ≤ 8 * E * j := hn.trans hj
  have h4 : 4 * u ≤ j * (R + 1) := by
    refine Nat.le_of_mul_le_mul_left (c := 16 * E ^ 2) ?_ (by positivity)
    calc 16 * E ^ 2 * (4 * u) = 64 * E ^ 2 * u := by ring
      _ ≤ n * n := hu
      _ ≤ (8 * E * j) * (2 * E * (R + 1)) := Nat.mul_le_mul hj hR.le
      _ = 16 * E ^ 2 * (j * (R + 1)) := by ring
  calc _ ≤ 2 ^ (u + 1) * 2 * 32 := by gcongr
    _ = 2 ^ (u + 7) := by rw [pow_add, pow_add]; norm_num; ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith)

/-- The entropy of light words is below the exponent of `card_mem_dualTensor_trunc_le`. -/
theorem ball_weight_le (h : RateRegime E n k) :
    hammingBallCard 2 (n * n) (linB E n * (linB E n + 1)) * 2 * 32 ≤
      2 ^ (n / (2 * E) * ((linT E n + 2) / 2)) := by
  have hE := h.pos
  set b := linB E n
  have hb : 1024 * E ^ 2 * b ≤ n := mul_linB_le E n
  have hM : 1 ≤ 64 * E ^ 2 := by have : 0 < E ^ 2 := by positivity
                                 omega
  have hV := hammingBallCard_two_le_two_pow_div (n := n * n) (d := b * (b + 1)) hM (by
    have h1 : b * (b + 1) ≤ 2 * (b * b) := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · simp [h0]
      · nlinarith
    calc 8 * (64 * E ^ 2) ^ 2 * (b * (b + 1)) ≤ 8 * (64 * E ^ 2) ^ 2 * (2 * (b * b)) :=
          Nat.mul_le_mul_left _ h1
      _ = (256 * E ^ 2 * b) * (256 * E ^ 2 * b) := by ring
      _ ≤ n * n := Nat.mul_le_mul (by nlinarith) (by nlinarith))
  exact h.weight_count_le hV

end RateRegime

/-! ### Counting -/

section Pair

universe u

variable {A B : Type u} [Fintype A] [Fintype B] {E n k k₁ k₂ : ℕ}

/-- The rows of `G` are independent: they generate a code of dimension `k`. -/
def HasFullRank (G : Matrix (Fin k) A F2) : Prop := finrank F2 (ofGenerator G) = k

open scoped Classical in
theorem card_not_sparseGeneric_ofCheck_rate_le_of_ball [DecidableEq A] {b : ℕ}
    (hball : hammingBallCard 2 n (2 * b) ≤ 2 ^ (n / (8 * E) + 1))
    (h : RateRegime E n k)
    (hA : Fintype.card A = n) :
    #{G : Matrix (Fin k) A F2 | ¬ IsSparseGeneric (ofCheck G) (2 * b) (linT E n)} * 32 ≤
      2 ^ (n * k) := by
  obtain ⟨M, hM, hMe⟩ : ∃ M, M ≤ _ ∧ #{G : Matrix (Fin k) A F2 |
      ¬ IsSparseGeneric (ofCheck G) (2 * b) (linT E n)} = M :=
    ⟨_, card_not_sparseGeneric_ofCheck_le (K := F2) (ι := A) (κ := Fin k) _ _, by congr!⟩
  rw [hMe]
  refine (Nat.mul_le_mul_right _ hM).trans ?_
  simp only [ZMod.card, Fintype.card_fin, hA]
  exact sum_mul_le_of_term _ _ _ fun d hd => term_check_le hball h.ball_exp_le
    (by have := h.four_mul_linT_le; omega) h.le_n hd

open scoped Classical in
/-- Few random kernels fail sparse genericity, at any rate. -/
theorem card_not_sparseGeneric_ofCheck_rate_le [DecidableEq A] (h : RateRegime E n k)
    (hA : Fintype.card A = n) :
    #{G : Matrix (Fin k) A F2 | ¬ IsSparseGeneric (ofCheck G) (2 * linB E n) (linT E n)} * 32 ≤
      2 ^ (n * k) :=
  card_not_sparseGeneric_ofCheck_rate_le_of_ball h.ball_sparse_le h hA

open scoped Classical in
theorem card_not_sparseGeneric_ofGenerator_rate_le_of_ball [DecidableEq A] {b : ℕ}
    (hball : hammingBallCard 2 n (2 * b) ≤ 2 ^ (n / (8 * E) + 1))
    (h : RateRegime E n k)
    (hA : Fintype.card A = n) :
    #{G : Matrix (Fin k) A F2 | ¬ IsSparseGeneric (ofGenerator G) (2 * b) (linT E n)} *
      32 ≤ 2 ^ (n * k) := by
  obtain ⟨M, hM, hMe⟩ : ∃ M, M ≤ _ ∧ #{G : Matrix (Fin k) A F2 |
      ¬ IsSparseGeneric (ofGenerator G) (2 * b) (linT E n)} = M :=
    ⟨_, card_not_sparseGeneric_ofGenerator_le (K := F2) (ι := A) (κ := Fin k) _ _, by congr!⟩
  rw [hMe]
  refine (Nat.mul_le_mul_right _ hM).trans ?_
  simp only [ZMod.card, Fintype.card_fin, hA]
  have hc := h.compl
  have hk := h.le_n
  exact sum_mul_le_of_term _ _ _ fun d hd => term_gen_le (r := n - k) hball
    hc.ball_exp_le (by have := hc.four_mul_linT_le; omega)
    (by have := h.four_mul_linT_le; omega) (by omega) hd

open scoped Classical in
/-- Few random row spaces fail sparse genericity, at any rate. -/
theorem card_not_sparseGeneric_ofGenerator_rate_le [DecidableEq A] (h : RateRegime E n k)
    (hA : Fintype.card A = n) :
    #{G : Matrix (Fin k) A F2 | ¬ IsSparseGeneric (ofGenerator G) (2 * linB E n) (linT E n)} *
      32 ≤ 2 ^ (n * k) :=
  card_not_sparseGeneric_ofGenerator_rate_le_of_ball h.ball_sparse_le h hA

open scoped Classical in
/-- Few random matrices have dependent rows, at any rate. -/
theorem card_rank_ne_rate_le [DecidableEq A] (h : RateRegime E n k) (hA : Fintype.card A = n) :
    #{G : Matrix (Fin k) A F2 | ¬ HasFullRank G} * 32 ≤ 2 ^ (n * k) := by
  have h1 := card_pow_mul_card_not_generates_le (K := F2) (ι := A) k 0
  rw [card_matrix, ZMod.card, hA, hammingBallCard_zero, mul_one, Fintype.card_fin] at h1
  obtain ⟨M, hM, hMe⟩ : ∃ M, 2 ^ n * M ≤ (2 ^ k - 1) * 2 ^ (n * k) ∧
      #{G : Matrix (Fin k) A F2 | ¬ HasFullRank G} ≤ M :=
    ⟨_, h1, card_le_card fun G hG => by
      simp only [mem_filter, mem_univ, true_and] at hG ⊢
      exact fun hg => hG hg.1⟩
  have hk := h.compl.ge
  have hkn := h.le_n
  have e : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  have h5 : 32 ≤ 2 ^ (n - k) :=
    (by norm_num : 32 = 2 ^ 5).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  refine (Nat.mul_le_mul_right 32 hMe).trans ?_
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ k) ?_ (by positivity)
  calc 2 ^ k * (M * 32) ≤ 2 ^ k * (M * 2 ^ (n - k)) := by gcongr
    _ = 2 ^ n * M := by rw [e]; ring
    _ ≤ (2 ^ k - 1) * 2 ^ (n * k) := hM
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)

open scoped Classical in
theorem card_highRank_rate_le_of_ball [DecidableEq A] [DecidableEq B] {b : ℕ}
    (hV : hammingBallCard 2 (n * n) (b * (b + 1)) * 2 * 32 ≤
      2 ^ (n / (2 * E) * ((linT E n + 2) / 2)))
    (h₁ : RateRegime E n k₁)
    (h₂ : RateRegime E n k₂) (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    #{p : Matrix (Fin k₁) A F2 × Matrix (Fin k₂) B F2 |
        ∃ x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
          hammingNorm x ≤ b * (b + 1) ∧ linT E n < finrank F2 (colSpace x)} * 32 ≤
      2 ^ (n * k₁ + n * k₂) := by
  have hc := h₁.compl
  have hk := h₁.le_n
  have t1 := h₁.four_mul_linT_le
  have t2 := hc.four_mul_linT_le
  have t0 := h₁.one_le_linT
  have r1 := hc.two_mul_div_le
  have r2 := h₂.two_mul_div_le
  set P := 2 ^ (n / (2 * E) * ((linT E n + 2) / 2))
  have h := card_exists_highRank_le (K := F2) (ι₁ := A) (ι₂ := B) (κ₁ := Fin k₁) (κ₂ := Fin k₂)
    (b * (b + 1)) (linT E n) P (2 * 2 ^ (n * k₁ + n * k₂)) fun x hx => by
      have := card_mem_dualTensor_trunc_le (K := F2) (κ₁ := Fin k₁) (κ₂ := Fin k₂)
        (R := n / (2 * E)) x hA hB (Fintype.card_fin k₁) (Fintype.card_fin k₂) (by omega)
        (by omega) (by omega) (by omega) hx
      simpa only [ZMod.card] using this
  simp only [ZMod.card, hA, hB] at h
  obtain ⟨M, hM, hMe⟩ : ∃ M, M * P ≤ _ ∧
      #{p : Matrix (Fin k₁) A F2 × Matrix (Fin k₂) B F2 |
        ∃ x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
          hammingNorm x ≤ b * (b + 1) ∧ linT E n < finrank F2 (colSpace x)} = M :=
    ⟨_, h, by congr!⟩
  rw [hMe]
  refine Nat.le_of_mul_le_mul_right (c := P) ?_ (by positivity)
  calc M * 32 * P = M * P * 32 := by ring
    _ ≤ hammingBallCard 2 (n * n) (b * (b + 1)) *
          (2 * 2 ^ (n * k₁ + n * k₂)) * 32 := Nat.mul_le_mul_right _ hM
    _ = 2 ^ (n * k₁ + n * k₂) *
          (hammingBallCard 2 (n * n) (b * (b + 1)) * 2 * 32) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hV

open scoped Classical in
/-- Few random pairs have a light high-rank word in `ofGenerator G ⊞ ofCheck H`, at any rate. -/
theorem card_highRank_rate_le [DecidableEq A] [DecidableEq B] (h₁ : RateRegime E n k₁)
    (h₂ : RateRegime E n k₂) (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    #{p : Matrix (Fin k₁) A F2 × Matrix (Fin k₂) B F2 |
        ∃ x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
          hammingNorm x ≤ linB E n * (linB E n + 1) ∧ linT E n < finrank F2 (colSpace x)} * 32 ≤
      2 ^ (n * k₁ + n * k₂) :=
  card_highRank_rate_le_of_ball h₁.ball_weight_le h₁ h₂ hA hB

/-- A rare event for the first factor is rare for the pair. -/
theorem card_filter_fst_mul_le {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop)
    [DecidablePred P] {c N : ℕ} (h : #{a | P a} * c ≤ N) :
    #{p : α × β | P p.1} * c ≤ N * Fintype.card β := by
  rw [show ({p : α × β | P p.1} : Finset _) = ({a | P a} : Finset α) ×ˢ univ by ext; simp,
    card_product, card_univ, mul_right_comm]
  exact Nat.mul_le_mul_right _ h

/-- A rare event for the second factor is rare for the pair. -/
theorem card_filter_snd_mul_le {α β : Type*} [Fintype α] [Fintype β] (P : β → Prop)
    [DecidablePred P] {c N : ℕ} (h : #{b | P b} * c ≤ N) :
    #{p : α × β | P p.2} * c ≤ Fintype.card α * N := by
  rw [show ({p : α × β | P p.2} : Finset _) = univ ×ˢ ({b | P b} : Finset β) by ext; simp,
    card_product, card_univ, mul_assoc]
  exact Nat.mul_le_mul_left _ h

/-- **Linearly robust random pairs**: the matrices have full rank, the four codes are
sparse-generic, and no light word of either dual tensor code has high rank, at a specified
sparsity scale `b`. By default this is `linB E n`. -/
structure LinearRobustPair (E n : ℕ) (G : Matrix (Fin k₁) A F2) (H : Matrix (Fin k₂) B F2)
    (b : ℕ := linB E n) : Prop where
  rankG : HasFullRank G
  rankH : HasFullRank H
  genG : IsSparseGeneric (ofGenerator G) (2 * b) (linT E n)
  chkH : IsSparseGeneric (ofCheck H) (2 * b) (linT E n)
  chkG : IsSparseGeneric (ofCheck G) (2 * b) (linT E n)
  genH : IsSparseGeneric (ofGenerator H) (2 * b) (linT E n)
  rank : ∀ x ∈ dualTensor (ofGenerator G) (ofCheck H),
    hammingNorm x ≤ b * (b + 1) → finrank F2 (colSpace x) ≤ linT E n
  rank' : ∀ y ∈ dualTensor (ofGenerator H) (ofCheck G),
    hammingNorm y ≤ b * (b + 1) → finrank F2 (colSpace y) ≤ linT E n

open scoped Classical in
theorem card_not_linearRobustPair_le_of_ball [DecidableEq A] [DecidableEq B] {b : ℕ}
    (hball : hammingBallCard 2 n (2 * b) ≤ 2 ^ (n / (8 * E) + 1))
    (hV : hammingBallCard 2 (n * n) (b * (b + 1)) * 2 * 32 ≤
      2 ^ (n / (2 * E) * ((linT E n + 2) / 2)))
    (h₁ : RateRegime E n k₁)
    (h₂ : RateRegime E n k₂) (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    #{p : Matrix (Fin k₁) A F2 × Matrix (Fin k₂) B F2 | ¬ LinearRobustPair E n p.1 p.2 b} * 4 ≤
      Fintype.card (Matrix (Fin k₁) A F2) * Fintype.card (Matrix (Fin k₂) B F2) := by
  set MA := Matrix (Fin k₁) A F2
  set MB := Matrix (Fin k₂) B F2
  set a := 2 * b
  set t := linT E n
  set w := b * (b + 1)
  have hMA : Fintype.card MA = 2 ^ (n * k₁) := by
    rw [card_matrix, ZMod.card, hA, Fintype.card_fin]
  have hMB : Fintype.card MB = 2 ^ (n * k₂) := by
    rw [card_matrix, ZMod.card, hB, Fintype.card_fin]
  set N := Fintype.card MA * Fintype.card MB
  have hN : 2 ^ (n * k₁ + n * k₂) = N := by rw [pow_add, ← hMA, ← hMB]
  set E1 : Finset (MA × MB) := {p | ¬ HasFullRank p.1}
  set E2 : Finset (MA × MB) := {p | ¬ HasFullRank p.2}
  set E3 : Finset (MA × MB) := {p | ¬ IsSparseGeneric (ofGenerator p.1) a t}
  set E4 : Finset (MA × MB) := {p | ¬ IsSparseGeneric (ofCheck p.2) a t}
  set E5 : Finset (MA × MB) := {p | ¬ IsSparseGeneric (ofCheck p.1) a t}
  set E6 : Finset (MA × MB) := {p | ¬ IsSparseGeneric (ofGenerator p.2) a t}
  set E7 : Finset (MA × MB) := {p | ∃ x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
    hammingNorm x ≤ w ∧ t < finrank F2 (colSpace x)}
  set E8 : Finset (MA × MB) := {p | ∃ y ∈ dualTensor (ofGenerator p.2) (ofCheck p.1),
    hammingNorm y ≤ w ∧ t < finrank F2 (colSpace y)}
  have hA1 : 2 ^ (n * k₁) * Fintype.card MB ≤ N := by rw [← hMA]
  have hB1 : Fintype.card MA * 2 ^ (n * k₂) ≤ N := by rw [← hMB]
  have b1 : #E1 * 32 ≤ N :=
    (card_filter_fst_mul_le _ (card_rank_ne_rate_le h₁ hA)).trans hA1
  have b2 : #E2 * 32 ≤ N :=
    (card_filter_snd_mul_le _ (card_rank_ne_rate_le h₂ hB)).trans hB1
  have b3 : #E3 * 32 ≤ N :=
    (card_filter_fst_mul_le _
      (card_not_sparseGeneric_ofGenerator_rate_le_of_ball hball h₁ hA)).trans hA1
  have b4 : #E4 * 32 ≤ N :=
    (card_filter_snd_mul_le _
      (card_not_sparseGeneric_ofCheck_rate_le_of_ball hball h₂ hB)).trans hB1
  have b5 : #E5 * 32 ≤ N :=
    (card_filter_fst_mul_le _
      (card_not_sparseGeneric_ofCheck_rate_le_of_ball hball h₁ hA)).trans hA1
  have b6 : #E6 * 32 ≤ N :=
    (card_filter_snd_mul_le _
      (card_not_sparseGeneric_ofGenerator_rate_le_of_ball hball h₂ hB)).trans hB1
  have b7 : #E7 * 32 ≤ N :=
    (card_highRank_rate_le_of_ball hV h₁ h₂ hA hB).trans hN.le
  have b8 : #E8 * 32 ≤ N := by
    have he : #E8 = #{p : MB × MA | ∃ y ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
          hammingNorm y ≤ w ∧ t < finrank F2 (colSpace y)} :=
      card_equiv (Equiv.prodComm MA MB) fun p => by
        simp only [E8, mem_filter, mem_univ, true_and, Equiv.prodComm_apply, Prod.fst_swap,
          Prod.snd_swap]
    rw [he]
    exact (card_highRank_rate_le_of_ball hV h₂ h₁ hB hA).trans (by rw [add_comm]; exact hN.le)
  have hsub : ({p : MA × MB | ¬ LinearRobustPair E n p.1 p.2 b} : Finset _) ⊆
      (E1 ∪ E2 ∪ (E3 ∪ E4)) ∪ (E5 ∪ E6 ∪ (E7 ∪ E8)) := by
    intro p hp
    simp only [E1, E2, E3, E4, E5, E6, E7, E8, mem_union, mem_filter, mem_univ,
      true_and] at hp ⊢
    by_contra hall
    simp only [not_or, not_not, not_exists, not_and, not_lt] at hall
    obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, g7, g8⟩ := hall
    exact hp ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩
  have htot := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))))
  clear hMA hMB hN hA1 hB1 hsub
  clear_value E1 E2 E3 E4 E5 E6 E7 E8 N
  refine (Nat.mul_le_mul_right 4 (le_of_eq_of_le (by congr!) htot)).trans ?_
  omega

open scoped Classical in
/-- **Most random pairs are linearly robust**: at most a quarter of the pairs of matrices fail
`LinearRobustPair`. -/
theorem card_not_linearRobustPair_le [DecidableEq A] [DecidableEq B] (h₁ : RateRegime E n k₁)
    (h₂ : RateRegime E n k₂) (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    #{p : Matrix (Fin k₁) A F2 × Matrix (Fin k₂) B F2 | ¬ LinearRobustPair E n p.1 p.2} * 4 ≤
      Fintype.card (Matrix (Fin k₁) A F2) * Fintype.card (Matrix (Fin k₂) B F2) :=
  card_not_linearRobustPair_le_of_ball h₁.ball_sparse_le h₁.ball_weight_le h₁ h₂ hA hB

/-! ### Linear robustness -/

/-- **Product expansion with an absolute constant**: two sparse-generic codes of length `n`, with
parameters proportional to `n` and without light words of high rank, are
`1 / (2²² E⁴)`-product-expanding. -/
theorem isProductExpanding_linear (hE : 1 ≤ E) (ht : 1 ≤ linT E n) {C₁ : LinearCode F2 A}
    {C₂ : LinearCode F2 B} (hA : Fintype.card A = n) (hB : Fintype.card B = n)
    (h₁ : IsSparseGeneric C₁ (2 * linB E n) (linT E n))
    (h₂ : IsSparseGeneric C₂ (2 * linB E n) (linT E n))
    (hrank : ∀ x ∈ dualTensor C₁ C₂, hammingNorm x ≤ linB E n * (linB E n + 1) →
      finrank F2 (colSpace x) ≤ linT E n) :
    IsProductExpanding C₁ C₂ (1 / (2 ^ 22 * (E : ℝ) ^ 4)) := by
  classical
  set b := linB E n
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hE2 : (1 : ℝ) ≤ (E : ℝ) ^ 2 := one_le_pow₀ hE'
  have hb : (n : ℝ) ≤ 1024 * (E : ℝ) ^ 2 * (b + 1) := by exact_mod_cast (lt_mul_linB hE).le
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine isProductExpanding_of_sparseGeneric (b := b) (w := b * (b + 1)) h₁ h₂ ht le_rfl le_rfl
    (fun x hx hw => ⟨hrank x hx hw, by rw [finrank_rowSpace]; exact hrank x hx hw⟩)
    (by positivity) ?_ ?_
  · rw [hA, hB, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have h4 : (E : ℝ) ^ 2 ≤ (E : ℝ) ^ 4 := pow_le_pow_right₀ hE' (by norm_num)
    have h5 : 1024 * (E : ℝ) ^ 2 * (b + 1) ≤ 1024 * (E : ℝ) ^ 4 * (b + 1) := by gcongr
    have h6 : 0 ≤ (E : ℝ) ^ 4 * (b + 1) := by positivity
    linarith
  · rw [hA, hB, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    push_cast
    have h5 : (n : ℝ) * n ≤ (1024 * (E : ℝ) ^ 2 * (b + 1)) * (1024 * (E : ℝ) ^ 2 * (b + 1)) :=
      mul_le_mul hb hb hn0 (by positivity)
    have h6 : (b + 1 : ℝ) * (b + 1) ≤ 2 * (b * (b + 1) + 1) := by nlinarith
    have h7 : (0 : ℝ) ≤ 2 ^ 21 * (E : ℝ) ^ 4 := by positivity
    calc (2 : ℝ) * n * n ≤ 2 * ((1024 * (E : ℝ) ^ 2 * (b + 1)) *
          (1024 * (E : ℝ) ^ 2 * (b + 1))) := by linarith
      _ = 2 ^ 21 * (E : ℝ) ^ 4 * ((b + 1) * (b + 1)) := by ring
      _ ≤ 2 ^ 21 * (E : ℝ) ^ 4 * (2 * (b * (b + 1) + 1)) := by gcongr
      _ = (b * (b + 1) + 1) * (2 ^ 22 * (E : ℝ) ^ 4) := by ring

/-- **Codes of linear distance and linear robustness.** The pair `(C_A, C_B)` of codes of length
`n` and its dual pair have distances at least `δ₁ n` and are product-expanding with constant `δ₂`,
that is, `δ₂ n`-robust in the sense of Dinur, Hsieh, Lin and Vidick (Definition `def:robust`). -/
structure LinearlyRobust (δ₁ δ₂ : ℝ) (CA : LinearCode F2 A) (CB : LinearCode F2 B) : Prop where
  dist_A : ∀ v ∈ CA, v ≠ 0 → δ₁ * Fintype.card A ≤ hammingNorm v
  dist_B : ∀ v ∈ CB, v ≠ 0 → δ₁ * Fintype.card B ≤ hammingNorm v
  dist_A_dual : ∀ v ∈ CA.dual, v ≠ 0 → δ₁ * Fintype.card A ≤ hammingNorm v
  dist_B_dual : ∀ v ∈ CB.dual, v ≠ 0 → δ₁ * Fintype.card B ≤ hammingNorm v
  robust : IsProductExpanding CA CB δ₂
  robust_dual : IsProductExpanding CA.dual CB.dual δ₂

/-- **Robustness in the form of Dinur, Hsieh, Lin and Vidick** (Definition `def:robust` with
`d₂ = δ₂ n`): every `x ∈ C_A ⊞ C_B` splits as `c + r`, columns of `c` in `C_A` and rows of `r` in
`C_B`, with `δ₂ n (‖c‖ + ‖r‖) ≤ |x|`. -/
theorem LinearlyRobust.exists_split {δ₁ δ₂ : ℝ} {CA : LinearCode F2 A} {CB : LinearCode F2 B}
    (h : LinearlyRobust δ₁ δ₂ CA CB) (hA : Fintype.card A = n) (hB : Fintype.card B = n)
    {x : A × B → F2} (hx : x ∈ dualTensor CA CB) :
    ∃ c ∈ productCode CA ⊤, ∃ r ∈ productCode ⊤ CB, x = c + r ∧
      δ₂ * n * ((colSupp c).card + (rowSupp r).card) ≤ hammingNorm x := by
  obtain ⟨c, hc, r, hr, hxe, hle⟩ := h.robust x hx
  refine ⟨c, hc, r, hr, hxe, ?_⟩
  rwa [hA, hB, ← mul_add, ← mul_assoc] at hle

/-- The codes of a linearly robust pair of matrices are linearly robust. -/
theorem LinearRobustPair.linearlyRobust {G : Matrix (Fin k₁) A F2} {H : Matrix (Fin k₂) B F2}
    (h : LinearRobustPair E n G H) (hE : 1 ≤ E) (ht : 1 ≤ linT E n)
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    LinearlyRobust (1 / (1024 * (E : ℝ) ^ 2)) (1 / (2 ^ 22 * (E : ℝ) ^ 4)) (ofGenerator G)
      (ofCheck H) := by
  classical
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have key : ∀ m : ℕ, 2 * linB E n < m → 1 / (1024 * (E : ℝ) ^ 2) * n ≤ m := by
    intro m hm
    have h1 : (n : ℝ) ≤ 1024 * (E : ℝ) ^ 2 * (linB E n + 1) := by
      exact_mod_cast (lt_mul_linB hE).le
    have h2 : (linB E n + 1 : ℝ) ≤ m := by exact_mod_cast (by omega : linB E n + 1 ≤ m)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm]
    exact h1.trans (by gcongr)
  refine ⟨?_, ?_, ?_, ?_, isProductExpanding_linear hE ht hA hB h.genG h.chkH h.rank, ?_⟩
  · intro v hv h0; rw [hA]; exact key _ (h.genG.dist ht v hv h0)
  · intro v hv h0; rw [hB]; exact key _ (h.chkH.dist ht v hv h0)
  · intro v hv h0
    rw [dual_ofGenerator] at hv
    rw [hA]; exact key _ (h.chkG.dist ht v hv h0)
  · intro v hv h0
    rw [dual_ofCheck] at hv
    rw [hB]; exact key _ (h.genH.dist ht v hv h0)
  · rw [dual_ofGenerator, dual_ofCheck]
    exact (isProductExpanding_linear hE ht hB hA h.genH h.chkG h.rank').symm

/-- **Linearly robust codes, uniformly in the dimensions.** For `n ≥ 64 E` and all dimensions
`k_A, k_B` between `n / E` and `n - n / E` there are codes `C_A`, `C_B` of length `n` and these
dimensions which are linearly robust with `δ₁ = 1 / (1024 E²)` and `δ₂ = 1 / (2²² E⁴)`. -/
theorem exists_linear_robust_of_le {kA kB : ℕ} (h₁ : RateRegime E n kA)
    (h₂ : RateRegime E n kB) (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    ∃ (CA : LinearCode F2 A) (CB : LinearCode F2 B), finrank F2 CA = kA ∧ finrank F2 CB = kB ∧
      LinearlyRobust (1 / (1024 * (E : ℝ) ^ 2)) (1 / (2 ^ 22 * (E : ℝ) ^ 4)) CA CB := by
  classical
  have hbad := card_not_linearRobustPair_le h₁ h₂.compl hA hB
  obtain ⟨⟨G, H⟩, hGH⟩ : ∃ p : Matrix (Fin kA) A F2 × Matrix (Fin (n - kB)) B F2,
      LinearRobustPair E n p.1 p.2 := by
    by_contra hall
    simp only [not_exists] at hall
    rw [filter_true_of_mem fun p _ => hall p, card_univ, Fintype.card_prod] at hbad
    have : 0 < Fintype.card (Matrix (Fin kA) A F2) * Fintype.card (Matrix (Fin (n - kB)) B F2) :=
      Nat.mul_pos Fintype.card_pos Fintype.card_pos
    omega
  dsimp only at hGH
  refine ⟨_, _, hGH.rankG, ?_, hGH.linearlyRobust h₁.pos h₁.one_le_linT hA hB⟩
  have h := finrank_dual_add_finrank (ofGenerator H)
  rw [dual_ofGenerator, show finrank F2 (ofGenerator H) = n - kB from hGH.rankH, hB] at h
  have := h₂.le_n
  omega

end Pair

/-- The dimension `⌊ρ n⌋` of a fixed rate `ρ` is in the regime for `n` large. -/
theorem rateRegime_floor {ρ : ℝ} {E n : ℕ} (hE : 1 ≤ E) (hn : 64 * E ≤ n) (h0 : 2 / E ≤ ρ)
    (h1 : ρ ≤ 1 - 2 / E) : RateRegime E n ⌊ρ * n⌋₊ := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hn' : (64 : ℝ) * E ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hρ : 0 ≤ ρ := le_trans (by positivity) h0
  have a0 : 2 ≤ E * ρ := by rwa [div_le_iff₀ hE', mul_comm] at h0
  have a1 : E * ρ ≤ E - 2 := by
    have := mul_le_mul_of_nonneg_left h1 hE'.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hE'.ne'] at this
  have f0 := Nat.floor_le (mul_nonneg hρ hn0)
  have f1 := Nat.lt_floor_add_one (ρ * n)
  refine ⟨hE, hn, ?_, ?_⟩
  · have : (n : ℝ) ≤ E * (⌊ρ * n⌋₊ : ℝ) := by nlinarith
    exact_mod_cast this
  · have : (E * (⌊ρ * n⌋₊ : ℝ) + n : ℝ) ≤ E * n := by nlinarith
    exact_mod_cast this

universe u in
/-- **Random codes of fixed rates are linearly robust** (Dinur, Hsieh, Lin and Vidick, Corollary
`cor:robust-code-exist`). For fixed `ρ_a, ρ_b ∈ (0, 1)` there are constants `δ₁, δ₂ > 0` such
that, for every large length `Δ`, there are codes `C_A`, `C_B` of length `Δ` with

* `dim C_A = ⌊ρ_a Δ⌋` and `dim C_B = ⌊ρ_b Δ⌋`,
* `C_A`, `C_B`, `C_A^⊥`, `C_B^⊥` of distance at least `δ₁ Δ`,
* `(C_A, C_B)` and `(C_A^⊥, C_B^⊥)` both `δ₂ Δ`-robust.

The source writes `ρ_a Δ` for the dimensions, which must be integers. -/
theorem exists_linear_robust {ρa ρb : ℝ} (ha : ρa ∈ Set.Ioo (0 : ℝ) 1)
    (hb : ρb ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ (A B : Type u) [Fintype A] [Fintype B],
      Fintype.card A = Δ → Fintype.card B = Δ →
        ∃ (CA : LinearCode F2 A) (CB : LinearCode F2 B),
          finrank F2 CA = ⌊ρa * Δ⌋₊ ∧ finrank F2 CB = ⌊ρb * Δ⌋₊ ∧ LinearlyRobust δ₁ δ₂ CA CB := by
  set m := min (min ρa (1 - ρa)) (min ρb (1 - ρb))
  have hm : 0 < m := by
    simp only [m, lt_min_iff, sub_pos]
    exact ⟨⟨ha.1, ha.2⟩, hb.1, hb.2⟩
  obtain ⟨E, hE⟩ := exists_nat_ge (2 / m)
  have hE0 : (0 : ℝ) < E := (by positivity : (0 : ℝ) < 2 / m).trans_le hE
  have hE1 : 1 ≤ E := by exact_mod_cast hE0
  have hEm : 2 / (E : ℝ) ≤ m := by
    rw [div_le_iff₀ hE0]; rwa [div_le_iff₀ hm, mul_comm] at hE
  have m1 : m ≤ ρa := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : m ≤ 1 - ρa := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : m ≤ ρb := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : m ≤ 1 - ρb := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨_, by positivity, _, by positivity, 64 * E, fun Δ hΔ A B _ _ hA hB =>
    exists_linear_robust_of_le (rateRegime_floor hE1 hΔ (by linarith) (by linarith))
      (rateRegime_floor hE1 hΔ (by linarith) (by linarith)) hA hB⟩

/-! ### The condition of Dinur, Hsieh, Lin and Vidick on the parameters -/

/-- **The parameter condition with linear constants.** If `d₁ = δ₁ Δ`, `d₂ = δ₂ Δ` and
`λ ≤ c Δ` with `c < δ₁ δ₂ / (δ₂ + 8)`, then `d₁ d₂ - λ d₂ - 8 λ Δ > 0`, the hypothesis of
Corollary `cor:co-distance` of Dinur, Hsieh, Lin and Vidick. -/
theorem dhlv_condition_pos {δ₁ δ₂ c lam Δ : ℝ} (hΔ : 0 < Δ) (hδ₂ : 0 < δ₂)
    (hc : c < δ₁ * δ₂ / (δ₂ + 8)) (hlam : lam ≤ c * Δ) :
    0 < (δ₁ * Δ) * (δ₂ * Δ) - lam * (δ₂ * Δ) - 8 * lam * Δ := by
  have h8 : 0 < δ₂ + 8 := by linarith
  have hc' : c * (δ₂ + 8) < δ₁ * δ₂ := (lt_div_iff₀ h8).1 hc
  have e : (δ₁ * Δ) * (δ₂ * Δ) - lam * (δ₂ * Δ) - 8 * lam * Δ =
      Δ * (δ₁ * δ₂ * Δ - lam * (δ₂ + 8)) := by ring
  rw [e]
  refine mul_pos hΔ ?_
  have : lam * (δ₂ + 8) ≤ c * Δ * (δ₂ + 8) := mul_le_mul_of_nonneg_right hlam h8.le
  nlinarith

universe u in
/-- **Local codes for the codes of Dinur, Hsieh, Lin and Vidick.** For fixed rates there are
constants `c, δ₁, δ₂ > 0`, depending only on the rates, such that for every large `Δ` some codes
of length `Δ` and dimensions `⌊ρ_a Δ⌋`, `⌊ρ_b Δ⌋` are linearly robust with `δ₁`, `δ₂`, and
`d₁ d₂ - λ d₂ - 8 λ Δ > 0` for `d₁ = δ₁ Δ`, `d₂ = δ₂ Δ` and every `λ ≤ c Δ`. -/
theorem exists_dhlv_local_codes {ρa ρb : ℝ} (ha : ρa ∈ Set.Ioo (0 : ℝ) 1)
    (hb : ρb ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > (0 : ℝ), ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀,
      ∀ (A B : Type u) [Fintype A] [Fintype B], Fintype.card A = Δ → Fintype.card B = Δ →
        ∃ (CA : LinearCode F2 A) (CB : LinearCode F2 B),
          finrank F2 CA = ⌊ρa * Δ⌋₊ ∧ finrank F2 CB = ⌊ρb * Δ⌋₊ ∧ LinearlyRobust δ₁ δ₂ CA CB ∧
            ∀ lam : ℝ, lam ≤ c * Δ →
              0 < (δ₁ * Δ) * (δ₂ * Δ) - lam * (δ₂ * Δ) - 8 * lam * Δ := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, Δ₀, h⟩ := exists_linear_robust.{u} ha hb
  have h8 : (0 : ℝ) < δ₂ + 8 := by linarith
  refine ⟨δ₁ * δ₂ / (2 * (δ₂ + 8)), by positivity, δ₁, hδ₁, δ₂, hδ₂, max Δ₀ 1, fun Δ hΔ A B _ _
    hA hB => ?_⟩
  obtain ⟨CA, CB, h1, h2, h3⟩ := h Δ (le_of_max_le_left hΔ) A B hA hB
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (le_of_max_le_right hΔ : 1 ≤ Δ)
  refine ⟨CA, CB, h1, h2, h3, fun lam hlam => dhlv_condition_pos hΔ0 hδ₂ ?_ hlam⟩
  have hp : 0 < δ₁ * δ₂ / (δ₂ + 8) := by positivity
  rw [mul_comm 2, ← div_div]
  linarith

end LinearCode

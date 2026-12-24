/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.RademacherMGF
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Johnson–Lindenstrauss lemma for random sign matrices

Let `R` be a uniformly random `k × n` matrix of signs `±1` (Achlioptas' database-friendly
projection). For a fixed `a ∈ ℝⁿ` with `σ² = ‖a‖²`, the quantity `Q = ‖R a‖² = ∑ⱼ (Rⱼ · a)²`
has mean `k σ²` and concentrates:

* `card_upper_le` : `#{R : Q ≥ (1+ε) k σ²} ≤ 2^{nk} e^{-k ε²/32}` (for `0 < ε ≤ 4`);
* `card_lower_le` : `#{R : Q ≤ (1-ε) k σ²} ≤ 2^{nk} e^{-k ε²/6}`.

Both follow from the exponential moment bounds of `RademacherMGF`, the product structure
`∑_R e^{λ Q} = (∑ₓ e^{λ S²})^k` and Markov's inequality (Chernoff's method).

* `johnson_lindenstrauss` : for `N` points in `ℝⁿ`, `0 < ε ≤ 4`, and `k` with
  `2 N² e^{-k ε²/32} < 1`, some sign matrix satisfies
  `(1-ε)‖pᵢ - pⱼ‖² ≤ ‖R pᵢ - R pⱼ‖² / k ≤ (1+ε)‖pᵢ - pⱼ‖²` for all `i, j`.
* `johnson_lindenstrauss_log` : the same under `32 log (2N²) < k ε²`, i.e. `k = O(log N / ε²)`.

## References

* W. B. Johnson and J. Lindenstrauss, *Extensions of Lipschitz mappings into a Hilbert space*,
  Contemp. Math. 26 (1984).
* D. Achlioptas, *Database-friendly random projections*, J. Comput. Syst. Sci. 66 (2003).
-/

open Finset Real

namespace JohnsonLindenstrauss

open Khintchine

variable {n k : ℕ}

/-- `Q(R) = ‖R a‖² = ∑ⱼ (Rⱼ · a)²`. -/
noncomputable def Q (a : Fin n → ℝ) (R : Fin k → Fin n → Bool) : ℝ := ∑ j, S a (R j) ^ 2

lemma card_matrices : (Fintype.card (Fin k → Fin n → Bool) : ℝ) = 2 ^ (n * k) := by
  simp [pow_mul]

/-- The product structure: `∑_R e^{λ Q(R)} = (∑ₓ e^{λ S(x)²})^k`. -/
lemma sum_exp_Q (a : Fin n → ℝ) (c : ℝ) :
    ∑ R : Fin k → Fin n → Bool, exp (c * Q a R) = (∑ x, exp (c * S a x ^ 2)) ^ k := by
  simp only [Q, mul_sum, exp_sum]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun x => exp (c * S a x ^ 2)), prod_const,
    card_univ, Fintype.card_fin]

/-- Markov's inequality for counting: `#{R : c ≤ g R} e^{c} ≤ ∑_R e^{g R}`. -/
lemma card_le_mul_exp {α : Type*} [Fintype α] (g : α → ℝ) (c : ℝ) :
    (#{R | c ≤ g R} : ℝ) * exp c ≤ ∑ R, exp (g R) := by
  calc (#{R | c ≤ g R} : ℝ) * exp c = ∑ R ∈ univ.filter (fun R => c ≤ g R), exp c := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ R ∈ univ.filter (fun R => c ≤ g R), exp (g R) :=
        sum_le_sum fun R hR => exp_le_exp.mpr (mem_filter.mp hR).2
    _ ≤ ∑ R, exp (g R) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (exp_pos _).le

/-- **Upper tail.** -/
theorem card_upper_le (a : Fin n → ℝ) (hσ : 0 < ∑ i, a i ^ 2) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 4) :
    (#{R : Fin k → Fin n → Bool | (1 + ε) * k * ∑ i, a i ^ 2 ≤ Q a R} : ℝ) ≤
      2 ^ (n * k) * exp (-(k * ε ^ 2 / 32)) := by
  set s := ∑ i, a i ^ 2
  set t := ε / (16 * s) with ht
  have hts : t * s = ε / 16 := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by positivity
  have hM := card_le_mul_exp (fun R : Fin k → Fin n → Bool => t * Q a R)
    (t * ((1 + ε) * k * s))
  have hf : ∀ R : Fin k → Fin n → Bool,
      (t * ((1 + ε) * k * s) ≤ t * Q a R ↔ (1 + ε) * k * s ≤ Q a R) := fun R =>
    mul_le_mul_iff_of_pos_left (by positivity)
  simp only [hf] at hM
  rw [sum_exp_Q] at hM
  have hmgf := RademacherMGF.mgf_sq_le a ht0 (by rw [hts]; linarith)
  have hpow : (∑ x, exp (t * S a x ^ 2)) ^ k ≤ (2 ^ n * exp (t * s + 8 * (t * s) ^ 2)) ^ k :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) hmgf k
  rw [mul_pow, ← exp_natCast_mul, ← pow_mul, hts] at hpow
  have hexp : 0 < exp (t * ((1 + ε) * k * s)) := exp_pos _
  rw [← le_div_iff₀ hexp] at hM
  refine hM.trans ?_
  rw [div_le_iff₀ hexp, mul_assoc, ← exp_add]
  refine (hpow).trans (le_of_eq ?_)
  congr 2
  have : t * ((1 + ε) * k * s) = (1 + ε) * k * (t * s) := by ring
  rw [this, hts]; ring

/-- **Lower tail.** -/
theorem card_lower_le (a : Fin n → ℝ) (hσ : 0 < ∑ i, a i ^ 2) {ε : ℝ} (hε : 0 < ε) :
    (#{R : Fin k → Fin n → Bool | Q a R ≤ (1 - ε) * k * ∑ i, a i ^ 2} : ℝ) ≤
      2 ^ (n * k) * exp (-(k * ε ^ 2 / 6)) := by
  set s := ∑ i, a i ^ 2
  set t := ε / (3 * s) with ht
  have hts : t * s = ε / 3 := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by positivity
  have hM := card_le_mul_exp (fun R : Fin k → Fin n → Bool => -t * Q a R)
    (-t * ((1 - ε) * k * s))
  have hf : ∀ R : Fin k → Fin n → Bool,
      (-t * ((1 - ε) * k * s) ≤ -t * Q a R ↔ Q a R ≤ (1 - ε) * k * s) := fun R => by
    rw [neg_mul, neg_mul, neg_le_neg_iff]; exact mul_le_mul_iff_of_pos_left (by positivity)
  simp only [hf] at hM
  rw [sum_exp_Q] at hM
  have hmgf := RademacherMGF.mgf_neg_sq_le a ht0
  have hmgf' : ∑ x, exp (-t * S a x ^ 2) ≤ 2 ^ n * exp (-(t * s) + 3 / 2 * (t * s) ^ 2) := by
    simpa only [neg_mul] using hmgf
  have hpow : (∑ x, exp (-t * S a x ^ 2)) ^ k ≤
      (2 ^ n * exp (-(t * s) + 3 / 2 * (t * s) ^ 2)) ^ k :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) hmgf' k
  rw [mul_pow, ← exp_natCast_mul, ← pow_mul, hts] at hpow
  have hexp : 0 < exp (-t * ((1 - ε) * k * s)) := exp_pos _
  rw [← le_div_iff₀ hexp] at hM
  refine hM.trans ?_
  rw [div_le_iff₀ hexp, mul_assoc, ← exp_add]
  refine (hpow).trans (le_of_eq ?_)
  congr 2
  have : -t * ((1 - ε) * k * s) = -((1 - ε) * k * (t * s)) := by ring
  rw [this, hts]; ring

lemma S_sub (a b : Fin n → ℝ) (x : Fin n → Bool) : S (a - b) x = S a x - S b x := by
  simp only [S, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma Q_eq_zero_of (a : Fin n → ℝ) (h : ∑ i, a i ^ 2 = 0) (R : Fin k → Fin n → Bool) :
    Q a R = 0 := by
  have ha : ∀ i, a i = 0 := fun i => by
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i)).mp h i (mem_univ i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  simp [Q, S, ha]

/-- The number of sign matrices that distort `‖a‖²` by more than a factor `1 ± ε`. -/
theorem card_bad_le (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 4) :
    (#{R : Fin k → Fin n → Bool | Q a R < (1 - ε) * k * ∑ i, a i ^ 2 ∨
        (1 + ε) * k * ∑ i, a i ^ 2 < Q a R} : ℝ) ≤
      2 * 2 ^ (n * k) * exp (-(k * ε ^ 2 / 32)) := by
  rcases (sum_nonneg fun i _ => sq_nonneg (a i) : 0 ≤ ∑ i, a i ^ 2).eq_or_lt with h0 | hσ
  · have : (univ.filter fun R : Fin k → Fin n → Bool => Q a R < (1 - ε) * k * ∑ i, a i ^ 2 ∨
        (1 + ε) * k * ∑ i, a i ^ 2 < Q a R) = ∅ := by
      refine filter_eq_empty_iff.mpr fun R _ => ?_
      rw [Q_eq_zero_of a h0.symm R, ← h0]; simp
    rw [this, card_empty, Nat.cast_zero]; positivity
  · have hsub : (univ.filter fun R : Fin k → Fin n → Bool => Q a R < (1 - ε) * k * ∑ i, a i ^ 2 ∨
        (1 + ε) * k * ∑ i, a i ^ 2 < Q a R) ⊆
        (univ.filter fun R => Q a R ≤ (1 - ε) * k * ∑ i, a i ^ 2) ∪
          (univ.filter fun R => (1 + ε) * k * ∑ i, a i ^ 2 ≤ Q a R) := by
      intro R hR
      simp only [mem_filter, mem_univ, true_and, mem_union] at hR ⊢
      rcases hR with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    have h1 := card_lower_le (k := k) a hσ hε
    have h2 := card_upper_le (k := k) a hσ hε hε4
    have h3 : exp (-(k * ε ^ 2 / 6)) ≤ exp (-(k * ε ^ 2 / 32)) := by
      apply exp_le_exp.mpr
      have : 0 ≤ (k : ℝ) * ε ^ 2 := by positivity
      linarith
    calc _ ≤ (#((univ.filter fun R => Q a R ≤ (1 - ε) * k * ∑ i, a i ^ 2) ∪
          (univ.filter fun R => (1 + ε) * k * ∑ i, a i ^ 2 ≤ Q a R)) : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ (#(univ.filter fun R => Q a R ≤ (1 - ε) * k * ∑ i, a i ^ 2) : ℝ) +
          #(univ.filter fun R => (1 + ε) * k * ∑ i, a i ^ 2 ≤ Q a R) := by
          exact_mod_cast card_union_le _ _
      _ ≤ 2 ^ (n * k) * exp (-(k * ε ^ 2 / 6)) + 2 ^ (n * k) * exp (-(k * ε ^ 2 / 32)) := by
          linarith
      _ ≤ _ := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (n * k)]

/-- **The Johnson–Lindenstrauss lemma** (random sign matrices). -/
theorem johnson_lindenstrauss {N : ℕ} (p : Fin N → Fin n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 4) (hk : 2 * (N : ℝ) ^ 2 * exp (-(k * ε ^ 2 / 32)) < 1) :
    ∃ R : Fin k → Fin n → Bool, ∀ i j,
      (1 - ε) * k * ∑ m, (p i m - p j m) ^ 2 ≤ ∑ l, (S (p i) (R l) - S (p j) (R l)) ^ 2 ∧
      ∑ l, (S (p i) (R l) - S (p j) (R l)) ^ 2 ≤ (1 + ε) * k * ∑ m, (p i m - p j m) ^ 2 := by
  classical
  have hQ : ∀ i j (R : Fin k → Fin n → Bool),
      ∑ l, (S (p i) (R l) - S (p j) (R l)) ^ 2 = Q (p i - p j) R := fun i j R => by
    simp only [Q, S_sub]
  set bad : Fin N × Fin N → Finset (Fin k → Fin n → Bool) := fun ij =>
    univ.filter fun R => Q (p ij.1 - p ij.2) R < (1 - ε) * k * ∑ m, (p ij.1 - p ij.2) m ^ 2 ∨
      (1 + ε) * k * ∑ m, (p ij.1 - p ij.2) m ^ 2 < Q (p ij.1 - p ij.2) R
  have hcard : (#((univ : Finset (Fin N × Fin N)).biUnion bad) : ℝ) <
      Fintype.card (Fin k → Fin n → Bool) := by
    rw [card_matrices]
    calc (#((univ : Finset (Fin N × Fin N)).biUnion bad) : ℝ)
        ≤ ∑ ij : Fin N × Fin N, (#(bad ij) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ij : Fin N × Fin N, 2 * 2 ^ (n * k) * exp (-(k * ε ^ 2 / 32)) :=
          sum_le_sum fun ij _ => card_bad_le (p ij.1 - p ij.2) hε hε4
      _ = 2 ^ (n * k) * (2 * (N : ℝ) ^ 2 * exp (-(k * ε ^ 2 / 32))) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ < 2 ^ (n * k) * 1 := by gcongr
      _ = 2 ^ (n * k) := mul_one _
  obtain ⟨R, -, hR⟩ := exists_mem_notMem_of_card_lt_card
    (s := (univ : Finset (Fin N × Fin N)).biUnion bad) (t := univ) (by
    rw [card_univ]; exact_mod_cast hcard)
  refine ⟨R, fun i j => ?_⟩
  have : R ∉ bad (i, j) := fun h => hR (mem_biUnion.mpr ⟨(i, j), mem_univ _, h⟩)
  simp only [bad, mem_filter, mem_univ, true_and, not_or, not_lt, Pi.sub_apply] at this
  rw [hQ]
  exact ⟨this.1, this.2⟩

/-- **Johnson–Lindenstrauss with `k = O(log N / ε²)`.** -/
theorem johnson_lindenstrauss_log {N : ℕ} (hN : 1 ≤ N) (p : Fin N → Fin n → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 4) (hk : 32 * log (2 * N ^ 2) < k * ε ^ 2) :
    ∃ R : Fin k → Fin n → Bool, ∀ i j,
      (1 - ε) * k * ∑ m, (p i m - p j m) ^ 2 ≤ ∑ l, (S (p i) (R l) - S (p j) (R l)) ^ 2 ∧
      ∑ l, (S (p i) (R l) - S (p j) (R l)) ^ 2 ≤ (1 + ε) * k * ∑ m, (p i m - p j m) ^ 2 := by
  refine johnson_lindenstrauss p hε hε4 ?_
  have hpos : (0 : ℝ) < 2 * N ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have : exp (-(k * ε ^ 2 / 32)) < exp (-log (2 * N ^ 2)) :=
    exp_lt_exp.mpr (by linarith)
  rw [exp_neg (log _), exp_log hpos] at this
  calc 2 * (N : ℝ) ^ 2 * exp (-(k * ε ^ 2 / 32)) < 2 * (N : ℝ) ^ 2 * (2 * (N : ℝ) ^ 2)⁻¹ := by
        gcongr
    _ = 1 := mul_inv_cancel₀ hpos.ne'

end JohnsonLindenstrauss

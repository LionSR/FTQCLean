/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Bounds

/-!
# The Varshamov form of the Gilbert–Varshamov bound

A parity-check matrix with `n - k` rows whose columns are such that every `d - 1` of them are
linearly independent checks a linear code of length `n`, dimension at least `k` and distance at
least `d`. Such a matrix is built column by column: the next column only has to avoid the
combinations of at most `d - 2` of the previous columns, and there are at most
`Vol_q(n - 1, d - 2)` of these. So a linear `[n, k, ≥ d]` code exists as soon as
`Vol_q(n - 1, d - 2) < q ^ (n - k)`.

This complements `LinearCode.gilbert_varshamov` (the random-generator form, with
`Vol_q(n, d - 1)`), which is weaker by a factor of roughly `n / d`.

Source: R. Trivedi, NAT7038 *High-rate codes*, notes "Recap of Quantum Error Correction",
Section 3, Lemma 3.2, the Gilbert–Varshamov half (equation (3.2)) and its proof
(equations (3.4) and (3.5)); stated there for binary codes.

## Main statements

* `LinearCode.exists_cols_varshamov`: the column-by-column construction.
* `LinearCode.varshamov`: if `Vol_q(n - 1, d - 2) < q ^ (n - k)` and `k ≤ n`, there is a linear
  code of length `n`, dimension `k` and distance at least `d`.
* `LinearCode.varshamov_clog`: the rate form, with `k = n - ⌈log_q (Vol_q(n - 1, d - 2) + 1)⌉`.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The volume of a Hamming ball grows with the length (used in Trivedi, NAT7038 Recap, proof
of Lemma 3.2, equation (3.5)). -/
theorem hammingBallCard_mono_length (q : ℕ) {m n : ℕ} (h : m ≤ n) (t : ℕ) :
    hammingBallCard q m t ≤ hammingBallCard q n t :=
  sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (Nat.choose_le_choose j h)

/-- **Column-by-column construction** (Trivedi, NAT7038 Recap, proof of Lemma 3.2,
equations (3.4) and (3.5)): if `Vol_q(n - 1, d - 2) < q ^ m`, then for every `j ≤ n` there
are `j` vectors of length `m` such that no nonzero combination of fewer than `d` of them
vanishes. -/
theorem exists_cols_varshamov {m n d : ℕ}
    (h : hammingBallCard (Fintype.card K) (n - 1) (d - 2) < Fintype.card K ^ m) :
    ∀ j ≤ n, ∃ c : Fin j → Fin m → K, ∀ e : Fin j → K, e ≠ 0 → hammingNorm e < d →
      ∑ i, e i • c i ≠ 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun e he ↦ absurd (Subsingleton.elim e 0) he⟩
  | succ j ih =>
    intro hj
    obtain ⟨c, hc⟩ := ih (by omega)
    -- the combinations of at most `d - 2` of the columns `c`
    obtain ⟨bad, hbad⟩ : ∃ bad : Finset (Fin m → K),
        bad = (univ.filter fun e : Fin j → K ↦ hammingNorm e ≤ d - 2).image
          fun e ↦ ∑ i, e i • c i := ⟨_, rfl⟩
    have hcard : #bad < #(univ : Finset (Fin m → K)) := by
      have h1 : #(univ.filter fun e : Fin j → K ↦ hammingNorm e ≤ d - 2) =
          hammingBallCard (Fintype.card K) j (d - 2) := by
        have := card_hammingDist_le (0 : Fin j → K) (d - 2)
        simpa [hammingDist_zero_left] using this
      calc #bad ≤ #(univ.filter fun e : Fin j → K ↦ hammingNorm e ≤ d - 2) := by
            rw [hbad]; exact card_image_le
        _ = hammingBallCard (Fintype.card K) j (d - 2) := h1
        _ ≤ hammingBallCard (Fintype.card K) (n - 1) (d - 2) :=
            hammingBallCard_mono_length _ (by omega) _
        _ < Fintype.card K ^ m := h
        _ = #(univ : Finset (Fin m → K)) := by simp
    obtain ⟨c₀, -, hc₀⟩ := exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Fin.cons c₀ c, fun e he hed hsum ↦ ?_⟩
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    have hw := hammingNorm_fin_succ e
    by_cases ha : e 0 = 0
    · -- the new column does not occur
      rw [ha, zero_smul, zero_add] at hsum
      refine hc (fun i ↦ e i.succ) (fun h0 ↦ he ?_) (by rw [ha] at hw; simp at hw; omega) hsum
      funext i
      refine Fin.cases ha (fun i ↦ ?_) i
      exact congrFun h0 i
    · -- the new column is a combination of fewer than `d - 1` old columns
      apply hc₀
      rw [hbad, mem_image]
      refine ⟨fun i ↦ -(e 0)⁻¹ * e i.succ, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have : hammingNorm (fun i : Fin j ↦ -(e 0)⁻¹ * e i.succ) =
            hammingNorm fun i : Fin j ↦ e i.succ := by
          simp only [hammingNorm, ne_eq, mul_eq_zero, neg_eq_zero, inv_eq_zero, ha, false_or]
        simp only [ha, ite_false] at hw
        omega
      · have : c₀ = -(e 0)⁻¹ • ∑ i : Fin j, e i.succ • c i := by
          have h2 : e 0 • c₀ = -∑ i : Fin j, e i.succ • c i := eq_neg_of_add_eq_zero_left hsum
          rw [neg_smul, ← smul_neg, ← h2, smul_smul, inv_mul_cancel₀ ha, one_smul]
        rw [this, smul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]

variable (K) in
/-- **Gilbert–Varshamov bound, Varshamov form** (Trivedi, NAT7038 Recap, Lemma 3.2, equation
(3.2) with its proof, equation (3.5); stated there for `q = 2`): if `k ≤ n` and
`Vol_q(n - 1, d - 2) < q ^ (n - k)`, there is a linear code of length `n`, dimension `k` and
distance at least `d`.

**Local fix (rate form of (3.2)):** the notes print the conclusion as the existence of a code
with `k / n > 1 - (log₂ Vol(d - 2, n - 1) - 1) / n`. Read literally this fails: for `n = d = 3`
it would give a binary `[3, 3, 3]` code. What the proof shows is that every `k` with
`Vol(d - 2, n - 1) < 2 ^ (n - k)` is attained, which is the statement here; its rate form,
`k ≥ n - 1 - log₂ Vol(d - 2, n - 1)`, is `LinearCode.varshamov_clog`. Recorded in
`docs/paper-gaps/trivedi_varshamov_form.tex`. -/
theorem varshamov (ι : Type*) [Fintype ι] {k d : ℕ} (hk : k ≤ Fintype.card ι)
    (h : hammingBallCard (Fintype.card K) (Fintype.card ι - 1) (d - 2) <
      Fintype.card K ^ (Fintype.card ι - k)) :
    ∃ C : LinearCode K ι, finrank K C = k ∧
      (d : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K)) := by
  classical
  set n := Fintype.card ι
  obtain ⟨c, hc⟩ := exists_cols_varshamov h n le_rfl
  let eqv := Fintype.equivFin ι
  let H : Matrix (Fin (n - k)) ι K := Matrix.of fun r i ↦ c (eqv i) r
  have hHx : ∀ x : ι → K, H *ᵥ x = ∑ j, (x ∘ eqv.symm) j • c j := by
    intro x
    ext r
    simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply]
    rw [← eqv.sum_comp]
    simp [mul_comm]
  have hdist : (d : ℕ∞) ≤ ClassicalCode.minDist (ofCheck H : Set (ι → K)) := by
    rw [natCast_le_minDist_ofCheck_iff]
    intro x hx0 hxd
    rw [hHx]
    refine hc _ (fun h0 ↦ hx0 ?_) (by rwa [hammingNorm_comp_equiv])
    funext i
    simpa using congrFun h0 (eqv i)
  have hdim : k ≤ finrank K (ofCheck H) := by
    have h1 := finrank_ofCheck_add_rank H
    have h2 := Matrix.rank_le_card_height H
    rw [Fintype.card_fin] at h2
    omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hdim
  refine ⟨Submodule.span K (Set.range ((ofCheck H).subtype ∘ f)), ?_, ?_⟩
  · rw [finrank_span_eq_card (hf.map' _ (Submodule.ker_subtype _)), Fintype.card_fin]
  · refine hdist.trans (ClassicalCode.minDist_anti ?_)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (f i).property

variable (K) in
/-- **Gilbert–Varshamov bound, rate form** (Trivedi, NAT7038 Recap, Lemma 3.2, equation (3.2),
corrected as in `LinearCode.varshamov`): with `m = ⌈log_q (Vol_q(n - 1, d - 2) + 1)⌉`, the
least `m` with `Vol_q(n - 1, d - 2) < q ^ m`, there is a linear code of length `n`, distance at
least `d` and dimension `n - m`; and `q ^ (m - 1) ≤ Vol_q(n - 1, d - 2)`, so the dimension is at
least `n - 1 - log_q Vol_q(n - 1, d - 2)`. -/
theorem varshamov_clog (ι : Type*) [Fintype ι] (d : ℕ) :
    ∃ C : LinearCode K ι,
      finrank K C = Fintype.card ι - Nat.clog (Fintype.card K)
        (hammingBallCard (Fintype.card K) (Fintype.card ι - 1) (d - 2) + 1) ∧
      (d : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K)) ∧
      Fintype.card K ^ (Nat.clog (Fintype.card K)
        (hammingBallCard (Fintype.card K) (Fintype.card ι - 1) (d - 2) + 1) - 1) ≤
        hammingBallCard (Fintype.card K) (Fintype.card ι - 1) (d - 2) := by
  set q := Fintype.card K
  set n := Fintype.card ι
  set V := hammingBallCard q (n - 1) (d - 2)
  set m := Nat.clog q (V + 1)
  have hq : 1 < q := Fintype.one_lt_card
  have hV : V < q ^ m := Nat.le_pow_clog hq (V + 1)
  have hV1 : 1 < V + 1 := Nat.succ_lt_succ (hammingBallCard_pos _ _ _)
  have hpred : q ^ (m - 1) ≤ V := Nat.lt_succ_iff.1 (Nat.pow_pred_clog_lt_self q hV1)
  by_cases hmn : m ≤ n
  · obtain ⟨C, hC, hCd⟩ := varshamov K ι (k := n - m) (d := d) (Nat.sub_le n m)
      (by rwa [Nat.sub_sub_self hmn])
    exact ⟨C, hC, hCd, hpred⟩
  · refine ⟨⊥, by rw [finrank_bot]; omega, by rw [minDist_bot]; exact le_top, hpred⟩

end LinearCode

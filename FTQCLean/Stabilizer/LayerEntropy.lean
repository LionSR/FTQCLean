/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BitEntropy
import FTQCLean.Stabilizer.CheckEntropy

/-!
# An entropy barrier at every redundancy

Use distinct syndromes on free sites, then charge the loss caused
by discarding the other sites at the tangent price of an extra bit.
The inequality applies to actual measured weights. At high rate
it retains a quadratic penalty for unbalanced rows.
-/

open Finset Real

namespace Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : κ → Symp ι F2}

/-- Each check contributes exactly two set bits on each of its
sites across the three one-qubit errors. -/
theorem Separate.frequency_eq (h : Separate g) (j : κ) :
    F2.frequency (syndromes g) j =
      2 * (Symp.weight (g j) : ℝ) / (3 * Fintype.card ι + 1) := by
  let T := syndromes g
  have hv (x : κ → F2) : F2.realSign (x j) = 1 - 2 * (if x j ≠ 0 then 1 else 0 : ℝ) := by
    rcases F2.eq_zero_or_eq_one (x j) with hx | hx <;> norm_num [hx, F2.realSign, F2, ZMod.val_one]
  have hi := h.sign_sum j
  rw [sum_congr rfl fun x _ => hv x, sum_sub_distrib, ← mul_sum, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at hi
  rw [F2.frequency, h.card, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  congr 1
  linarith

end Symp.Checks

namespace StabCode

open Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι} {M : κ → Pauli ι}
  {p c : ℝ} {r k : ℕ}

/-- Marginal cost of one extra set bit. -/
noncomputable def bitPrice (p : ℝ) := log (1 - p) - log p

theorem bitPrice_pos (hp : 0 < p) (hp' : p < 1 / 2) : 0 < bitPrice p :=
  sub_pos.mpr (log_lt_log hp (by linarith))

private theorem charge {q x : ℝ} (hp : 0 < p)
    (hc : 0 ≤ c) (hc' : c ≤ 2) (hx : q ≤ x) (hh : 2 * c * x ≤ bitPrice p) :
    c * (x - p) ^ 2 ≤ 2 * (q - p) ^ 2 + (x - q) * bitPrice p := by
  have ha : c * (x + q - 2 * p) ≤ bitPrice p := by
    linarith [mul_le_mul_of_nonneg_left (show x + q - 2 * p ≤ 2 * x by linarith) hc]
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_right hc' (sq_nonneg (q - p))]

/-- **Entropy plus imbalance on the measured rows.** The coefficient
`c` can be zero with no rate condition. If `2n ≤ 3k+1`, it can be
`min 2 (bitPrice p / 2)` by the trivial weight bound. -/
theorem IsGeneratedBy.layer_stability (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hp : 0 < p) (hp' : p < 1 / 2) (hc : 0 ≤ c) (hc' : c ≤ 2)
    (hw : ∀ j, 2 * c * (2 * (M j).weight / (3 * (S.numLogical : ℝ) + 1)) ≤ bitPrice p) :
    let N := 3 * (S.numLogical : ℝ) + 1
    let m : ℝ := Fintype.card κ
    log N + c * ∑ j, (2 * (M j).weight / N - p) ^ 2 ≤
      m * binEntropy p + (2 * (∑ j, (M j).weight : ℕ) / N - m * p) * bitPrice p := by
  obtain ⟨g, hg, h⟩ := hM.exists_restricted_checks hd
  have hs := separate_iff.mpr h
  let N := 3 * (S.numLogical : ℝ) + 1
  let T := syndromes g
  let x (j : κ) : ℝ := 2 * (M j).weight / N
  have ht : T.Nonempty := ⟨0, zero_mem_syndromes g⟩
  have hh (j : κ) :
      binEntropy (F2.frequency T j) + c * (x j - p) ^ 2 ≤
        binEntropy p + (x j - p) * bitPrice p := by
    have hq := F2.frequency_mem T j
    have hf := BernoulliShift.entropy_tangent hp (by linarith) hq.1 hq.2
    have hx : F2.frequency T j ≤ x j := by
      unfold T x N
      rw [hs.frequency_eq, Fintype.card_fin]
      gcongr
      exact hg j
    change _ ≤ binEntropy p + (F2.frequency T j - p) * bitPrice p at hf
    linarith [charge hp hc hc' hx (hw j)]
  have hl := sum_le_sum (s := univ) fun j _ => hh j
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, ← sum_mul, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at hl
  have hb := F2.log_card_le_sum_entropy ht
  have he : (#T : ℝ) = N := by simp [T, N, hs.card]
  rw [he] at hb
  have ha : (∑ j, x j) = 2 * (∑ j, (M j).weight : ℕ) / N := by
    simp only [x, div_eq_mul_inv, ← sum_mul, ← mul_sum, Nat.cast_sum]
  rw [ha] at hl
  exact (add_le_add_left hb _).trans hl

/-- **Tangent converse for every generating list.** The number of
rows charged here is the rank, even for a redundant measurement.
Purity is not required. -/
theorem IsGeneratedBy.layer_entropy (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hp : 0 < p) (hp' : p < 1 / 2) :
    let N := 3 * (S.numLogical : ℝ) + 1
    log N ≤ S.rank * binEntropy p +
      (2 * (∑ j, (M j).weight : ℕ) / N - S.rank * p) * bitPrice p := by
  obtain ⟨e, he, hw⟩ := hM.exists_basis_embedding
  have hp₀ := bitPrice_pos hp hp'
  have hh := he.isGeneratedBy.layer_stability hd hp hp' (c := 0) le_rfl (by norm_num)
    (by intro j; simpa only [mul_zero, zero_mul] using hp₀.le)
  simp only [zero_mul, add_zero, Fintype.card_fin, Function.comp_apply] at hh
  refine hh.trans ?_
  gcongr

/-- A finite inverse-entropy test. A budget of `r` checks at
payload at least `k` forces at least `(3k+1)rp/2` incidences once
the entropy of the proposed layer is too small. -/
theorem IsGeneratedBy.layer_lower (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hr : S.rank ≤ r) (hk : k ≤ S.numLogical) (hp : 0 < p) (hp' : p < 1 / 2)
    (hl : r * binEntropy p ≤ log (3 * (k : ℝ) + 1)) :
    (3 * (k : ℝ) + 1) * (r : ℝ) * p ≤ 2 * (∑ j, (M j).weight : ℕ) := by
  let N := 3 * (S.numLogical : ℝ) + 1
  let W : ℝ := (∑ j, (M j).weight : ℕ)
  have he : log N ≤ S.rank * binEntropy p + (2 * W / N - S.rank * p) * bitPrice p :=
    hM.layer_entropy hd hp hp'
  have hi : 0 ≤ binEntropy p - p * bitPrice p := by
    have hh := log_nonpos (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1)
    simp only [binEntropy, bitPrice, log_inv]
    linarith
  have hb : (3 * (k : ℝ) + 1) ≤ N := by unfold N; gcongr
  have ht := hl.trans (log_le_log (by positivity) hb)
  have hr' : (S.rank : ℝ) ≤ r := by exact_mod_cast hr
  have hh : 0 ≤ (2 * W / N - r * p) * bitPrice p := by
    linarith [mul_le_mul_of_nonneg_right hr' hi]
  have h₀ : (r : ℝ) * p ≤ 2 * W / N :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (bitPrice_pos hp hp'))
  have hn : 0 < N := by unfold N; positivity
  rw [le_div_iff₀ hn] at h₀
  linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (r : ℝ) * p)]

end StabCode

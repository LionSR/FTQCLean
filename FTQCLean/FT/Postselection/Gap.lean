/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.MinCostDecoder
import FTQCLean.FT.Noise.LocalStochastic

/-!
# The gap of a minimum-cost decoder

A minimum-cost decoder of a detector error model returns the cheapest correction of the measured
syndrome. The **gap** of the syndrome is the difference between the cost of the cheapest correction
in another logical class and the cost of the cheapest correction. For matching decoders it is the
*complementary gap* (Gidney–Newman–Brooks–Jones, arXiv:2312.04522). Postselection rejects the
syndromes with a small gap.

## Main definitions

* `DistProblem.SmallGap c γ σ`: the gap of the syndrome `σ` for the costs `c` is at most `γ`.

## Main statements

* `DistProblem.IsBiased.cost_le_two_mul`: if a correction `n` cannot be improved by more than `δ`
  along the closed set `s` of the residual error, then `s` costs at most twice its faulty part plus
  `δ`.
* `DistProblem.isBiased_of_fail`: if the syndrome is accepted and the decoder fails, this holds
  for `n` the correction of the decoder, `δ = -γ` and all logical `s`.
* `DistProblem.exists_isBiased_of_smallGap`: if the syndrome is rejected, it holds for some
  correction `n` in the wrong class and `δ = γ`.
* `DistProblem.lt_two_mul_card_of_accepted_fail`, `DistProblem.accepted_fail_of_subset`: for equal
  costs and distance `d`, the least number of faults that are accepted with gap more than `γ` and
  still make the decoder fail is exactly `⌊(d + γ) / 2⌋ + 1`, for `γ < d`.
* `DistProblem.le_two_mul_card_of_smallGap`: a rejected set has at least `(d - γ) / 2` faults.
-/

open Finset Matrix

namespace DistProblem

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]

/-- **The gap of the syndrome `σ` is at most `γ`**: for some cheapest correction `m` there is a
correction in another logical class whose cost is at most `γ` larger. -/
def SmallGap (P : DistProblem Con Obs ι) (c : ι → ℝ) (γ : ℝ) (σ : Con → F2) : Prop :=
  ∃ m n : ι → F2, P.H *ᵥ m = σ ∧ (∀ e, P.H *ᵥ e = σ → F2.cost c m ≤ F2.cost c e) ∧
    P.H *ᵥ n = σ ∧ P.L *ᵥ n ≠ P.L *ᵥ m ∧ F2.cost c n ≤ F2.cost c m + γ

variable {P : DistProblem Con Obs ι} {c : ι → ℝ} {γ δ : ℝ}

variable (P c δ) in
/-- The correction `n` of the error `f` is wrong and cannot be improved by more than `δ` by adding a
logical operator. -/
structure IsBiased (f n : ι → F2) : Prop where
  /-- The correction has the right syndrome. -/
  syndrome : P.H *ᵥ n = P.H *ᵥ f
  /-- The correction is in the wrong class. -/
  wrong : P.L *ᵥ (f + n) ≠ 0
  /-- Adding a logical operator lowers the cost by at most `δ`. -/
  cost_le : ∀ s, P.H *ᵥ s = 0 → P.L *ᵥ s ≠ 0 → F2.cost c n ≤ F2.cost c (n + s) + δ

/-- **The cost of a logical part of the residual error** is at most twice the cost of its faults,
plus `δ`. -/
theorem IsBiased.cost_le_two_mul [DecidableEq ι] {f n : ι → F2} (h : P.IsBiased c δ f n)
    {s : Finset ι} (hs : ∀ i ∈ s, f i + n i ≠ 0) (hH : P.H *ᵥ F2.indicator s = 0)
    (hL : P.L *ᵥ F2.indicator s ≠ 0) :
    ∑ i ∈ s, c i ≤ 2 * ∑ i ∈ s with f i ≠ 0, c i + δ := by
  have hle := h.cost_le _ hH hL
  have hpt : ∀ i, (if (n + F2.indicator s) i = 0 then 0 else c i) =
      (if n i = 0 then 0 else c i) +
        ((if i ∈ s then (if f i ≠ 0 then 2 * c i else 0) else 0) - if i ∈ s then c i else 0) := by
    intro i
    by_cases hi : i ∈ s
    · have hne := hs i hi
      simp only [Pi.add_apply, F2.indicator_apply, hi, ite_true]
      rcases F2.eq_zero_or_eq_one (f i) with hf | hf <;>
        rcases F2.eq_zero_or_eq_one (n i) with hg | hg
      · exact absurd (by rw [hf, hg, add_zero]) hne
      · simp [hf, hg, CharTwo.add_self_eq_zero]
      · simp only [hf, hg, zero_add, one_ne_zero, ite_false, ite_true, ne_eq, not_false_eq_true]
        ring
      · exact absurd (by rw [hf, hg]; exact CharTwo.add_self_eq_zero _) hne
    · simp [F2.indicator_apply, hi]
  have hsum := sum_congr rfl fun i (_ : i ∈ univ) => hpt i
  rw [sum_add_distrib, sum_sub_distrib] at hsum
  simp only [sum_ite_mem, univ_inter] at hsum
  have h2 : ∑ i ∈ s, (if f i ≠ 0 then 2 * c i else 0) = 2 * ∑ i ∈ s with f i ≠ 0, c i := by
    rw [← sum_filter, mul_sum]
  rw [h2] at hsum
  change F2.cost c (n + F2.indicator s) = F2.cost c n + _ at hsum
  linarith

/-- **An accepted syndrome on which the decoder fails.** The correction of the decoder is cheaper by
more than `γ` than every correction in another class. -/
theorem isBiased_of_fail {dec : Decoder P} (hdec : dec.IsMinCost c) {f : ι → F2}
    (hacc : ¬ P.SmallGap c γ (P.H *ᵥ f))
    (hfail : P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) ≠ 0) :
    P.IsBiased c (-γ) f (dec.decode (P.H *ᵥ f)) where
  syndrome := hdec.1 f
  wrong := hfail
  cost_le s hs hsL := by
    by_contra h
    push Not at h
    refine hacc ⟨_, dec.decode (P.H *ᵥ f) + s, hdec.1 f, fun e he => hdec.2 f e he, ?_, ?_,
      by linarith⟩
    · rw [mulVec_add, hdec.1 f, hs, add_zero]
    · rw [mulVec_add]
      exact fun h' => hsL (add_eq_left.1 h')

/-- **A rejected syndrome.** Some correction in the wrong class costs at most `γ` more than the
cheapest correction. -/
theorem exists_isBiased_of_smallGap {f : ι → F2} (h : P.SmallGap c γ (P.H *ᵥ f)) (hγ : 0 ≤ γ) :
    ∃ n, P.IsBiased c γ f n := by
  obtain ⟨m, n, hm, hmin, hn, hne, hcost⟩ := h
  have key : ∀ x, P.H *ᵥ x = P.H *ᵥ f → P.L *ᵥ x ≠ P.L *ᵥ f →
      F2.cost c x ≤ F2.cost c m + γ → P.IsBiased c γ f x := fun x hx hxL hxc =>
    { syndrome := hx
      wrong := fun h0 => hxL (by
        rw [mulVec_add] at h0
        funext o
        have h1 := congrFun h0 o
        rcases F2.eq_zero_or_eq_one ((P.L *ᵥ f) o) with a | a <;>
          rcases F2.eq_zero_or_eq_one ((P.L *ᵥ x) o) with b | b <;>
          simp_all)
      cost_le := fun s hs _ => hxc.trans (add_le_add (hmin _ (by rw [mulVec_add, hx, hs,
        add_zero])) le_rfl) }
  by_cases hmL : P.L *ᵥ m = P.L *ᵥ f
  · exact ⟨n, key n hn (hmL ▸ hne) hcost⟩
  · exact ⟨m, key m hm hmL (by linarith)⟩

/-! ### Counting faults: the exact exponent -/

section Count

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem cost_one (f : ι → F2) : F2.cost (fun _ => 1) f = hammingNorm f := by
  unfold F2.cost hammingNorm
  rw [card_filter]
  push_cast
  exact sum_congr rfl fun i _ => by split_ifs <;> simp_all

omit [DecidableEq ι] in
/-- For equal costs the residual error `r` of a biased correction satisfies
`|r| ≤ 2 |faults| + δ`. -/
theorem IsBiased.hammingNorm_le {f n : ι → F2} (h : P.IsBiased (fun _ => 1) δ f n) {d : ℕ}
    (hd : P.DistGE d) : (d : ℝ) ≤ 2 * hammingNorm f + δ := by
  classical
  set s : Finset ι := univ.filter fun i => f i + n i ≠ 0
  have hind : F2.indicator s = f + n := by
    funext i
    rw [F2.indicator_apply]
    rcases F2.eq_zero_or_eq_one (f i + n i) with h' | h' <;> simp [s, h']
  have hH : P.H *ᵥ (f + n) = 0 := by rw [mulVec_add, h.syndrome, F2.vec_add_self]
  have h1 := h.cost_le_two_mul (s := s) (fun i hi => (mem_filter.1 hi).2) (by rw [hind, hH])
    (by rw [hind]; exact h.wrong)
  have h2 : (d : ℝ) ≤ #s := by exact_mod_cast hd _ ⟨hH, h.wrong⟩
  have h3 : (#(s.filter fun i => f i ≠ 0) : ℝ) ≤ hammingNorm f := by
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ s))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  linarith

omit [DecidableEq ι] in
/-- **An accepted failure needs more than `(d + γ) / 2` faults**: for equal costs, if the gap is
more than `γ` and the decoder fails, then `d + γ < 2 |faults|`. -/
theorem lt_two_mul_card_of_accepted_fail {d γ : ℕ} (hd : P.DistGE d) {dec : Decoder P}
    (hdec : dec.IsMinCost fun _ => 1) {f : ι → F2}
    (hacc : ¬ P.SmallGap (fun _ => 1) γ (P.H *ᵥ f))
    (hfail : P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) ≠ 0) : d + γ < 2 * hammingNorm f := by
  -- the gap is an integer, so it is at least `γ + 1`
  have hacc' : ¬ P.SmallGap (fun _ => 1) ((γ : ℝ) + 1 / 2) (P.H *ᵥ f) := by
    rintro ⟨m, n, h1, h2, h3, h4, h5⟩
    refine hacc ⟨m, n, h1, h2, h3, h4, ?_⟩
    rw [cost_one, cost_one] at h5 ⊢
    have h6 : (hammingNorm n : ℝ) < (hammingNorm m + γ + 1 : ℕ) := by push_cast; linarith
    have h7 := Nat.cast_lt.1 h6
    exact_mod_cast Nat.lt_succ_iff.1 h7
  have h1 := (isBiased_of_fail hdec hacc' hfail).hammingNorm_le hd
  have h2 : ((d + γ : ℕ) : ℝ) < (2 * hammingNorm f : ℕ) := by push_cast; linarith
  exact Nat.cast_lt.1 h2

omit [DecidableEq ι] in
/-- **A rejected syndrome needs at least `(d - γ) / 2` faults.** -/
theorem le_two_mul_card_of_smallGap {d γ : ℕ} (hd : P.DistGE d) {f : ι → F2}
    (h : P.SmallGap (fun _ => 1) γ (P.H *ᵥ f)) : d ≤ 2 * hammingNorm f + γ := by
  obtain ⟨n, hn⟩ := exists_isBiased_of_smallGap h (Nat.cast_nonneg γ)
  exact_mod_cast hn.hammingNorm_le hd

theorem hammingNorm_indicator_eq (s : Finset ι) :
    hammingNorm (F2.indicator s) = #s := by
  unfold hammingNorm
  congr 1
  ext i
  simp [F2.indicator_apply]

/-- **Optimality.** Let `ℓ` be the support of a logical operator of the least weight `d`, and `E ⊆
ℓ` a set of faults with `d + γ < 2 |E|`. The syndrome of `E` has a gap of more than `γ`, and every
minimum-weight decoder fails on it. With `lt_two_mul_card_of_accepted_fail`, the least number of
faults of an accepted failure is exactly `⌊(d + γ) / 2⌋ + 1`. -/
theorem accepted_fail_of_subset {d γ : ℕ} (hd : P.DistGE d) {ℓ E : Finset ι}
    (hℓ : P.IsLogical (F2.indicator ℓ)) (hcard : #ℓ = d) (hE : E ⊆ ℓ) (hk : d + γ < 2 * #E) :
    ¬ P.SmallGap (fun _ => 1) γ (P.H *ᵥ F2.indicator E) ∧
      ∀ dec : Decoder P, dec.IsMinCost (fun _ => 1) →
        P.L *ᵥ (F2.indicator E + dec.decode (P.H *ᵥ F2.indicator E)) ≠ 0 := by
  set n₀ : ι → F2 := F2.indicator (ℓ \ E) with hn₀
  have hsplit : F2.indicator ℓ = F2.indicator E + n₀ := by
    funext i
    by_cases h1 : i ∈ E
    · simp [hn₀, F2.indicator_apply, h1, hE h1]
    · by_cases h2 : i ∈ ℓ <;> simp [hn₀, F2.indicator_apply, h1, h2]
  have hH₀ : P.H *ᵥ n₀ = P.H *ᵥ F2.indicator E := by
    have h := hℓ.1
    rw [hsplit, mulVec_add] at h
    funext i
    have h1 := congrFun h i
    rcases F2.eq_zero_or_eq_one ((P.H *ᵥ n₀) i) with a | a <;>
      rcases F2.eq_zero_or_eq_one ((P.H *ᵥ F2.indicator E) i) with b | b <;>
      simp_all
  have hw₀ : hammingNorm n₀ + #E = d := by
    rw [hn₀, hammingNorm_indicator_eq, card_sdiff_add_card_eq_card hE, hcard]
  -- every correction in another class than `n₀` has at least `|E|` faults
  have key : ∀ e, P.H *ᵥ e = P.H *ᵥ F2.indicator E → P.L *ᵥ e ≠ P.L *ᵥ n₀ →
      #E ≤ hammingNorm e := by
    intro e he heL
    have h1 : P.IsLogical (e + n₀) := by
      refine ⟨by rw [mulVec_add, he, hH₀, F2.vec_add_self], fun h0 => heL ?_⟩
      rw [mulVec_add] at h0
      funext o
      have h1 := congrFun h0 o
      rcases F2.eq_zero_or_eq_one ((P.L *ᵥ e) o) with a | a <;>
        rcases F2.eq_zero_or_eq_one ((P.L *ᵥ n₀) o) with b | b <;>
        simp_all
    have h2 := (hd _ h1).trans (hammingNorm_add_le _ _)
    omega
  have hmin : ∀ m, P.H *ᵥ m = P.H *ᵥ F2.indicator E →
      (∀ e, P.H *ᵥ e = P.H *ᵥ F2.indicator E →
        F2.cost (fun _ => 1) m ≤ F2.cost (fun _ => 1) e) →
      P.L *ᵥ m = P.L *ᵥ n₀ ∧ hammingNorm m ≤ hammingNorm n₀ := by
    intro m hm hle
    have h1 := hle n₀ hH₀
    rw [cost_one, cost_one] at h1
    have h2 : hammingNorm m ≤ hammingNorm n₀ := by exact_mod_cast h1
    refine ⟨?_, h2⟩
    by_contra h
    have h3 := key m hm h
    omega
  constructor
  · rintro ⟨m, n, h1, h2, h3, h4, h5⟩
    obtain ⟨h6, h7⟩ := hmin m h1 h2
    have h8 := key n h3 (h6 ▸ h4)
    rw [cost_one, cost_one] at h5
    have h9 : hammingNorm n ≤ hammingNorm m + γ := by exact_mod_cast h5
    omega
  · intro dec hdec
    obtain ⟨h1, -⟩ := hmin _ (hdec.1 _) fun e he => hdec.2 _ e he
    rw [mulVec_add, h1, ← mulVec_add, ← hsplit]
    exact hℓ.2

end Count

end DistProblem

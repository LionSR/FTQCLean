/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.EventProb
import FTQCLean.FT.Postselection.ToricCode

/-!
# The exponents of postselected decoding are exact

A minimum-weight decoder for a decoding problem of distance exactly `d` with `n` locations. The run
is rejected if the gap is at most the integer `γ < d`. For independent faults of rate `p`:

* the probability that a run is accepted and fails lies between `p ^ k (1 - p) ^ (n - k)` and
  `C(n, k) p ^ k`, with `k = ⌊(d + γ) / 2⌋ + 1` (`DistProblem.accepted_fail_bounds`);
* the probability that a run is rejected lies between `p ^ j (1 - p) ^ (n - j)` and
  `C(n, j) p ^ j`, with `j = ⌈(d - γ) / 2⌉`, if `γ ≥ 1` (`DistProblem.rejected_bounds`).

So for a fixed code the two probabilities have exactly the orders `k` and `j` in `p`, for every
minimum-weight decoder. Without postselection the order is `⌈d / 2⌉`. The bounds need no threshold,
and hold for every binary decoding problem. They are not uniform in `n`: for the behaviour at a
fixed rate and growing distance see the upper bounds in `FT/Postselection/GapLDPC.lean`.

`Toric.accepted_fail_bounds` and `Toric.rejected_bounds` are the case of the toric code.
-/

open Finset Matrix

namespace DistProblem

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
  {P : DistProblem Con Obs ι} {d γ : ℕ}

/-- The probability of at least `k` faults is at most `C(n, k) p ^ k`. -/
theorem prob_card_ge_le {w : Finset ι → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (k : ℕ) :
    eventProb w (fun Φ => k ≤ #Φ) ≤ (Fintype.card ι).choose k * p ^ k := by
  refine (eventProb_le_sum hw.nonneg (univ.powersetCard k) (fun A Φ => A ⊆ Φ) (fun Φ hΦ => ?_)
    (b := fun _ => p ^ k) fun A hA => ?_).trans_eq ?_
  · obtain ⟨A, hA, hk⟩ := exists_subset_card_eq hΦ
    exact ⟨A, mem_powersetCard.2 ⟨subset_univ _, hk⟩, hA⟩
  · rw [← sum_filter_eq_eventProb]
    refine (hw.sum_superset_le A).trans_eq ?_
    rw [prod_const, (mem_powersetCard.1 hA).2]
  · rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

/-- One fault set gives a lower bound for the probability of an event. -/
theorem le_eventProb_of_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R : Finset ι → Prop}
    {E : Finset ι} (hE : R E) :
    p ^ #E * (1 - p) ^ (Fintype.card ι - #E) ≤ eventProb (faultWeight fun _ => p) R := by
  classical
  rw [← sum_filter_eq_eventProb]
  refine le_trans (le_of_eq ?_) (single_le_sum
    (fun Φ _ => faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ) (mem_filter.2 ⟨mem_univ E, hE⟩))
  simp [faultWeight, card_compl]

/-- A problem of distance exactly `d` has a logical operator of weight `d`. -/
theorem exists_logical_card_eq (hd : P.DistGE d) (hd' : ¬ P.DistGE (d + 1)) :
    ∃ ℓ : Finset ι, P.IsLogical (F2.indicator ℓ) ∧ #ℓ = d := by
  unfold DistGE at hd'
  push Not at hd'
  obtain ⟨x, hx, hlt⟩ := hd'
  refine ⟨F2.support x, by rwa [F2.indicator_support], ?_⟩
  have h1 := hd x hx
  have h2 : #(F2.support x) = hammingNorm x := by
    rw [← hammingNorm_indicator_eq, F2.indicator_support]
  omega

theorem eq_of_add_eq_zero_F2 {κ : Type*} {a b : κ → F2} (h : a + b = 0) : a = b := by
  rw [← add_zero a, ← F2.vec_add_self b, ← add_assoc, h, zero_add]

/-- **A half-filled logical operator is rejected.** Let `ℓ` be the support of a logical operator of
the least weight `d`, and `E ⊆ ℓ` a set of faults with `d - γ ≤ 2 |E| ≤ d`. The gap of the syndrome
of `E` is at most `γ`. With `le_two_mul_card_of_smallGap`, the least number of faults of a rejected
run is exactly `⌈(d - γ) / 2⌉`. -/
theorem smallGap_of_subset (hd : P.DistGE d) {ℓ E : Finset ι}
    (hℓ : P.IsLogical (F2.indicator ℓ)) (hcard : #ℓ = d) (hE : E ⊆ ℓ) (h1 : 2 * #E ≤ d)
    (h2 : d ≤ 2 * #E + γ) : P.SmallGap (fun _ => 1) γ (P.H *ᵥ F2.indicator E) := by
  classical
  set e : ι → F2 := F2.indicator E
  set n : ι → F2 := F2.indicator (ℓ \ E)
  have hsplit : F2.indicator ℓ = e + n := by
    funext i
    by_cases h1 : i ∈ E
    · simp [e, n, F2.indicator_apply, h1, hE h1]
    · by_cases h2 : i ∈ ℓ <;> simp [e, n, F2.indicator_apply, h1, h2]
  have hH : P.H *ᵥ n = P.H *ᵥ e := by
    have h := hℓ.1
    rw [hsplit, mulVec_add] at h
    exact (eq_of_add_eq_zero_F2 h).symm
  have hL : P.L *ᵥ n ≠ P.L *ᵥ e := by
    intro h
    refine hℓ.2 ?_
    rw [hsplit, mulVec_add, h, F2.vec_add_self]
  have hne : hammingNorm e = #E := hammingNorm_indicator_eq E
  have hnn : hammingNorm n + #E = d := by
    rw [hammingNorm_indicator_eq, card_sdiff_add_card_eq_card hE, hcard]
  -- two corrections in different classes have total weight at least `d`
  have key : ∀ a b, P.H *ᵥ a = P.H *ᵥ e → P.H *ᵥ b = P.H *ᵥ e → P.L *ᵥ a ≠ P.L *ᵥ b →
      d ≤ hammingNorm a + hammingNorm b := by
    intro a b ha hb hab
    refine (hd (a + b) ⟨by rw [mulVec_add, ha, hb, F2.vec_add_self], fun h => hab ?_⟩).trans
      (hammingNorm_add_le _ _)
    rw [mulVec_add] at h
    exact eq_of_add_eq_zero_F2 h
  obtain ⟨m, hm, hmin⟩ : ∃ m, P.H *ᵥ m = P.H *ᵥ e ∧
      ∀ x, P.H *ᵥ x = P.H *ᵥ e → hammingNorm m ≤ hammingNorm x := by
    obtain ⟨m, hm, hmin⟩ := exists_min_image (univ.filter fun x => P.H *ᵥ x = P.H *ᵥ e)
      hammingNorm ⟨e, by simp⟩
    exact ⟨m, (mem_filter.1 hm).2, fun x hx => hmin x (by simp [hx])⟩
  have hcost : ∀ x, P.H *ᵥ x = P.H *ᵥ e → F2.cost (fun _ => (1 : ℝ)) m ≤
      F2.cost (fun _ => 1) x := by
    intro x hx
    rw [cost_one, cost_one]
    exact_mod_cast hmin x hx
  by_cases hmL : P.L *ᵥ m = P.L *ᵥ e
  · refine ⟨m, n, hm, hcost, hH, hmL ▸ hL, ?_⟩
    have h3 := key m n hm hH (hmL ▸ hL.symm)
    rw [cost_one, cost_one]
    exact_mod_cast (by omega : hammingNorm n ≤ hammingNorm m + γ)
  · refine ⟨m, e, hm, hcost, rfl, Ne.symm hmL, ?_⟩
    have h3 := key m e hm rfl hmL
    rw [cost_one, cost_one]
    exact_mod_cast (by omega : hammingNorm e ≤ hammingNorm m + γ)

/-- **The order of an accepted failure is exactly `⌊(d + γ) / 2⌋ + 1`.** For independent faults of
rate `p` and every minimum-weight decoder. -/
theorem accepted_fail_bounds (hd : P.DistGE d) (hd' : ¬ P.DistGE (d + 1)) (hγ : γ < d)
    {dec : Decoder P} (hdec : dec.IsMinCost fun _ => 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ ((d + γ) / 2 + 1) * (1 - p) ^ (Fintype.card ι - ((d + γ) / 2 + 1)) ≤
      eventProb (faultWeight fun _ => p) (fun Φ =>
        ¬ P.SmallGap (fun _ => 1) γ (P.H *ᵥ F2.indicator Φ) ∧
          P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ∧
    eventProb (faultWeight fun _ => p) (fun Φ =>
        ¬ P.SmallGap (fun _ => 1) γ (P.H *ᵥ F2.indicator Φ) ∧
          P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      (Fintype.card ι).choose ((d + γ) / 2 + 1) * p ^ ((d + γ) / 2 + 1) := by
  have hw := isLocalStochastic_faultWeight (Loc := ι) (p := fun _ => p) (fun _ => hp0)
    fun _ => hp1
  constructor
  · obtain ⟨ℓ, hℓ, hcard⟩ := exists_logical_card_eq hd hd'
    obtain ⟨E, hE, hk⟩ := exists_subset_card_eq (s := ℓ) (n := (d + γ) / 2 + 1) (by omega)
    obtain ⟨h1, h2⟩ := accepted_fail_of_subset (γ := γ) hd hℓ hcard hE (by omega)
    rw [← hk]
    exact le_eventProb_of_mem hp0 hp1 ⟨h1, h2 dec hdec⟩
  · refine (eventProb_mono hw.nonneg fun Φ hΦ => ?_).trans (prob_card_ge_le hw _)
    have h := lt_two_mul_card_of_accepted_fail hd hdec hΦ.1 hΦ.2
    rw [hammingNorm_indicator_eq] at h
    omega

/-- **The order of a rejected run is exactly `⌈(d - γ) / 2⌉`**, for independent faults of rate `p`
and `1 ≤ γ`. (For `γ = 0` only ties are rejected, and there may be none if `d` is odd.) -/
theorem rejected_bounds (hd : P.DistGE d) (hd' : ¬ P.DistGE (d + 1)) (hγ1 : 1 ≤ γ) (hγ : γ < d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ ((d - γ + 1) / 2) * (1 - p) ^ (Fintype.card ι - (d - γ + 1) / 2) ≤
      eventProb (faultWeight fun _ => p) (fun Φ =>
        P.SmallGap (fun _ => 1) γ (P.H *ᵥ F2.indicator Φ)) ∧
    eventProb (faultWeight fun _ => p) (fun Φ =>
        P.SmallGap (fun _ => 1) γ (P.H *ᵥ F2.indicator Φ)) ≤
      (Fintype.card ι).choose ((d - γ + 1) / 2) * p ^ ((d - γ + 1) / 2) := by
  have hw := isLocalStochastic_faultWeight (Loc := ι) (p := fun _ => p) (fun _ => hp0)
    fun _ => hp1
  constructor
  · obtain ⟨ℓ, hℓ, hcard⟩ := exists_logical_card_eq hd hd'
    obtain ⟨E, hE, hk⟩ := exists_subset_card_eq (s := ℓ) (n := (d - γ + 1) / 2) (by omega)
    rw [← hk]
    exact le_eventProb_of_mem hp0 hp1 (smallGap_of_subset hd hℓ hcard hE (by omega) (by omega))
  · refine (eventProb_mono hw.nonneg fun Φ hΦ => ?_).trans (prob_card_ge_le hw _)
    have h := le_two_mul_card_of_smallGap hd hΦ
    rw [hammingNorm_indicator_eq] at h
    omega

end DistProblem

namespace Toric

variable {L γ : ℕ}

/-- The number of edges of the `L × L` torus. -/
theorem card_edge_eq (L : ℕ) : Fintype.card (Edge L) = 2 * L ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem zProblem_not_distGE (hL : 2 ≤ L) : ¬ (zProblem hL).DistGE (L + 1) := by
  intro h
  have h1 := CSSCode.le_zDistance_iff.2 (((toricCode L hL).distGE_zDistProblem_iff rfl (L + 1)).1 h)
  rw [zDistance_toricCode] at h1
  have h2 : L + 1 ≤ L := by exact_mod_cast h1
  omega

/-- **The exact order of an accepted failure for the toric code**: `⌊(L + γ) / 2⌋ + 1`. -/
theorem accepted_fail_bounds (hL : 2 ≤ L) (hγ : γ < L) {dec : Decoder (zProblem hL)}
    (hdec : dec.IsMinCost fun _ => 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ ((L + γ) / 2 + 1) * (1 - p) ^ (2 * L ^ 2 - ((L + γ) / 2 + 1)) ≤
      eventProb (faultWeight fun _ => p) (fun Φ =>
        ¬ (zProblem hL).SmallGap (fun _ => 1) γ ((zProblem hL).H *ᵥ F2.indicator Φ) ∧
          (zProblem hL).L *ᵥ (F2.indicator Φ +
            dec.decode ((zProblem hL).H *ᵥ F2.indicator Φ)) ≠ 0) ∧
    eventProb (faultWeight fun _ => p) (fun Φ =>
        ¬ (zProblem hL).SmallGap (fun _ => 1) γ ((zProblem hL).H *ᵥ F2.indicator Φ) ∧
          (zProblem hL).L *ᵥ (F2.indicator Φ +
            dec.decode ((zProblem hL).H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      (2 * L ^ 2).choose ((L + γ) / 2 + 1) * p ^ ((L + γ) / 2 + 1) := by
  have h := DistProblem.accepted_fail_bounds (zProblem_distGE hL) (zProblem_not_distGE hL) hγ hdec
    hp0 hp1
  rwa [card_edge_eq] at h

/-- **The exact order of a rejected run for the toric code**: `⌈(L - γ) / 2⌉`. -/
theorem rejected_bounds (hL : 2 ≤ L) (hγ1 : 1 ≤ γ) (hγ : γ < L) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    p ^ ((L - γ + 1) / 2) * (1 - p) ^ (2 * L ^ 2 - (L - γ + 1) / 2) ≤
      eventProb (faultWeight fun _ => p) (fun Φ =>
        (zProblem hL).SmallGap (fun _ => 1) γ ((zProblem hL).H *ᵥ F2.indicator Φ)) ∧
    eventProb (faultWeight fun _ => p) (fun Φ =>
        (zProblem hL).SmallGap (fun _ => 1) γ ((zProblem hL).H *ᵥ F2.indicator Φ)) ≤
      (2 * L ^ 2).choose ((L - γ + 1) / 2) * p ^ ((L - γ + 1) / 2) := by
  have h := DistProblem.rejected_bounds (zProblem_distGE hL) (zProblem_not_distGE hL) hγ1 hγ
    hp0 hp1
  rwa [card_edge_eq] at h

end Toric

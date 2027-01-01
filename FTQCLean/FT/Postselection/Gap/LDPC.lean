/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls
import FTQCLean.FT.Noise.TailBounds.EventProb
import FTQCLean.FT.Postselection.Gap.MinimumCost

/-!
# Postselection by the gap for LDPC codes

A minimum-weight decoder for a decoding problem with parity checks of bounded weight, for example an
LDPC code or a detector error model. The run is rejected if the gap, the difference of the weights
of the best corrections in two logical classes, is at most `γ`. Under local stochastic noise of rate
`p`, for a problem of distance `d` with `n` locations whose adjacency graph has degree at most `Δ`,
and `x = 2 e Δ √p < 1`:

* a run is accepted and fails with probability at most `√p ^ γ` times the bound
  `n / (e Δ) x ^ d / (1 - x)` for the failure without postselection
  (`DistProblem.prob_accepted_fail_le`);
* a run is rejected with probability at most `√p ^ (-γ)` times this bound
  (`DistProblem.prob_rejected_le`).

For `γ = g d` the powers of `p` are `(1 + g) d / 2` and `(1 - g) d / 2`. They are the least numbers
of faults of an accepted failure and of a rejected run, up to one
(`FT/Postselection/Gap/MinimumCost.lean`).

The number of logical qubits is arbitrary: the gap compares the best correction with the best one of
all other classes. The threshold of the bound is that of Gottesman, `1310.2984v3`, Theorem 3. The
argument is his, applied to a correction that is almost optimal.
-/

open Finset Matrix

namespace DistProblem

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
  {P : DistProblem Con Obs ι} {δ γ p : ℝ} {w : Finset ι → ℝ} {Δ d : ℕ}

/-- **A biased wrong correction gives a connected cluster** of size at least `d`, on which at least
half of the locations are faulty, up to `δ`. -/
theorem IsBiased.exists_cluster {Φ : Finset ι} {n : ι → F2}
    (h : P.IsBiased (fun _ => 1) δ (F2.indicator Φ) n) (hd : P.DistGE d) :
    ∃ C : Finset ι, d ≤ #C ∧ P.adjGraph.IsConnectedFinset C ∧ (#C : ℝ) ≤ 2 * #(C ∩ Φ) + δ := by
  have hr : P.IsLogical (F2.indicator Φ + n) :=
    ⟨by rw [mulVec_add, h.syndrome, F2.vec_add_self], h.wrong⟩
  obtain ⟨C, hC, hconn, -, hlog⟩ := P.exists_connected_logical_component hr
  have hdC : d ≤ #C := by
    have := hd _ hlog
    rwa [F2.hammingNorm_restrict_of_subset hC] at this
  have hind : F2.restrict C (F2.indicator Φ + n) = F2.indicator C := by
    funext i
    rw [F2.restrict_apply, F2.indicator_apply]
    split_ifs with hi
    · have hi' := F2.mem_support.1 (hC hi)
      exact (F2.eq_zero_or_eq_one _).resolve_left hi'
    · rfl
  rw [hind] at hlog
  have h1 := h.cost_le_two_mul (s := C) (fun i hi => by
    have hi' := F2.mem_support.1 (hC hi)
    exact hi') hlog.1 hlog.2
  refine ⟨C, hdC, hconn, ?_⟩
  have h2 : C.filter (fun i => F2.indicator Φ i ≠ 0) = C ∩ Φ := by
    ext i
    simp [F2.indicator_apply]
  rwa [h2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h1

/-- The probability that at least half of the set `C` is faulty, up to `δ`. -/
theorem prob_half_faulty_le (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (C : Finset ι) :
    eventProb w (fun Φ => (#C : ℝ) ≤ 2 * #(C ∩ Φ) + δ) ≤ √p ^ (-δ) * (2 * √p) ^ #C := by
  have hs : 0 < √p := Real.sqrt_pos.2 hp0
  refine (eventProb_le_sum hw.nonneg (C.powerset.filter fun A => (#C : ℝ) ≤ 2 * #A + δ)
    (fun A Φ => A ⊆ Φ) (fun Φ hΦ => ⟨C ∩ Φ, mem_filter.2 ⟨mem_powerset.2 inter_subset_left, hΦ⟩,
      inter_subset_right⟩) (b := fun _ => √p ^ (-δ) * √p ^ #C) fun A hA => ?_).trans ?_
  · rw [← sum_filter_eq_eventProb]
    refine (hw.sum_superset_le A).trans ?_
    rw [prod_const, ← Real.rpow_natCast (√p) #C, ← Real.rpow_add hs]
    have h1 : p ^ #A = √p ^ (2 * #A : ℝ) := by
      rw [Real.rpow_mul hs.le, Real.rpow_two, Real.sq_sqrt hp0.le, Real.rpow_natCast]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_ge hs (Real.sqrt_le_one.2 hp1)
      (by linarith [(mem_filter.1 hA).2])
  · rw [sum_const, nsmul_eq_mul]
    have h1 : (#(C.powerset.filter fun A => (#C : ℝ) ≤ 2 * #A + δ) : ℝ) ≤ 2 ^ #C := by
      exact_mod_cast (card_filter_le _ _).trans (card_powerset C).le
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    ring

/-- **The bound for biased corrections**: the probability that some correction in the wrong class
cannot be improved by more than `δ` by a logical operator is at most `√p ^ (-δ)` times the bound of
Gottesman, `1310.2984v3`, Theorem 3, for the failure of a minimum-weight decoder. The number `δ` may
be negative. -/
theorem prob_isBiased_le (hΔ : ∀ v, #(P.adjGraph.neighborFinset v) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * √p < 1) :
    eventProb w (fun Φ => ∃ n, P.IsBiased (fun _ => 1) δ (F2.indicator Φ) n) ≤
      √p ^ (-δ) * (Fintype.card ι / (Real.exp 1 * Δ) * (2 * Real.exp 1 * Δ * √p) ^ d /
        (1 - 2 * Real.exp 1 * Δ * √p)) := by
  classical
  have hs : 0 < √p := Real.sqrt_pos.2 hp0
  have hp1 : p ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
    have h3 : (1 : ℝ) ≤ 2 * Real.exp 1 * Δ := by nlinarith
    exact Real.sqrt_le_one.1 (by nlinarith)
  have hpos : 0 < √p ^ (-δ) := Real.rpow_pos_of_pos hs _
  have hq : Real.exp 1 * Δ * (2 * √p) = 2 * Real.exp 1 * Δ * √p := by ring
  have h1 := P.adjGraph.sum_connectedClustersGE_le hΔ hΔ1 hd1
    (f := fun C => (2 * √p) ^ #C) (q := 2 * √p) (by positivity) (by rwa [hq]) fun _ _ => le_rfl
  rw [hq] at h1
  have hcluster : ∀ Φ : Finset ι, (∃ n, P.IsBiased (fun _ => 1) δ (F2.indicator Φ) n) →
      ∃ C ∈ P.adjGraph.connectedClustersGE d, (#C : ℝ) ≤ 2 * #(C ∩ Φ) + δ := by
    rintro Φ ⟨n, hn⟩
    obtain ⟨C, hdC, hconn, hC⟩ := hn.exists_cluster hd
    exact ⟨C, SimpleGraph.mem_connectedClustersGE.2 ⟨hdC, hconn⟩, hC⟩
  refine (eventProb_le_sum hw.nonneg _ (fun C Φ => (#C : ℝ) ≤ 2 * #(C ∩ Φ) + δ) hcluster
    fun C _ => prob_half_faulty_le hw hp0 hp1 C).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h1 hpos.le

/-- **Accepted runs of a minimum-weight decoder fail with a larger exponent**: the probability that
the gap is more than `γ` and the decoder fails is at most `√p ^ γ` times the bound without
postselection. -/
theorem prob_accepted_fail_le {dec : Decoder P} (hdec : dec.IsMinCost fun _ => 1)
    (hΔ : ∀ v, #(P.adjGraph.neighborFinset v) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * √p < 1) :
    eventProb w (fun Φ => ¬ P.SmallGap (fun _ => 1) γ (P.H *ᵥ F2.indicator Φ) ∧
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      √p ^ γ * (Fintype.card ι / (Real.exp 1 * Δ) * (2 * Real.exp 1 * Δ * √p) ^ d /
        (1 - 2 * Real.exp 1 * Δ * √p)) := by
  have hbias : ∀ Φ : Finset ι, (¬ P.SmallGap (fun _ => 1) γ (P.H *ᵥ F2.indicator Φ) ∧
      P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) →
      ∃ n, P.IsBiased (fun _ => 1) (-γ) (F2.indicator Φ) n :=
    fun Φ hΦ => ⟨_, isBiased_of_fail hdec hΦ.1 hΦ.2⟩
  have h := prob_isBiased_le (δ := -γ) hΔ hΔ1 hd hd1 hw hp0 hr
  rw [neg_neg] at h
  exact (eventProb_mono hw.nonneg hbias).trans h

/-- **Few runs are rejected**: the gap is at most `γ` with probability at most `√p ^ (-γ)` times the
bound for the failure of a minimum-weight decoder. -/
theorem prob_rejected_le (hγ : 0 ≤ γ) (hΔ : ∀ v, #(P.adjGraph.neighborFinset v) ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hd : P.DistGE d) (hd1 : 1 ≤ d) (hw : IsLocalStochastic w fun _ => p)
    (hp0 : 0 < p) (hr : 2 * Real.exp 1 * Δ * √p < 1) :
    eventProb w (fun Φ => P.SmallGap (fun _ => 1) γ (P.H *ᵥ F2.indicator Φ)) ≤
      √p ^ (-γ) * (Fintype.card ι / (Real.exp 1 * Δ) * (2 * Real.exp 1 * Δ * √p) ^ d /
        (1 - 2 * Real.exp 1 * Δ * √p)) :=
  (eventProb_mono hw.nonneg fun _ hΦ => exists_isBiased_of_smallGap hΦ hγ).trans
    (prob_isBiased_le hΔ hΔ1 hd hd1 hw hp0 hr)

/-- **The exponents `(1 + g) d / 2` and `(1 - g) d / 2`** for a minimum-weight decoder on a problem
of distance `d` that rejects a run if the gap is at most `g d`, with the constant
`C = (2 e Δ) ^ d n / (e Δ (1 - 2 e Δ √p))`: a run is accepted and fails with probability at most
`C p ^ ((1 + g) d / 2)`, and it is rejected with probability at most `C p ^ ((1 - g) d / 2)`. -/
theorem prob_postselected_le {dec : Decoder P} (hdec : dec.IsMinCost fun _ => 1) {g : ℝ}
    (hg : 0 ≤ g) (hΔ : ∀ v, #(P.adjGraph.neighborFinset v) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * √p < 1) :
    eventProb w (fun Φ => ¬ P.SmallGap (fun _ => 1) (g * d) (P.H *ᵥ F2.indicator Φ) ∧
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      Fintype.card ι / (Real.exp 1 * Δ) / (1 - 2 * Real.exp 1 * Δ * √p) *
        (2 * Real.exp 1 * Δ) ^ d * p ^ ((1 + g) * d / 2) ∧
    eventProb w (fun Φ => P.SmallGap (fun _ => 1) (g * d) (P.H *ᵥ F2.indicator Φ)) ≤
      Fintype.card ι / (Real.exp 1 * Δ) / (1 - 2 * Real.exp 1 * Δ * √p) *
        (2 * Real.exp 1 * Δ) ^ d * p ^ ((1 - g) * d / 2) := by
  have hs : 0 < √p := Real.sqrt_pos.2 hp0
  have hpow : ∀ a : ℝ, √p ^ (a * d) * √p ^ d = p ^ ((1 + a) * d / 2) := by
    intro a
    rw [← Real.rpow_natCast (√p) d, ← Real.rpow_add hs, Real.sqrt_eq_rpow, ← Real.rpow_mul hp0.le]
    congr 1
    ring
  have hform : ∀ a : ℝ, √p ^ (a * d) * (Fintype.card ι / (Real.exp 1 * Δ) *
      (2 * Real.exp 1 * Δ * √p) ^ d / (1 - 2 * Real.exp 1 * Δ * √p)) =
      Fintype.card ι / (Real.exp 1 * Δ) / (1 - 2 * Real.exp 1 * Δ * √p) *
        (2 * Real.exp 1 * Δ) ^ d * p ^ ((1 + a) * d / 2) := by
    intro a
    rw [← hpow a, mul_pow _ (√p)]
    ring
  constructor
  · exact (prob_accepted_fail_le hdec hΔ hΔ1 hd hd1 hw hp0 hr).trans_eq (hform g)
  · refine (prob_rejected_le (by positivity) hΔ hΔ1 hd hd1 hw hp0 hr).trans_eq ?_
    have h := hform (-g)
    rw [← sub_eq_add_neg 1 g] at h
    rw [← neg_mul, h]

/-- The bound of this file with a number `N ≥ (2 e Δ)²` in place of the threshold constant. -/
theorem peierls_bound_le {n c N : ℝ} (hn : 0 ≤ n) (hΔ1 : 1 ≤ Δ) (hp0 : 0 ≤ p)
    (hN : (2 * Real.exp 1 * Δ) ^ 2 ≤ N) (hpN : p * N < 1) (hc : n / (Real.exp 1 * Δ) ≤ c) :
    2 * Real.exp 1 * Δ * √p < 1 ∧
      n / (Real.exp 1 * Δ) * (2 * Real.exp 1 * Δ * √p) ^ d / (1 - 2 * Real.exp 1 * Δ * √p) ≤
        c * √(p * N) ^ d / (1 - √(p * N)) := by
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  have hN0 : 0 ≤ N := (sq_nonneg _).trans hN
  have h1 : √(p * N) < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hpN)
  have h2 : 2 * Real.exp 1 * Δ * √p ≤ √(p * N) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hp0, mul_comm]
    exact mul_le_mul_of_nonneg_left hN hp0
  have h3 : 0 ≤ n / (Real.exp 1 * Δ) := by positivity
  have h4 : 0 ≤ 2 * Real.exp 1 * Δ * √p := by positivity
  refine ⟨h2.trans_lt h1, ?_⟩
  refine div_le_div₀ (mul_nonneg (h3.trans hc) (by positivity)) ?_ (by linarith) (by linarith)
  exact mul_le_mul hc (pow_le_pow_left₀ h4 h2 d) (by positivity) (h3.trans hc)

end DistProblem

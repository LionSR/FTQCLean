/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Peierls bounds for clusters with a fixed fraction of faults

The Peierls bound `SimpleGraph.prob_exists_halfFaulty_connected_le` controls connected clusters
on which at least half of the locations are faulty. The cluster route for overlapping recovery
(Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.2, as analysed in
`docs/paper-gaps/dklp02_window_recovery.tex`) produces clusters on which only a fraction `1/k`
(there `1/6`) of the locations is faulty. This file proves the bound once for every `k ≥ 1`.

A cluster `C` of `s` locations with `s ≤ k |C ∩ Φ|` contains a faulty subset of
`⌈s / k⌉` locations; there are at most `2 ^ s` such subsets, and each is faulty with
probability at most `p ^ ⌈s / k⌉ ≤ q ^ s` when `p ≤ q ^ k` and `q ≤ 1`. Summing over connected
clusters with the connected-set count gives the bound.

## Main statements

* `BadFamily.not_avoiding_kFracBad_iff`: avoiding the family of `⌈|C| / k⌉`-subsets of the
  clusters is the absence of a cluster with `|C| ≤ k |C ∩ Φ|`.
* `BadFamily.prob_exists_kFracFaulty_le`: the abstract bound
  `A (2 λ q) ^ d / (1 - 2 λ q)`.
* `SimpleGraph.prob_exists_kFracFaulty_connected_le`: in a graph of maximum degree `Δ ≥ 1`, the
  probability that some connected set `C` of at least `d ≥ 1` vertices has `|C| ≤ k |C ∩ Φ|` is
  at most `|V| / (e Δ) · (2 e Δ q) ^ d / (1 - 2 e Δ q)` for any `q ≥ 0` with `p ≤ q ^ k`.
* `SimpleGraph.prob_exists_kFracFaulty_connected_le_rpow`: the same with `q = p ^ (1 / k)`.
* `BadFamily.enumerator_costFrac_le`, `SimpleGraph.prob_exists_costFrac_connected_le`: **the
  same with costs.** Locations carry costs `c` and rates `r ≤ e ^ (-c)` (for the log-odds costs
  `c = log ((1 - r) / r)` of DKLP §5.1, `e ^ (-c) = r / (1 - r)`). The event is a connected set
  `C` of at least `d` locations with `c(C) ≤ k c(C ∩ Φ)`; its probability obeys the same bound for
  any `q ≥ 0` with `e ^ (-c) ≤ q ^ k` at every location.
-/

open Finset

/-- The cost of a union of two sets is at most the sum of their costs, for nonnegative costs. -/
theorem Finset.sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (A B : Finset ι) : ∑ i ∈ A ∪ B, c i ≤ ∑ i ∈ A, c i + ∑ i ∈ B, c i := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hc i)

namespace BadFamily

variable {Ω : Type*}

/-- The rounded-up share `⌈s / k⌉` of a cluster of `s` locations. -/
def fracShare (k s : ℕ) : ℕ := (s + k - 1) / k

theorem le_mul_fracShare {k : ℕ} (hk : 1 ≤ k) (s : ℕ) : s ≤ k * fracShare k s := by
  have h := Nat.lt_mul_div_succ (s + k - 1) (show 0 < k by omega)
  unfold fracShare
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem fracShare_le_of_le_mul {k : ℕ} (hk : 1 ≤ k) {s m : ℕ} (h : s ≤ k * m) :
    fracShare k s ≤ m := by
  have : fracShare k s < m + 1 := by
    unfold fracShare
    rw [Nat.div_lt_iff_lt_mul (show 0 < k by omega), Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  omega

/-- The bad family of a family `𝒞` of clusters at fraction `1/k`: every subset of
`⌈|C| / k⌉` locations of a cluster `C ∈ 𝒞`. -/
def kFracBad [DecidableEq Ω] (k : ℕ) (𝒞 : Finset (Finset Ω)) : BadFamily Ω :=
  𝒞.biUnion fun C => C.powersetCard (fracShare k C.card)

/-- A fault set `Φ` fails to avoid `kFracBad k 𝒞` exactly when some cluster `C ∈ 𝒞` has at
least the fraction `1/k` of its locations faulty: `|C| ≤ k |C ∩ Φ|`. -/
theorem not_avoiding_kFracBad_iff [DecidableEq Ω] {k : ℕ} (hk : 1 ≤ k)
    (𝒞 : Finset (Finset Ω)) (Φ : Finset Ω) :
    ¬ (kFracBad k 𝒞).Avoiding Φ ↔ ∃ C ∈ 𝒞, C.card ≤ k * (C ∩ Φ).card := by
  rw [not_avoiding_iff]
  simp only [kFracBad, mem_biUnion, mem_powersetCard]
  constructor
  · rintro ⟨S, ⟨C, hC, hSC, hcard⟩, hSΦ⟩
    refine ⟨C, hC, ?_⟩
    have hle : fracShare k C.card ≤ (C ∩ Φ).card :=
      hcard ▸ card_le_card (subset_inter hSC hSΦ)
    exact (le_mul_fracShare hk C.card).trans (Nat.mul_le_mul_left k hle)
  · rintro ⟨C, hC, hle⟩
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (fracShare_le_of_le_mul hk hle)
    exact ⟨S, ⟨C, hC, hS.trans inter_subset_left, hcard⟩, hS.trans inter_subset_right⟩

/-- The weight of the `⌈s / k⌉`-subsets of one cluster of `s` locations is at most `(2 q) ^ s`
when `0 ≤ p ≤ q ^ k` and `q ≤ 1`. -/
theorem enumerator_powersetCard_fracShare_le {k : ℕ} (hk : 1 ≤ k) (C : Finset Ω) {p q : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ k) :
    enumerator (C.powersetCard (fracShare k C.card)) (fun _ => p) ≤ (2 * q) ^ C.card := by
  have henum : enumerator (C.powersetCard (fracShare k C.card)) (fun _ => p) =
      (C.card.choose (fracShare k C.card) : ℝ) * p ^ fracShare k C.card := by
    unfold enumerator
    calc ∑ S ∈ C.powersetCard (fracShare k C.card), ∏ _i ∈ S, p
        = ∑ _S ∈ C.powersetCard (fracShare k C.card), p ^ fracShare k C.card :=
          sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.mp hS).2]
      _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
  rw [henum, mul_pow]
  have hchoose : (C.card.choose (fracShare k C.card) : ℝ) ≤ 2 ^ C.card := by
    have : C.card.choose (fracShare k C.card) ≤ 2 ^ C.card := by
      calc C.card.choose (fracShare k C.card)
          ≤ ∑ m ∈ range (C.card + 1), C.card.choose m := by
            by_cases hm : fracShare k C.card < C.card + 1
            · exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hm)
            · rw [Nat.choose_eq_zero_of_lt (by omega)]
              exact Nat.zero_le _
        _ = 2 ^ C.card := Nat.sum_range_choose _
    exact_mod_cast this
  have hpow : p ^ fracShare k C.card ≤ q ^ C.card := by
    calc p ^ fracShare k C.card ≤ (q ^ k) ^ fracShare k C.card := pow_le_pow_left₀ hp0 hpq _
      _ = q ^ (k * fracShare k C.card) := (pow_mul _ _ _).symm
      _ ≤ q ^ C.card := pow_le_pow_of_le_one hq0 hq1 (le_mul_fracShare hk C.card)
  exact mul_le_mul hchoose hpow (pow_nonneg hp0 _) (by positivity)

/-- **Abstract Peierls bound at fraction `1/k`.** If the clusters of size `s ≥ d` in `𝒞`
number at most `A λ ^ s`, the probability that some cluster `C ∈ 𝒞` has `|C| ≤ k |C ∩ Φ|` is at
most `A (2 λ q) ^ d / (1 - 2 λ q)`, for any `0 ≤ q ≤ 1` with `p ≤ q ^ k` and `2 λ q < 1`. For
`k = 2` and `q = √p` this is `prob_exists_halfFaulty_le`. -/
theorem prob_exists_kFracFaulty_le [Fintype Ω] [DecidableEq Ω] {k : ℕ} (hk : 1 ≤ k)
    {w : Finset Ω → ℝ} {p q A lam : ℝ} {d : ℕ}
    (h : IsLocalStochastic w (fun _ => p)) (𝒞 : Finset (Finset Ω))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ k) (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hr : 2 * lam * q < 1)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) (hne : ∀ C ∈ 𝒞, C.Nonempty) :
    ∑ Φ with ∃ C ∈ 𝒞, C.card ≤ k * (C ∩ Φ).card, w Φ ≤
      A * (2 * lam * q) ^ d / (1 - 2 * lam * q) := by
  have hmul : lam * (2 * q) = 2 * lam * q := by ring
  calc ∑ Φ with ∃ C ∈ 𝒞, C.card ≤ k * (C ∩ Φ).card, w Φ
      = ∑ Φ with ¬ (kFracBad k 𝒞).Avoiding Φ, w Φ := by
        refine sum_congr ?_ fun _ _ => rfl
        ext Φ
        simp [not_avoiding_kFracBad_iff hk]
    _ ≤ (kFracBad k 𝒞).enumerator (fun _ => p) := prob_not_avoiding_le h _
    _ ≤ ∑ C ∈ 𝒞, enumerator (C.powersetCard (fracShare k C.card)) (fun _ => p) := by
        by_cases hΩ : Nonempty Ω
        · obtain ⟨x⟩ := hΩ
          exact enumerator_biUnion_le 𝒞 _ fun _ => h.rate_nonneg x
        · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
          have h𝒞 : 𝒞 = ∅ := by
            refine eq_empty_of_forall_notMem fun C hC => ?_
            obtain ⟨x, -⟩ := hne C hC
            exact isEmptyElim x
          simp [kFracBad, h𝒞]
    _ ≤ A * (lam * (2 * q)) ^ d / (1 - lam * (2 * q)) := by
        refine sum_cluster_le_geom 𝒞 (by positivity) hA hlam (hmul ▸ hr) (fun C hC => ?_)
          hcount hd
        obtain ⟨x, -⟩ := hne C hC
        exact enumerator_powersetCard_fracShare_le hk C (h.rate_nonneg x) hq0 hq1 hpq
    _ = _ := by rw [hmul]

/-- **The fraction `1/k` with costs.** The weight of the subsets `S ⊆ C` that carry at least the
fraction `1/k` of the cost of `C`, `c(C) ≤ k c(S)`, is at most `(2 q) ^ |C|` when the rates
satisfy `r ≤ e ^ (-c)` and `e ^ (-c) ≤ q ^ k` at every location (DKLP §5.2, toric.tex
lines 800–850: a set of links carrying a share of the weight of eq. (weight) is improbable). -/
theorem enumerator_costFrac_le {k : ℕ} (hk : 1 ≤ k) (C : Finset Ω) {r c : Ω → ℝ} {q : ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hrc : ∀ i, r i ≤ Real.exp (-c i)) (hq0 : 0 ≤ q)
    (hcq : ∀ i, Real.exp (-c i) ≤ q ^ k) :
    enumerator (C.powerset.filter fun S => ∑ i ∈ C, c i ≤ (k : ℝ) * ∑ i ∈ S, c i) r ≤
      (2 * q) ^ C.card := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq' : ∀ i, Real.exp (-c i / k) ≤ q := by
    intro i
    refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le hq0 (by omega : k ≠ 0)).mp ?_
    rw [← Real.exp_natCast_mul, show (k : ℝ) * (-c i / k) = -c i by field_simp]
    exact hcq i
  have hS : ∀ S ∈ C.powerset.filter fun S => ∑ i ∈ C, c i ≤ (k : ℝ) * ∑ i ∈ S, c i,
      ∏ i ∈ S, r i ≤ q ^ C.card := by
    intro S hS
    have hSC := (mem_filter.mp hS).2
    calc ∏ i ∈ S, r i ≤ ∏ i ∈ S, Real.exp (-c i) :=
          prod_le_prod₀ (fun i _ => hr0 i) fun i _ => hrc i
      _ = Real.exp (-∑ i ∈ S, c i) := by rw [← Real.exp_sum, sum_neg_distrib]
      _ ≤ Real.exp (∑ i ∈ C, -c i / k) := by
          rw [Real.exp_le_exp, ← sum_div, sum_neg_distrib, neg_div, neg_le_neg_iff,
            div_le_iff₀ hk0]
          linarith
      _ = ∏ i ∈ C, Real.exp (-c i / k) := Real.exp_sum _ _
      _ ≤ ∏ _i ∈ C, q := prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => hq' i
      _ = q ^ C.card := prod_const _
  have hcard : ((C.powerset.filter fun S => ∑ i ∈ C, c i ≤ (k : ℝ) * ∑ i ∈ S, c i).card : ℝ) ≤
      2 ^ C.card := by
    exact_mod_cast (card_filter_le _ _).trans (card_powerset C).le
  unfold enumerator
  calc _ ≤ ∑ _S ∈ C.powerset.filter (fun S => ∑ i ∈ C, c i ≤ (k : ℝ) * ∑ i ∈ S, c i),
        q ^ C.card := sum_le_sum hS
    _ = _ * q ^ C.card := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ C.card * q ^ C.card := by gcongr
    _ = (2 * q) ^ C.card := (mul_pow _ _ _).symm

end BadFamily

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **Graph Peierls bound at fraction `1/k`** (Gottesman `1310.2984v3`, Theorem 3, with the
fraction `1/2` replaced by `1/k`; used for the cluster route of DKLP §6.2 with `k = 6`). In a
graph `G` of maximum degree at most `Δ ≥ 1`, under local stochastic noise of uniform rate `p`,
for any `q ≥ 0` with `p ≤ q ^ k` and `2 e Δ q < 1`, the probability that some connected set `C`
of at least `d ≥ 1` vertices has `|C| ≤ k |C ∩ Φ|` is at most
`|V| / (e Δ) · (2 e Δ q) ^ d / (1 - 2 e Δ q)`. -/
theorem prob_exists_kFracFaulty_connected_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {k Δ d : ℕ} (hk : 1 ≤ k)
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset V → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ k) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ k * (C ∩ Φ).card,
        w Φ ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hc : (1 : ℝ) ≤ 2 * Real.exp 1 * (Δ : ℝ) := by nlinarith
  have hq1 : q ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hc hq0]
  have hsum_eq :
      (∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
          C.card ≤ k * (C ∩ Φ).card, w Φ) =
        ∑ Φ with ∃ C ∈ G.connectedClustersGE d, C.card ≤ k * (C ∩ Φ).card, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and, mem_connectedClustersGE, and_assoc]
  have hmul : Real.exp 1 * (Δ : ℝ) * (2 * q) = 2 * Real.exp 1 * (Δ : ℝ) * q := by ring
  rw [hsum_eq]
  calc ∑ Φ with ∃ C ∈ G.connectedClustersGE d, C.card ≤ k * (C ∩ Φ).card, w Φ
      ≤ (BadFamily.kFracBad k (G.connectedClustersGE d)).enumerator (fun _ => p) := by
        refine (le_of_eq (sum_congr ?_ fun _ _ => rfl)).trans
          (BadFamily.prob_not_avoiding_le h _)
        ext Φ
        simp [BadFamily.not_avoiding_kFracBad_iff hk]
    _ ≤ ∑ C ∈ G.connectedClustersGE d,
          BadFamily.enumerator (C.powersetCard (BadFamily.fracShare k C.card)) (fun _ => p) := by
        by_cases hV : Nonempty V
        · obtain ⟨x⟩ := hV
          exact BadFamily.enumerator_biUnion_le _ _ fun _ => h.rate_nonneg x
        · have : IsEmpty V := not_nonempty_iff.mp hV
          have hC : G.connectedClustersGE d = ∅ := by
            refine eq_empty_of_forall_notMem fun C hC => ?_
            have := (mem_connectedClustersGE.mp hC).1
            rw [eq_empty_of_isEmpty C, card_empty] at this
            omega
          simp [BadFamily.kFracBad, hC]
    _ ≤ _ := by
        rw [← hmul]
        refine G.sum_connectedClustersGE_le hΔ hΔ1 hd1 (by positivity) (hmul ▸ hr)
          fun C hC => ?_
        obtain ⟨x, -⟩ := (mem_connectedClustersGE.mp hC).2.nonempty
        exact BadFamily.enumerator_powersetCard_fracShare_le hk C (h.rate_nonneg x) hq0 hq1 hpq

/-- **Graph Peierls bound at fraction `1/k`, root form.** The bound of
`prob_exists_kFracFaulty_connected_le` with `q = p ^ (1 / k)`: below
`2 e Δ p ^ (1 / k) < 1`, a connected set of at least `d` vertices with `|C| ≤ k |C ∩ Φ|` appears
with probability at most `|V| / (e Δ) · (2 e Δ p ^ (1/k)) ^ d / (1 - 2 e Δ p ^ (1/k))`. -/
theorem prob_exists_kFracFaulty_connected_le_rpow [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {k Δ d : ℕ} (hk : 1 ≤ k)
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset V → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * p ^ ((k : ℝ)⁻¹) < 1) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ k * (C ∩ Φ).card,
        w Φ ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * p ^ ((k : ℝ)⁻¹)) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * p ^ ((k : ℝ)⁻¹)) :=
  G.prob_exists_kFracFaulty_connected_le hk hΔ hΔ1 hd1 h (Real.rpow_nonneg hp0 _)
    (Real.rpow_inv_natCast_pow hp0 (by omega)).ge hr

/-- **Graph Peierls bound at cost fraction `1/k`** (DKLP §5.2, toric.tex lines 800–850, with the
weight of eq. (weight), lines 751–772; used for the cluster route of DKLP §6.2 with `k = 6`). In a
graph `G` of maximum degree at most `Δ ≥ 1`, under local stochastic noise with rates `r`, let the
locations carry costs `c` with `r ≤ e ^ (-c)` and `e ^ (-c) ≤ q ^ k` everywhere, `q ≥ 0` and
`2 e Δ q < 1`. The probability that some connected set `C` of at least `d ≥ 1` vertices has
`c(C) ≤ k c(C ∩ Φ)` is at most `|V| / (e Δ) · (2 e Δ q) ^ d / (1 - 2 e Δ q)`. -/
theorem prob_exists_costFrac_connected_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {k Δ d : ℕ} (hk : 1 ≤ k)
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset V → ℝ} {r c : V → ℝ} {q : ℝ} (h : IsLocalStochastic w r)
    (hrc : ∀ v, r v ≤ Real.exp (-c v)) (hq0 : 0 ≤ q) (hcq : ∀ v, Real.exp (-c v) ≤ q ^ k)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
        ∑ v ∈ C, c v ≤ (k : ℝ) * ∑ v ∈ C ∩ Φ, c v, w Φ ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  have hmul : Real.exp 1 * (Δ : ℝ) * (2 * q) = 2 * Real.exp 1 * (Δ : ℝ) * q := by ring
  calc _ ≤ ∑ S ∈ (G.connectedClustersGE d).biUnion (fun C =>
        C.powerset.filter fun S => ∑ v ∈ C, c v ≤ (k : ℝ) * ∑ v ∈ S, c v), ∏ v ∈ S, r v := by
        refine h.sum_le_sum_of_exists_subset _ _ fun Φ hΦ => ?_
        obtain ⟨C, h1, h2, h3⟩ := hΦ
        exact ⟨C ∩ Φ, mem_biUnion.mpr ⟨C, mem_connectedClustersGE.mpr ⟨h1, h2⟩,
          mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, h3⟩⟩, inter_subset_right⟩
    _ ≤ ∑ C ∈ G.connectedClustersGE d, BadFamily.enumerator
          (C.powerset.filter fun S => ∑ v ∈ C, c v ≤ (k : ℝ) * ∑ v ∈ S, c v) r :=
        BadFamily.enumerator_biUnion_le _ _ h.rate_nonneg
    _ ≤ _ := by
        rw [← hmul]
        exact G.sum_connectedClustersGE_le hΔ hΔ1 hd1 (by positivity) (hmul ▸ hr)
          fun C _ => BadFamily.enumerator_costFrac_le hk C h.rate_nonneg hrc hq0 hcq

end SimpleGraph

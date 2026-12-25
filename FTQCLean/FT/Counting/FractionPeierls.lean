/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls

/-!
# Peierls bound for clusters with a constant fraction of faults

`BadFamily.prob_exists_halfFaulty_le` bounds the probability that some cluster has at least half
of its locations faulty. Decoders whose analysis is local, such as small-set-flip with noisy
syndromes (Fawzi–Grospellier–Leverrier), give a weaker guarantee: each cluster of the decoder's
support contains at least a fraction `1/M` of faulty locations, `|C| ≤ M |C ∩ Φ|`. This file
gives the corresponding bound. If `p ≤ q^M` with `0 ≤ q ≤ 1`, a cluster of size `s` contains a
given set of `⌈s/M⌉` faults with probability at most `p^⌈s/M⌉ ≤ q^s`, and the clusters of size
`s` number at most `A λ^s`. The probability that some cluster of size at least `d` has a fraction
`1/M` of faults is therefore at most `A (2 λ q)^d / (1 - 2 λ q)`.

## Main statements

* `BadFamily.not_avoiding_fracBad_iff`: avoiding the family of `⌈|C|/M⌉`-subsets of clusters.
* `BadFamily.prob_exists_fracFaulty_le`: the abstract bound.
* `SimpleGraph.prob_exists_fracFaulty_connected_le`: connected clusters in a graph of degree at
  most `Δ`, with `λ = e Δ`.

Sources: D. Gottesman, *Fault-tolerant quantum computation with constant overhead*,
arXiv:1310.2984, Theorem 3 (the case `M = 2`); O. Fawzi, A. Grospellier, A. Leverrier,
*Constant overhead quantum fault-tolerance with quantum expander codes*, arXiv:1808.03821,
Section 5 (percolation on `α`-subsets).
-/

open Finset

namespace BadFamily

variable {Ω : Type*}

/-- The clusters of `𝒞` with a fraction `1/M` of faults: every subset of cardinality
`⌈|C| / M⌉` of a cluster `C ∈ 𝒞`. -/
def fracBad [DecidableEq Ω] (M : ℕ) (𝒞 : Finset (Finset Ω)) : BadFamily Ω :=
  𝒞.biUnion fun C => C.powersetCard ((C.card + M - 1) / M)

theorem ceil_div_le_iff {M s k : ℕ} (hM : 1 ≤ M) : (s + M - 1) / M ≤ k ↔ s ≤ M * k := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

/-- A fault path fails to avoid `fracBad M 𝒞` if and only if some cluster `C ∈ 𝒞` has
`|C| ≤ M |C ∩ Φ|`. -/
theorem not_avoiding_fracBad_iff [DecidableEq Ω] {M : ℕ} (hM : 1 ≤ M) (𝒞 : Finset (Finset Ω))
    (Φ : Finset Ω) : ¬ (fracBad M 𝒞).Avoiding Φ ↔ ∃ C ∈ 𝒞, C.card ≤ M * (C ∩ Φ).card := by
  rw [not_avoiding_iff]
  simp only [fracBad, mem_biUnion, mem_powersetCard]
  constructor
  · rintro ⟨S, ⟨C, hC, hSC, hcard⟩, hSΦ⟩
    refine ⟨C, hC, (ceil_div_le_iff hM).1 ?_⟩
    exact hcard ▸ card_le_card (subset_inter hSC hSΦ)
  · rintro ⟨C, hC, hle⟩
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq ((ceil_div_le_iff hM).2 hle)
    exact ⟨S, ⟨C, hC, hS.trans inter_subset_left, hcard⟩, hS.trans inter_subset_right⟩

theorem choose_ceil_mul_pow_le {M : ℕ} (hM : 1 ≤ M) (s : ℕ) {p q : ℝ} (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ M) :
    (s.choose ((s + M - 1) / M) : ℝ) * p ^ ((s + M - 1) / M) ≤ (2 * q) ^ s := by
  have hchoose : (s.choose ((s + M - 1) / M) : ℝ) ≤ (2 : ℝ) ^ s := by
    exact_mod_cast (Nat.choose_le_two_pow s _)
  have hk : s ≤ M * ((s + M - 1) / M) := (ceil_div_le_iff hM).1 le_rfl
  have hpow : p ^ ((s + M - 1) / M) ≤ q ^ s :=
    calc p ^ ((s + M - 1) / M) ≤ (q ^ M) ^ ((s + M - 1) / M) := pow_le_pow_left₀ hp0 hpq _
      _ = q ^ (M * ((s + M - 1) / M)) := (pow_mul _ _ _).symm
      _ ≤ q ^ s := pow_le_pow_of_le_one hq0 hq1 hk
  rw [mul_pow]
  exact mul_le_mul hchoose hpow (pow_nonneg hp0 _) (by positivity)

/-- Weight-enumerator bound for clusters with a fraction `1/M` of faults. -/
theorem enumerator_fracBad_le [DecidableEq Ω] {M : ℕ} (hM : 1 ≤ M) (𝒞 : Finset (Finset Ω))
    {p q A lam : ℝ} {d : ℕ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ M)
    (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hr : 2 * lam * q < 1)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) :
    (fracBad M 𝒞).enumerator (fun _ => p) ≤ A * (2 * lam * q) ^ d / (1 - 2 * lam * q) := by
  have hmul_eq : lam * (2 * q) = 2 * lam * q := by ring
  calc (fracBad M 𝒞).enumerator (fun _ => p)
      ≤ ∑ C ∈ 𝒞, enumerator (C.powersetCard ((C.card + M - 1) / M)) (fun _ => p) :=
        enumerator_biUnion_le 𝒞 (fun C => C.powersetCard ((C.card + M - 1) / M)) fun _ => hp0
    _ ≤ A * (lam * (2 * q)) ^ d / (1 - lam * (2 * q)) := by
        refine sum_cluster_le_geom 𝒞 (by positivity) hA hlam (hmul_eq.symm ▸ hr) ?_ hcount hd
        intro C _
        have henum : enumerator (C.powersetCard ((C.card + M - 1) / M)) (fun _ => p) =
            (C.card.choose ((C.card + M - 1) / M) : ℝ) * p ^ ((C.card + M - 1) / M) := by
          unfold enumerator
          rw [sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.mp hS).2],
            sum_const, card_powersetCard, nsmul_eq_mul]
        rw [henum]
        exact choose_ceil_mul_pow_le hM C.card hp0 hq0 hq1 hpq
    _ = A * (2 * lam * q) ^ d / (1 - 2 * lam * q) := by rw [hmul_eq]

/-- **Abstract Peierls bound for clusters with a fraction `1/M` of faults.** Under local
stochastic noise of rate `p ≤ q^M` (`0 ≤ q ≤ 1`), if the clusters of size `s ≥ d` in `𝒞` number
at most `A λ^s` and `2 λ q < 1`, the probability that some cluster `C ∈ 𝒞` has
`|C| ≤ M |C ∩ Φ|` is at most `A (2 λ q)^d / (1 - 2 λ q)`. -/
theorem prob_exists_fracFaulty_le [Fintype Ω] [DecidableEq Ω] {M : ℕ} (hM : 1 ≤ M)
    {w : Finset Ω → ℝ} {p q A lam : ℝ} {d : ℕ}
    (h : IsLocalStochastic w (fun _ => p)) (𝒞 : Finset (Finset Ω))
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ M) (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hr : 2 * lam * q < 1)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) :
    ∑ Φ with ∃ C ∈ 𝒞, C.card ≤ M * (C ∩ Φ).card, w Φ ≤
      A * (2 * lam * q) ^ d / (1 - 2 * lam * q) := by
  calc ∑ Φ with ∃ C ∈ 𝒞, C.card ≤ M * (C ∩ Φ).card, w Φ
      = ∑ Φ with ¬ (fracBad M 𝒞).Avoiding Φ, w Φ := by
        refine sum_congr ?_ fun _ _ => rfl
        ext Φ
        simp [not_avoiding_fracBad_iff hM]
    _ ≤ (fracBad M 𝒞).enumerator (fun _ => p) := prob_not_avoiding_le h (fracBad M 𝒞)
    _ ≤ A * (2 * lam * q) ^ d / (1 - 2 * lam * q) :=
        enumerator_fracBad_le hM 𝒞 hp0 hq0 hq1 hpq hA hlam hr hcount hd

end BadFamily

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **Graph Peierls bound for clusters with a fraction `1/M` of faults.** In a graph of maximum
degree at most `Δ ≥ 1`, under local stochastic noise of rate `p ≤ q^M` (`0 ≤ q ≤ 1`) with
`2 e Δ q < 1`, the probability that some connected set `C` of size at least `d ≥ 1` has
`|C| ≤ M |C ∩ Φ|` is at most `(|V| / (e Δ)) (2 e Δ q)^d / (1 - 2 e Δ q)`. -/
theorem prob_exists_fracFaulty_connected_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {M Δ d : ℕ} (hM : 1 ≤ M)
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset V → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ M)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ M * (C ∩ Φ).card,
        w Φ ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  have hmul : 2 * (Real.exp 1 * (Δ : ℝ)) * q = 2 * Real.exp 1 * (Δ : ℝ) * q := by ring
  have hsum_eq :
      (∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
          C.card ≤ M * (C ∩ Φ).card, w Φ) =
        ∑ Φ with ∃ C ∈ G.connectedClustersGE d, C.card ≤ M * (C ∩ Φ).card, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and, mem_connectedClustersGE, and_assoc]
  rw [hsum_eq, ← hmul]
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  have hcount : ∀ s, d ≤ s →
      (#((G.connectedClustersGE d).filter fun C => C.card = s) : ℝ) ≤
        (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s := by
    intro s hds
    have hfilt : ((G.connectedClustersGE d).filter fun C => C.card = s) =
        Finset.univ.filter fun C : Finset V => C.card = s ∧ G.IsConnectedFinset C := by
      ext C
      simp only [mem_filter, mem_connectedClustersGE, mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hconn⟩, hcard⟩
        exact ⟨hcard, hconn⟩
      · rintro ⟨hcard, hconn⟩
        exact ⟨⟨hcard.symm ▸ hds, hconn⟩, hcard⟩
    rw [hfilt]
    have hpow :
        (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s =
          (Fintype.card V : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
      have hs1 : 1 ≤ s := le_trans hd1 hds
      conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ']
      field_simp
    rw [hpow]
    exact G.card_connectedFinset_le hΔ s
  exact BadFamily.prob_exists_fracFaulty_le hM h (G.connectedClustersGE d) hp0 hq0 hq1 hpq
    (by positivity) (by positivity) (hmul.symm ▸ hr) hcount
    (fun C hC => (mem_connectedClustersGE.1 hC).1)

end SimpleGraph

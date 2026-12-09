/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# α-percolation under local stochastic noise

Fawzi, Grospellier and Leverrier analyse the small-set-flip decoder of quantum expander codes
through a variant of site percolation. A set `X` of vertices is an *`α`-subset* of a set `E` if
`|X ∩ E| ≥ α |X|`, and `MaxConn_α(E)` is the largest size of a connected `α`-subset of `E`
(FGL, arXiv:1711.08351v2, Definition 9, line 439; arXiv:1808.03821v1, Definition 13
(`def:alpha`), line 808). Their α-percolation theorem bounds the probability that a local
stochastic random set `E` has a connected `α`-subset of at least `t` vertices
(arXiv:1711.08351v2, Theorem 12 (`thm:percolation`), lines 505–570; arXiv:1808.03821v1,
Lemma 20 (`lem:perco`), line 928).

**The argument** (arXiv:1711.08351v2, proof of Theorem 12). By the union bound over connected
sets `X` of `s ≥ t` vertices and over the subsets `Y ⊆ X` with `|Y| ≥ α s` (the event
`Y ⊆ E` has probability at most `p ^ |Y|`), the probability is at most
`∑_{s ≥ t} |𝒞_s| ∑_{m ≥ α s} C(s, m) p ^ m`. The inner sum is at most `(2 ^ {h(α)} p ^ α) ^ s`,
where `2 ^ {h(α)} = α ^ {-α} (1 - α) ^ {-(1 - α)} = exp (binEntropy α)`: this is the Chernoff
bound `∑_{m ≥ α s} C(s, m) p ^ m ≤ x ^ {-α s} (1 + p x) ^ s` at `x = α / ((1 - α) p)`
(`sum_powerset_alphaSubset_le`). The source reaches the same rate through `C(s, m) ≤ 2 ^ {s h(m/s)}`
and the monotonicity of `h(x)/x`, which costs it the extra factor `1 / (1 - 2 ^ {h(α)/α} p)`.

**Scope restriction (threshold constant):** the number of connected sets of `s`
vertices is bounded here by `|V| (e Δ) ^ (s - 1)` (`SimpleGraph.card_connectedFinset_le`), not by
the source's `|V| K(d) ^ s` with `K(d) = (d - 1) (1 + 1/(d - 2)) ^ (d - 2)` (Corollary 28; the
proof of Theorem 12 prints the first factor as `d - 2`). Since `(1 + 1/(d-2)) ^ (d-2) < e`, the
threshold proved here, `p_α = (exp (-binEntropy α) / (e Δ)) ^ (1/α)`, is below the source's
`p_ls`; the form of the bound, `C |V| (p / p_α) ^ {α t}`, is the source's. The sharper bound of
Theorem 12 for independent noise (eq. (`eq:probiid`)) is not stated. Recorded in
`docs/paper-gaps/fgl17_alpha_percolation.tex`.

## Main definitions

* `IsAlphaSubset α E X`: `α |X| ≤ |X ∩ E|`.
* `SimpleGraph.maxConnAlpha G α E`: the largest size of a connected `α`-subset of `E`.
* `SimpleGraph.alphaThreshold Δ α`: the threshold `(exp (-binEntropy α) / (e Δ)) ^ (1/α)`.

## Main statements

* `IsAlphaSubset.union_of_card_le`: FGL18 Lemma 14.
* `SimpleGraph.le_maxConnAlpha_iff`: `t ≤ MaxConn_α(E)` for `t ≥ 1` exactly when some connected
  `α`-subset of `E` has at least `t` vertices.
* `sum_powerset_alphaSubset_le`: the Chernoff bound on the `α`-subsets of one cluster.
* `SimpleGraph.prob_maxConnAlpha_ge_le`: the bound
  `|V| / (e Δ) · (e Δ λ) ^ t / (1 - e Δ λ)`, `λ = exp (binEntropy α) p ^ α`.
* `SimpleGraph.prob_maxConnAlpha_ge_le_threshold`: **FGL17 Theorem 12** (local stochastic part)
  in the source's form `C |V| (p / p_α) ^ {α t}` for `p < p_α`.
* `SimpleGraph.exists_alphaPercolation_threshold`: **FGL18 Lemma 20**: for every `α ∈ (0, 1]`
  and degree bound there is a threshold `p_th > 0`, and for `p < p_th` a constant `C`, with
  `P[MaxConn_α(E) ≥ t] ≤ C |V| (p / p_th) ^ {α t}` for every graph, every local stochastic `E`
  and every `t ≥ 1`.
-/

open Finset

variable {V : Type*}

/-- `X` is an **`α`-subset** of `E`: `|X ∩ E| ≥ α |X|` (FGL, arXiv:1711.08351v2, Definition 9,
line 439; arXiv:1808.03821v1, Definition 13, line 808). -/
def IsAlphaSubset [DecidableEq V] (α : ℝ) (E X : Finset V) : Prop :=
  α * (X.card : ℝ) ≤ ((X ∩ E).card : ℝ)

/-- **The union with a smaller set halves the density** (FGL, arXiv:1808.03821v1, Lemma 14
(`lem:cup alpha subset`), lines 818–829). If `X₁` is an `α`-subset of `E`, `α ≥ 0`, and
`|X₂| ≤ |X₁|`, then `X₁ ∪ X₂` is an `α/2`-subset of `E`. -/
theorem IsAlphaSubset.union_of_card_le [DecidableEq V] {α : ℝ} {E X₁ X₂ : Finset V}
    (hα : 0 ≤ α) (h : IsAlphaSubset α E X₁) (hcard : X₂.card ≤ X₁.card) :
    IsAlphaSubset (α / 2) E (X₁ ∪ X₂) := by
  unfold IsAlphaSubset at h ⊢
  have h1 : ((X₁ ∪ X₂).card : ℝ) ≤ X₁.card + X₂.card := by exact_mod_cast card_union_le _ _
  have h2 : (X₂.card : ℝ) ≤ X₁.card := by exact_mod_cast hcard
  have h3 : ((X₁ ∩ E).card : ℝ) ≤ ((X₁ ∪ X₂) ∩ E).card := by
    exact_mod_cast card_le_card (inter_subset_inter_right subset_union_left)
  nlinarith

namespace SimpleGraph

/-- **`MaxConn_α(E)`**: the largest size of a connected `α`-subset of `E`, and `0` if there is
none (FGL, arXiv:1711.08351v2, Definition 9, line 439; arXiv:1808.03821v1, Definition 13,
line 808). -/
noncomputable def maxConnAlpha [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : ℝ)
    (E : Finset V) : ℕ := by
  classical
  exact (univ.filter fun X : Finset V => G.IsConnectedFinset X ∧ IsAlphaSubset α E X).sup card

/-- For `t ≥ 1`, `MaxConn_α(E) ≥ t` exactly when some connected `α`-subset of `E` has at least
`t` vertices (FGL, arXiv:1711.08351v2, proof of Theorem 12, line 536). -/
theorem le_maxConnAlpha_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : ℝ)
    (E : Finset V) {t : ℕ} (ht : 1 ≤ t) :
    t ≤ G.maxConnAlpha α E ↔
      ∃ X : Finset V, t ≤ X.card ∧ G.IsConnectedFinset X ∧ IsAlphaSubset α E X := by
  classical
  unfold maxConnAlpha
  rw [Finset.le_sup_iff (show (⊥ : ℕ) < t from ht)]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨X, ⟨hc, ha⟩, hX⟩
    exact ⟨X, hX, hc, ha⟩
  · rintro ⟨X, hX, hc, ha⟩
    exact ⟨X, ⟨hc, ha⟩, hX⟩

end SimpleGraph

/-- `exp (binEntropy α) = 2 ^ {h₂(α)}` written through the Chernoff parameter: for
`0 < α < 1`, `p > 0` and `x = α / ((1 - α) p)`, `(1 + p x) / x ^ α = exp (binEntropy α) p ^ α`
(FGL, arXiv:1711.08351v2, proof of Theorem 12, line 552: the rate `2 ^ {h(α)} p ^ α`). -/
theorem one_add_mul_div_rpow_eq {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 0 < p) :
    (1 + p * (α / ((1 - α) * p))) / (α / ((1 - α) * p)) ^ α =
      Real.exp (Real.binEntropy α) * p ^ α := by
  have h1α : 0 < 1 - α := by linarith
  have hx : 0 < α / ((1 - α) * p) := by positivity
  have hnum : 1 + p * (α / ((1 - α) * p)) = Real.exp (-Real.log (1 - α)) := by
    rw [Real.exp_neg, Real.exp_log h1α]
    field_simp
    ring
  have hlogx : Real.log (α / ((1 - α) * p)) = Real.log α - Real.log (1 - α) - Real.log p := by
    rw [Real.log_div hα0.ne' (by positivity), Real.log_mul h1α.ne' hp.ne']
    ring
  rw [hnum, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hp, ← Real.exp_sub, Real.binEntropy,
    ← Real.exp_add, Real.log_inv, Real.log_inv, hlogx]
  congr 1
  ring

/-- **The Chernoff bound on the `α`-subsets of one cluster** (FGL, arXiv:1711.08351v2, proof of
Theorem 12, lines 540–556). For `0 < α ≤ 1` and `p ≥ 0` with `exp (binEntropy α) p ^ α ≤ 1`,
the subsets `Y ⊆ C` with `|Y| ≥ α |C|` have total weight
`∑ p ^ |Y| ≤ (exp (binEntropy α) p ^ α) ^ |C|`. -/
theorem sum_powerset_alphaSubset_le (C : Finset V) {α p : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hp : 0 ≤ p) (hlam : Real.exp (Real.binEntropy α) * p ^ α ≤ 1) :
    ∑ S ∈ C.powerset.filter (fun S => α * (C.card : ℝ) ≤ S.card), p ^ S.card ≤
      (Real.exp (Real.binEntropy α) * p ^ α) ^ C.card := by
  rcases hα1.lt_or_eq with hα1 | rfl
  · rcases hp.lt_or_eq with hp | rfl
    · set x := α / ((1 - α) * p) with hxdef
      have h1α : 0 < 1 - α := by linarith
      have hx : 0 < x := by positivity
      have hkey := one_add_mul_div_rpow_eq hα0 hα1 hp
      rw [← hxdef] at hkey
      have hx1 : 1 ≤ x := by
        by_contra hlt
        rw [not_le] at hlt
        have h1 : 1 < x ^ (-α) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx hlt (by linarith)
        have h2 : 1 ≤ 1 + p * x := by nlinarith
        have h3 : (1 + p * x) / x ^ α = (1 + p * x) * x ^ (-α) := by
          rw [Real.rpow_neg hx.le, div_eq_mul_inv]
        have : 1 < (1 + p * x) / x ^ α := by rw [h3]; nlinarith
        linarith
      have hterm : ∀ S ∈ C.powerset.filter (fun S => α * (C.card : ℝ) ≤ S.card),
          p ^ S.card ≤ (p * x) ^ S.card / (x ^ α) ^ C.card := by
        intro S hS
        have hSα := (mem_filter.mp hS).2
        have hone : 1 ≤ x ^ ((S.card : ℝ) - α * C.card) :=
          Real.one_le_rpow hx1 (by linarith)
        have heq : x ^ ((S.card : ℝ) - α * C.card) = x ^ S.card / (x ^ α) ^ C.card := by
          rw [Real.rpow_sub hx, Real.rpow_natCast, Real.rpow_mul_natCast hx.le]
        calc p ^ S.card ≤ p ^ S.card * x ^ ((S.card : ℝ) - α * C.card) :=
              le_mul_of_one_le_right (pow_nonneg hp.le _) hone
          _ = (p * x) ^ S.card / (x ^ α) ^ C.card := by rw [heq, mul_pow, mul_div_assoc]
      calc _ ≤ ∑ S ∈ C.powerset.filter (fun S => α * (C.card : ℝ) ≤ S.card),
            (p * x) ^ S.card / (x ^ α) ^ C.card := sum_le_sum hterm
        _ ≤ ∑ S ∈ C.powerset, (p * x) ^ S.card / (x ^ α) ^ C.card :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (1 + p * x) ^ C.card / (x ^ α) ^ C.card := by
            rw [← sum_div]
            congr 1
            have := Finset.sum_pow_mul_eq_add_pow (p * x) 1 C
            simp only [one_pow, mul_one] at this
            rw [this, add_comm]
        _ = _ := by rw [← div_pow, hkey]
    · rw [Real.zero_rpow hα0.ne', mul_zero]
      rcases Nat.eq_zero_or_pos C.card with hC | hC
      · rw [card_eq_zero.mp hC]
        simp
      · rw [zero_pow hC.ne']
        refine (sum_eq_zero fun S hS => ?_).le
        have hSα := (mem_filter.mp hS).2
        have : 0 < S.card := by
          have : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hSα
          exact_mod_cast this
        exact zero_pow this.ne'
  · simp only [Real.binEntropy_one, Real.exp_zero, Real.rpow_one, one_mul]
    calc _ ≤ ∑ S ∈ ({C} : Finset (Finset V)), p ^ S.card := by
          refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => by positivity
          obtain ⟨hSC, hcard⟩ := mem_filter.mp hS
          exact mem_singleton.mpr
            (eq_of_subset_of_card_le (mem_powerset.mp hSC) (by exact_mod_cast hcard))
      _ = _ := sum_singleton _ _

namespace SimpleGraph

variable [Fintype V] [DecidableEq V]

/-- **α-percolation, rate form** (FGL, arXiv:1711.08351v2, Theorem 12, local stochastic part,
proof at lines 533–568; arXiv:1808.03821v1, Lemma 20). In a graph `G` of maximum degree at most
`Δ ≥ 1`, let `E` be a local stochastic random set of rate `p` and `0 < α ≤ 1`. With
`λ = exp (binEntropy α) p ^ α` (that is `2 ^ {h(α)} p ^ α`) and `e Δ λ < 1`, for every `t ≥ 1`,
`P[MaxConn_α(E) ≥ t] ≤ |V| / (e Δ) · (e Δ λ) ^ t / (1 - e Δ λ)`, with `e Δ` in place of the
source's `K(d)`. -/
theorem prob_maxConnAlpha_ge_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ t : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (ht : 1 ≤ t)
    {w : Finset V → ℝ} {p α : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hα0 : 0 < α)
    (hα1 : α ≤ 1)
    (hr : Real.exp 1 * Δ * (Real.exp (Real.binEntropy α) * p ^ α) < 1) :
    ∑ E with t ≤ G.maxConnAlpha α E, w E ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * Δ) *
        (Real.exp 1 * Δ * (Real.exp (Real.binEntropy α) * p ^ α)) ^ t /
        (1 - Real.exp 1 * Δ * (Real.exp (Real.binEntropy α) * p ^ α)) := by
  classical
  set lam := Real.exp (Real.binEntropy α) * p ^ α with hlam
  have hp : 0 ≤ p ∨ IsEmpty V := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · exact Or.inr hV
    · exact Or.inl (h.rate_nonneg v)
  rcases hp with hp | hV
  · have hlam0 : 0 ≤ lam := by positivity
    have hlam1 : lam ≤ 1 := by
      have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have : lam ≤ Real.exp 1 * Δ * lam := le_mul_of_one_le_left hlam0 (by nlinarith)
      linarith
    let 𝒮 : Finset (Finset V) := (G.connectedClustersGE t).biUnion fun C =>
      C.powerset.filter fun S => α * (C.card : ℝ) ≤ S.card
    calc ∑ E with t ≤ G.maxConnAlpha α E, w E ≤ ∑ S ∈ 𝒮, ∏ _v ∈ S, p := by
          refine h.sum_le_sum_of_exists_subset _ _ fun E hE => ?_
          obtain ⟨X, hX, hc, ha⟩ := (G.le_maxConnAlpha_iff α E ht).mp hE
          refine ⟨X ∩ E, mem_biUnion.mpr ⟨X, mem_connectedClustersGE.mpr ⟨hX, hc⟩, ?_⟩,
            inter_subset_right⟩
          exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, ha⟩
      _ ≤ ∑ C ∈ G.connectedClustersGE t, BadFamily.enumerator
            (C.powerset.filter fun S => α * (C.card : ℝ) ≤ S.card) (fun _ => p) :=
          BadFamily.enumerator_biUnion_le _ _ fun _ => hp
      _ ≤ _ := by
          refine G.sum_connectedClustersGE_le hΔ hΔ1 ht hlam0 hr fun C _ => ?_
          unfold BadFamily.enumerator
          simp only [prod_const]
          exact sum_powerset_alphaSubset_le C hα0 hα1 hp hlam1
  · have hsum : ∑ E with t ≤ G.maxConnAlpha α E, w E = 0 := by
      refine sum_eq_zero fun E hE => ?_
      obtain ⟨X, hX, -, -⟩ := (G.le_maxConnAlpha_iff α E ht).mp (mem_filter.mp hE).2
      rw [eq_empty_of_isEmpty X, card_empty] at hX
      omega
    rw [hsum, Fintype.card_eq_zero, Nat.cast_zero, zero_div, zero_mul, zero_div]

/-- **The α-percolation threshold** `p_α = (exp (-binEntropy α) / (e Δ)) ^ (1/α)`, that is
`(2 ^ {-h(α)} / (e Δ)) ^ {1/α}`: FGL's `p_ls` of arXiv:1711.08351v2, eq. (`eq:pls`), with the
count constant `K(d)` replaced by `e Δ`. -/
noncomputable def alphaThreshold (Δ : ℕ) (α : ℝ) : ℝ :=
  (Real.exp (-Real.binEntropy α) / (Real.exp 1 * Δ)) ^ α⁻¹

theorem alphaThreshold_pos {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (α : ℝ) : 0 < alphaThreshold Δ α := by
  have : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  unfold alphaThreshold
  positivity

/-- `(p / p_α) ^ α = e Δ exp (binEntropy α) p ^ α` for `p ≥ 0`. -/
theorem div_alphaThreshold_rpow {Δ : ℕ} (hΔ1 : 1 ≤ Δ) {α p : ℝ} (hα0 : 0 < α) (hp : 0 ≤ p) :
    (p / alphaThreshold Δ α) ^ α =
      Real.exp 1 * Δ * (Real.exp (Real.binEntropy α) * p ^ α) := by
  have hΔ : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  have hb : 0 ≤ Real.exp (-Real.binEntropy α) / (Real.exp 1 * Δ) := by positivity
  rw [Real.div_rpow hp (alphaThreshold_pos hΔ1 α).le, alphaThreshold,
    Real.rpow_inv_rpow hb hα0.ne', Real.exp_neg]
  field_simp

/-- **FGL17 Theorem 12, local stochastic part** (arXiv:1711.08351v2, eqs. (`eq:pls`),
(`eq:probls`), lines 505–520). In a graph of maximum degree at most `Δ ≥ 1`, for
`α ∈ (0, 1]`, an integer `t ≥ 1` and a local stochastic random set `E` of rate `p < p_α`,
`P[MaxConn_α(E) ≥ t] ≤ C |V| (p / p_α) ^ {α t}` with `1/C = e Δ (1 - (p / p_α) ^ α)`. The
threshold is `p_α = (2 ^ {-h(α)} / (e Δ)) ^ {1/α}`, below the source's
`p_ls = (2 ^ {-h(α)} / K(d)) ^ {1/α}`, `K(d) = (d - 1) (1 + 1/(d - 2)) ^ (d - 2)` (the scope
restriction of the module docstring); the source's constant is
`1/C = (1 - 2 ^ {h(α)/α} p) (1 - (p/p_ls) ^ α)`. -/
theorem prob_maxConnAlpha_ge_le_threshold (G : SimpleGraph V) [DecidableRel G.Adj] {Δ t : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (ht : 1 ≤ t)
    {w : Finset V → ℝ} {p α : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hpth : p < alphaThreshold Δ α) :
    ∑ E with t ≤ G.maxConnAlpha α E, w E ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * Δ * (1 - (p / alphaThreshold Δ α) ^ α)) *
        (p / alphaThreshold Δ α) ^ (α * t) := by
  have hth := alphaThreshold_pos hΔ1 α
  have hq0 : 0 ≤ p / alphaThreshold Δ α := div_nonneg hp0 hth.le
  have hq1 : (p / alphaThreshold Δ α) ^ α < 1 :=
    Real.rpow_lt_one hq0 ((div_lt_one hth).mpr hpth) hα0
  have hr := div_alphaThreshold_rpow hΔ1 hα0 hp0 (p := p)
  have hmain := G.prob_maxConnAlpha_ge_le hΔ hΔ1 ht h hα0 hα1 (hr ▸ hq1)
  rw [← hr] at hmain
  have hpow : (p / alphaThreshold Δ α) ^ (α * t) = ((p / alphaThreshold Δ α) ^ α) ^ t :=
    Real.rpow_mul_natCast hq0 α t
  rw [hpow]
  refine hmain.trans (le_of_eq ?_)
  have h1 : 0 < 1 - (p / alphaThreshold Δ α) ^ α := by linarith
  have hΔ : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  field_simp

/-- **FGL18 Lemma 20 (α-percolation)** (arXiv:1808.03821v1, `lem:perco`, line 928). For every
`α ∈ (0, 1]` and every degree bound `Δ ≥ 1` there is a threshold `p_th > 0` such that for every
`0 ≤ p < p_th` there is a constant `C` with the following property: for every graph of maximum
degree at most `Δ`, every local stochastic random set `E` of rate `p` and every `t ≥ 1`,
`P[MaxConn_α(E) ≥ t] ≤ C |V| (p / p_th) ^ {α t}`. -/
theorem exists_alphaPercolation_threshold {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {Δ : ℕ}
    (hΔ1 : 1 ≤ Δ) :
    ∃ p_th > 0, ∀ p : ℝ, 0 ≤ p → p < p_th → ∃ C : ℝ,
      ∀ (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (G : SimpleGraph Ω) [DecidableRel G.Adj],
        (∀ v, (G.neighborFinset v).card ≤ Δ) → ∀ (w : Finset Ω → ℝ),
        IsLocalStochastic w (fun _ => p) → ∀ t : ℕ, 1 ≤ t →
          ∑ E with t ≤ G.maxConnAlpha α E, w E ≤
            C * Fintype.card Ω * (p / p_th) ^ (α * t) := by
  refine ⟨alphaThreshold Δ α, alphaThreshold_pos hΔ1 α, fun p hp0 hpth => ?_⟩
  refine ⟨1 / (Real.exp 1 * Δ * (1 - (p / alphaThreshold Δ α) ^ α)),
    fun Ω _ _ G _ hΔ w h t ht => ?_⟩
  refine (G.prob_maxConnAlpha_ge_le_threshold hΔ hΔ1 ht h hα0 hα1 hp0 hpth).trans
    (le_of_eq ?_)
  ring

end SimpleGraph

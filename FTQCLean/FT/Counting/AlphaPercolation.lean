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

**Exact threshold constants (`d ≥ 3`) for both local-stochastic and independent noise:** for
`d ≥ 3`, the tight parent-aware DFS bound `SimpleGraph.card_connectedFinset_le_fglK_div`
(`|𝒞_s| ≤ |V| / (d - 2) · K(d)^s`, with `K(d) = (d - 1)(1 + 1 / (d - 2))^(d - 2)`, FGL17 Lemma 27
& Corollary 28) proves both parts of FGL17 Theorem 12 (`arXiv:1711.08351v2`, eqs. `eq:pls`,
`eq:probls`, `eq:probiid`):
* local-stochastic noise (`SimpleGraph.fglAlphaThreshold`,
  `SimpleGraph.prob_maxConnAlpha_ge_le_fglThreshold`): exact threshold
  `p_ls = (2^{-h(α)} / K(d))^{1/α}` with sharper prefactor `|V| / ((d - 2)(1 - (p / p_ls)^α))`;
* independent noise (`iidAlphaRate`, `SimpleGraph.prob_maxConnAlpha_ge_le_iid`,
  `SimpleGraph.existsUnique_fglIIDThreshold`): exact Chernoff–KL rate
  `iidAlphaRate α p = exp(-D(α ‖ p)) = 2^{-D₂(α ‖ p)}`, unique threshold `p_iid ∈ (0, α)` solving
  `K(d) * 2^{-D₂(α ‖ p_iid)} = 1` with `p_ls < p_iid` for `α < 1`, and
  `P[MaxConn_α(E) ≥ t] ≤ |V| / ((d - 2)(1 - K(d) 2^{-D₂(α ‖ p)})) * (K(d) 2^{-D₂(α ‖ p)})^t`.
For `d ≥ 1` (including `d = 1, 2`), `SimpleGraph.prob_maxConnAlpha_ge_le_threshold` retains the
`(e Δ)` threshold `p_α < p_ls`. This resolves `docs/paper-gaps/fgl17_alpha_percolation.tex`.

## Main definitions

* `IsAlphaSubset α E X`: `α |X| ≤ |X ∩ E|`.
* `SimpleGraph.maxConnAlpha G α E`: the largest size of a connected `α`-subset of `E`.
* `SimpleGraph.alphaThreshold Δ α`: the `(e Δ)` threshold `(exp (-binEntropy α) / (e Δ)) ^ (1/α)`.
* `SimpleGraph.fglAlphaThreshold d α`: the exact FGL17 threshold
  `p_ls = (exp (-binEntropy α) / K(d)) ^ (1/α)` with `K(d) = (d - 1)(1 + 1/(d - 2))^(d - 2)`.

## Main statements

* `IsAlphaSubset.union_of_card_le`: FGL18 Lemma 14.
* `SimpleGraph.le_maxConnAlpha_iff`: `t ≤ MaxConn_α(E)` for `t ≥ 1` exactly when some connected
  `α`-subset of `E` has at least `t` vertices.
* `sum_powerset_alphaSubset_le`: the Chernoff bound on the `α`-subsets of one cluster.
* `SimpleGraph.prob_maxConnAlpha_ge_le` and `SimpleGraph.prob_maxConnAlpha_ge_le_threshold`:
  rate and threshold forms for all `Δ ≥ 1` using `|𝒞_s| ≤ |V| (e Δ)^(s - 1)`.
* `SimpleGraph.prob_maxConnAlpha_ge_le_fglK` and
  `SimpleGraph.prob_maxConnAlpha_ge_le_fglThreshold`: **FGL17 Theorem 12 (exact local stochastic
  threshold `p_ls`)** for `d ≥ 3`, with `P[MaxConn_α(E) ≥ t] ≤ |V| / ((d - 2)(1 - (p/p_ls)^α)) ·
  (p / p_ls)^{α t}` for every `0 ≤ p < p_ls`.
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

/-! ### Exact FGL17 Theorem 12 local-stochastic threshold (`p_ls` via `K(d)`) -/

omit [DecidableEq V] in
/-- The connected clusters of size `s ≥ t` in a graph of degree at most `d ≥ 3` number at most
`|V| / (d - 2) * K(d) ^ s`. -/
theorem card_connectedClustersGE_filter_card_le_fglK (G : SimpleGraph V) [DecidableRel G.Adj]
    {d t : ℕ} (hd : 3 ≤ d) (hΔ : ∀ v, (G.neighborFinset v).card ≤ d)
    [DecidablePred G.IsConnectedFinset] {s : ℕ} (hts : t ≤ s) :
    (#((G.connectedClustersGE t).filter fun C => C.card = s) : ℝ) ≤
      (Fintype.card V : ℝ) / ((d - 2 : ℕ) : ℝ) * fglK d ^ s := by
  have hfilt :
      ((G.connectedClustersGE t).filter fun C => C.card = s) =
        Finset.univ.filter fun C : Finset V => C.card = s ∧ G.IsConnectedFinset C := by
    ext C
    simp only [mem_filter, mem_connectedClustersGE, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hconn⟩, hcard⟩
      exact ⟨hcard, hconn⟩
    · rintro ⟨hcard, hconn⟩
      exact ⟨⟨hcard.symm ▸ hts, hconn⟩, hcard⟩
  rw [hfilt]
  exact G.card_connectedFinset_le_fglK_div hd hΔ s

/-- **α-percolation, exact `K(d)` rate form** (FGL17, arXiv:1711.08351v2, Theorem 12, local
stochastic part). In a graph `G` of maximum degree at most `d ≥ 3`, let `E` be a local stochastic
random set of rate `p` and `0 < α ≤ 1`. With `λ = exp (binEntropy α) * p ^ α = 2^{h(α)} p^α` and
`K(d) * λ < 1`, for every `t ≥ 1`,
`P[MaxConn_α(E) ≥ t] ≤ |V| / (d - 2) * (K(d) * λ) ^ t / (1 - K(d) * λ)`. -/
theorem prob_maxConnAlpha_ge_le_fglK (G : SimpleGraph V) [DecidableRel G.Adj] {d t : ℕ}
    (hd : 3 ≤ d) (hΔ : ∀ v, (G.neighborFinset v).card ≤ d) (ht : 1 ≤ t)
    {w : Finset V → ℝ} {p α : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hα0 : 0 < α)
    (hα1 : α ≤ 1)
    (hr : fglK d * (Real.exp (Real.binEntropy α) * p ^ α) < 1) :
    ∑ E with t ≤ G.maxConnAlpha α E, w E ≤
      (Fintype.card V : ℝ) / ((d - 2 : ℕ) : ℝ) *
        (fglK d * (Real.exp (Real.binEntropy α) * p ^ α)) ^ t /
        (1 - fglK d * (Real.exp (Real.binEntropy α) * p ^ α)) := by
  classical
  set lam := Real.exp (Real.binEntropy α) * p ^ α with hlam
  have hK1 : (1 : ℝ) ≤ fglK d := by
    unfold fglK
    have h1 : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d - 1 by omega)
    have h2 : (1 : ℝ) ≤ (1 + 1 / ((d - 2 : ℕ) : ℝ)) ^ (d - 2) :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    nlinarith
  have hp : 0 ≤ p ∨ IsEmpty V := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · exact Or.inr hV
    · exact Or.inl (h.rate_nonneg v)
  rcases hp with hp | hV
  · have hlam0 : 0 ≤ lam := by positivity
    have hlam1 : lam ≤ 1 := by
      have : lam ≤ fglK d * lam := le_mul_of_one_le_left hlam0 hK1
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
          have hK0 : 0 ≤ fglK d := (fglK_pos hd).le
          have hA0 : 0 ≤ (Fintype.card V : ℝ) / ((d - 2 : ℕ) : ℝ) := by positivity
          refine BadFamily.sum_cluster_le_geom (G.connectedClustersGE t) hlam0 hA0 hK0 hr
            (fun C _ => ?_)
            (fun _ hs => G.card_connectedClustersGE_filter_card_le_fglK hd hΔ hs)
            (fun _ hC => (mem_connectedClustersGE.mp hC).1)
          unfold BadFamily.enumerator
          simp only [prod_const]
          exact sum_powerset_alphaSubset_le C hα0 hα1 hp hlam1
  · have hsum : ∑ E with t ≤ G.maxConnAlpha α E, w E = 0 := by
      refine sum_eq_zero fun E hE => ?_
      obtain ⟨X, hX, -, -⟩ := (G.le_maxConnAlpha_iff α E ht).mp (mem_filter.mp hE).2
      rw [eq_empty_of_isEmpty X, card_empty] at hX
      omega
    rw [hsum, Fintype.card_eq_zero, Nat.cast_zero, zero_div, zero_mul, zero_div]

/-- **The exact FGL17 α-percolation threshold**
`p_ls = (exp (-binEntropy α) / K(d)) ^ (1 / α) = (2 ^ {-h(α)} / K(d)) ^ (1 / α)`
with `K(d) = (d - 1) (1 + 1 / (d - 2)) ^ (d - 2)` (FGL17, arXiv:1711.08351v2, Theorem 12,
eq. (`eq:pls`)). -/
noncomputable def fglAlphaThreshold (d : ℕ) (α : ℝ) : ℝ :=
  (Real.exp (-Real.binEntropy α) / fglK d) ^ α⁻¹

theorem fglAlphaThreshold_pos {d : ℕ} (hd : 3 ≤ d) (α : ℝ) : 0 < fglAlphaThreshold d α := by
  have := fglK_pos hd
  unfold fglAlphaThreshold
  positivity

/-- The exact FGL17 threshold strictly improves upon the `(e d)` threshold for `d ≥ 3, α > 0`. -/
theorem alphaThreshold_lt_fglAlphaThreshold {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) :
    alphaThreshold d α < fglAlphaThreshold d α := by
  unfold alphaThreshold fglAlphaThreshold
  have hK := fglK_pos hd
  have hlt := fglK_lt_exp_mul hd
  have hexp : 0 < Real.exp (-Real.binEntropy α) := Real.exp_pos _
  have hdiv : Real.exp (-Real.binEntropy α) / (Real.exp 1 * d) <
      Real.exp (-Real.binEntropy α) / fglK d :=
    div_lt_div_of_pos_left hexp hK hlt
  exact Real.rpow_lt_rpow (by positivity) hdiv (inv_pos.2 hα0)

/-- `(p / p_ls) ^ α = K(d) * exp (binEntropy α) * p ^ α` for `d ≥ 3`, `α > 0`, `p ≥ 0`. -/
theorem div_fglAlphaThreshold_rpow {d : ℕ} (hd : 3 ≤ d) {α p : ℝ} (hα0 : 0 < α) (hp : 0 ≤ p) :
    (p / fglAlphaThreshold d α) ^ α =
      fglK d * (Real.exp (Real.binEntropy α) * p ^ α) := by
  have hK := fglK_pos hd
  have hb : 0 ≤ Real.exp (-Real.binEntropy α) / fglK d := by positivity
  rw [Real.div_rpow hp (fglAlphaThreshold_pos hd α).le, fglAlphaThreshold,
    Real.rpow_inv_rpow hb hα0.ne', Real.exp_neg]
  field_simp

/-- **FGL17 Theorem 12, exact local stochastic threshold `p_ls`**
(Fawzi–Grospellier–Leverrier, arXiv:1711.08351v2, Theorem 12, eqs. (`eq:pls`), (`eq:probls`)).
In a graph of maximum degree at most `d ≥ 3`, for `α ∈ (0, 1]`, an integer `t ≥ 1`, and a local
stochastic random set `E` of rate `0 ≤ p < p_ls = (2^{-h(α)} / K(d))^{1/α}`,
`P[MaxConn_α(E) ≥ t] ≤ |V| / ((d - 2) * (1 - (p / p_ls) ^ α)) * (p / p_ls) ^ (α * t)`.
Since `d - 2 ≥ 1`, this matches FGL17's exact threshold `p_ls` with a sharper constant than
`1 / ((1 - 2^{h(α)/α} p) * (1 - (p / p_ls)^α))`. -/
theorem prob_maxConnAlpha_ge_le_fglThreshold (G : SimpleGraph V) [DecidableRel G.Adj] {d t : ℕ}
    (hd : 3 ≤ d) (hΔ : ∀ v, (G.neighborFinset v).card ≤ d) (ht : 1 ≤ t)
    {w : Finset V → ℝ} {p α : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hpth : p < fglAlphaThreshold d α) :
    ∑ E with t ≤ G.maxConnAlpha α E, w E ≤
      (Fintype.card V : ℝ) / (((d - 2 : ℕ) : ℝ) * (1 - (p / fglAlphaThreshold d α) ^ α)) *
        (p / fglAlphaThreshold d α) ^ (α * t) := by
  have hth := fglAlphaThreshold_pos hd α
  have hq0 : 0 ≤ p / fglAlphaThreshold d α := div_nonneg hp0 hth.le
  have hq1 : (p / fglAlphaThreshold d α) ^ α < 1 :=
    Real.rpow_lt_one hq0 ((div_lt_one hth).mpr hpth) hα0
  have hr := div_fglAlphaThreshold_rpow hd hα0 hp0 (p := p)
  have hmain := G.prob_maxConnAlpha_ge_le_fglK hd hΔ ht h hα0 hα1 (hr ▸ hq1)
  rw [← hr] at hmain
  have hpow : (p / fglAlphaThreshold d α) ^ (α * t) = ((p / fglAlphaThreshold d α) ^ α) ^ t :=
    Real.rpow_mul_natCast hq0 α t
  rw [hpow]
  refine hmain.trans (le_of_eq ?_)
  have h1 : 0 < 1 - (p / fglAlphaThreshold d α) ^ α := by linarith
  have hd2 : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  field_simp

end SimpleGraph

/-! ### Exact FGL17 Theorem 12 independent-noise bound (`eq:probiid`) -/

/-- Binary relative entropy (KL divergence in nats):
`D(α ‖ p) = α log (α / p) + (1 - α) log ((1 - α) / (1 - p))`. -/
noncomputable def binKL (α p : ℝ) : ℝ :=
  α * Real.log (α / p) + (1 - α) * Real.log ((1 - α) / (1 - p))

/-- The exact Chernoff–Hoeffding per-vertex rate `exp(h(α)) p^α (1 - p)^{1 - α}` for i.i.d.
`α`-subsets, equal to `exp(-D(α ‖ p)) = 2^{-D₂(α ‖ p)}` for `0 < p < 1`, `0 < α < 1`, to `p` at
`α = 1`, and to `0` at `p = 0` (`α > 0`). -/
noncomputable def iidAlphaRate (α p : ℝ) : ℝ :=
  Real.exp (Real.binEntropy α) * p ^ α * (1 - p) ^ (1 - α)

theorem iidAlphaRate_nonneg {α p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ iidAlphaRate α p := by
  unfold iidAlphaRate
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem iidAlphaRate_pos {α p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < iidAlphaRate α p := by
  unfold iidAlphaRate
  have : 0 < 1 - p := by linarith
  positivity

theorem iidAlphaRate_one (p : ℝ) : iidAlphaRate 1 p = p := by
  simp [iidAlphaRate]

theorem iidAlphaRate_zero {α : ℝ} (hα0 : 0 < α) : iidAlphaRate α 0 = 0 := by
  simp [iidAlphaRate, Real.zero_rpow hα0.ne']

theorem iidAlphaRate_eq_exp_neg_binKL {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    iidAlphaRate α p = Real.exp (-binKL α p) := by
  have h1α : 0 < 1 - α := by linarith
  have h1p : 0 < 1 - p := by linarith
  unfold iidAlphaRate binKL
  rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos h1p, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.binEntropy, Real.log_inv, Real.log_inv, Real.log_div hα0.ne' hp0.ne',
    Real.log_div h1α.ne' h1p.ne']
  ring

theorem iidAlphaRate_self {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    iidAlphaRate α α = 1 := by
  rcases hα1.lt_or_eq with hα1 | rfl
  · rw [iidAlphaRate_eq_exp_neg_binKL hα0 hα1 hα0 hα1]
    simp [binKL, div_self hα0.ne', div_self (sub_pos.2 hα1).ne']
  · simp [iidAlphaRate_one]

/-- Chernoff parameter identity for independent noise: for `0 < α < 1`, `0 < p < 1`, and
`x = α (1 - p) / ((1 - α) p)`, `(p x + (1 - p)) / x ^ α = iidAlphaRate α p`. -/
theorem iid_chernoff_param_eq {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (p * (α * (1 - p) / ((1 - α) * p)) + (1 - p)) /
        (α * (1 - p) / ((1 - α) * p)) ^ α =
      iidAlphaRate α p := by
  have h1α : 0 < 1 - α := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hx : 0 < α * (1 - p) / ((1 - α) * p) := by positivity
  have hnum : p * (α * (1 - p) / ((1 - α) * p)) + (1 - p) = (1 - p) / (1 - α) := by
    field_simp
    ring
  rw [hnum, iidAlphaRate_eq_exp_neg_binKL hα0 hα1 hp0 hp1,
    Real.rpow_def_of_pos hx, ← Real.exp_log (div_pos h1p h1α), ← Real.exp_sub]
  congr 1
  rw [binKL, Real.log_div h1p.ne' h1α.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul hα0.ne' h1p.ne', Real.log_mul h1α.ne' hp0.ne',
    Real.log_div hα0.ne' hp0.ne', Real.log_div h1α.ne' h1p.ne']
  ring

/-- **Binomial Chernoff–Hoeffding bound for `α`-subsets of a fixed cluster**
(FGL17, `arXiv:1711.08351v2`, proof of Theorem 12, i.i.d. case). For `0 < α ≤ 1` and
`0 ≤ p ≤ α`, the binomial tail `∑_{S ⊆ C, |S| ≥ α|C|} p^{|S|} (1 - p)^{|C| - |S|}` is at most
`(iidAlphaRate α p)^{|C|} = exp(-|C| D(α ‖ p))`. -/
theorem sum_powerset_alphaSubset_iid_le (C : Finset V) {α p : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hp0 : 0 ≤ p) (hpα : p ≤ α) :
    ∑ S ∈ C.powerset.filter (fun S => α * (C.card : ℝ) ≤ S.card),
        p ^ S.card * (1 - p) ^ (C.card - S.card) ≤
      (iidAlphaRate α p) ^ C.card := by
  rcases hα1.lt_or_eq with hα1 | rfl
  · rcases hp0.lt_or_eq with hp0 | rfl
    · have hp1 : p < 1 := lt_of_le_of_lt hpα hα1
      have h1α : 0 < 1 - α := by linarith
      have h1p : 0 < 1 - p := by linarith
      set x := α * (1 - p) / ((1 - α) * p) with hxdef
      have hx : 0 < x := by positivity
      have hx1 : 1 ≤ x := by
        rw [hxdef, one_le_div (by positivity)]
        nlinarith
      have hkey := iid_chernoff_param_eq hα0 hα1 hp0 hp1
      rw [← hxdef] at hkey
      have hterm : ∀ S ∈ C.powerset.filter (fun S => α * (C.card : ℝ) ≤ S.card),
          p ^ S.card * (1 - p) ^ (C.card - S.card) ≤
            (p * x) ^ S.card * (1 - p) ^ (C.card - S.card) / (x ^ α) ^ C.card := by
        intro S hS
        have hSα := (mem_filter.mp hS).2
        have hone : 1 ≤ x ^ ((S.card : ℝ) - α * C.card) :=
          Real.one_le_rpow hx1 (by linarith)
        have heq : x ^ ((S.card : ℝ) - α * C.card) = x ^ S.card / (x ^ α) ^ C.card := by
          rw [Real.rpow_sub hx, Real.rpow_natCast, Real.rpow_mul_natCast hx.le]
        calc p ^ S.card * (1 - p) ^ (C.card - S.card)
            ≤ (p ^ S.card * (1 - p) ^ (C.card - S.card)) * x ^ ((S.card : ℝ) - α * C.card) :=
              le_mul_of_one_le_right (by positivity) hone
          _ = (p * x) ^ S.card * (1 - p) ^ (C.card - S.card) / (x ^ α) ^ C.card := by
              rw [heq, mul_pow]; ring
      calc _ ≤ ∑ S ∈ C.powerset.filter (fun S => α * (C.card : ℝ) ≤ S.card),
            (p * x) ^ S.card * (1 - p) ^ (C.card - S.card) / (x ^ α) ^ C.card :=
            sum_le_sum hterm
        _ ≤ ∑ S ∈ C.powerset,
            (p * x) ^ S.card * (1 - p) ^ (C.card - S.card) / (x ^ α) ^ C.card :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (p * x + (1 - p)) ^ C.card / (x ^ α) ^ C.card := by
            rw [← sum_div, Finset.sum_pow_mul_eq_add_pow]
        _ = _ := by rw [← div_pow, hkey]
    · rw [iidAlphaRate_zero hα0]
      rcases Nat.eq_zero_or_pos C.card with hC | hC
      · rw [card_eq_zero.mp hC]; simp
      · rw [zero_pow hC.ne']
        refine (sum_eq_zero fun S hS => ?_).le
        have hSα := (mem_filter.mp hS).2
        have hpos : 0 < S.card := by
          have : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hSα
          exact_mod_cast this
        rw [zero_pow hpos.ne', zero_mul]
  · rw [iidAlphaRate_one]
    calc _ ≤ ∑ S ∈ ({C} : Finset (Finset V)), p ^ S.card * (1 - p) ^ (C.card - S.card) := by
          refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => ?_
          · obtain ⟨hSC, hcard⟩ := mem_filter.mp hS
            rw [one_mul] at hcard
            exact mem_singleton.mpr
              (eq_of_subset_of_card_le (mem_powerset.mp hSC) (by exact_mod_cast hcard))
          · have : 0 ≤ 1 - p := by linarith
            positivity
      _ = p ^ C.card := by simp

/-- Marginalization of the uniform product measure `faultWeight (fun _ => p)` onto a subset
`C : Finset V`: the probability of any event depending only on `C ∩ E` is the exact binomial
sum over subsets `S ⊆ C`. -/
theorem sum_faultWeight_filter_inter [Fintype V] [DecidableEq V] (C : Finset V)
    (P : Finset V → Prop) [DecidablePred P] (p : ℝ) :
    ∑ E with P (C ∩ E), faultWeight (fun _ => p) E =
      ∑ S ∈ C.powerset.filter P, p ^ S.card * (1 - p) ^ (C.card - S.card) := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := univ.filter fun E : Finset V => P (C ∩ E))
    (t := C.powerset.filter P)
    (g := fun E => C ∩ E)
    (f := faultWeight (fun _ => p))
    (fun E hE => mem_filter.2 ⟨mem_powerset.2 inter_subset_left, (mem_filter.1 hE).2⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSC : S ⊆ C := mem_powerset.1 (mem_filter.1 hS).1
  have hPS : P S := (mem_filter.1 hS).2
  have himg : (univ.filter fun E : Finset V => P (C ∩ E)).filter (fun E => C ∩ E = S) =
      Cᶜ.powerset.image (fun R => S ∪ R) := by
    ext E
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · rintro ⟨_, hEq⟩
      refine ⟨E \ C, fun x hx => mem_compl.2 (mem_sdiff.1 hx).2, ?_⟩
      rw [← hEq]
      ext x
      by_cases hx : x ∈ C <;> simp [hx]
    · rintro ⟨R, hRC, rfl⟩
      have hCE : C ∩ (S ∪ R) = S := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hxC, hxS | hxR⟩
          · exact hxS
          · exact absurd hxC (mem_compl.1 (hRC hxR))
        · intro hxS
          exact ⟨hSC hxS, Or.inl hxS⟩
      exact ⟨hCE.symm ▸ hPS, hCE⟩
  rw [himg, Finset.sum_image]
  · calc ∑ R ∈ Cᶜ.powerset, faultWeight (fun _ => p) (S ∪ R)
        = ∑ R ∈ Cᶜ.powerset,
            (p ^ S.card * (1 - p) ^ (C.card - S.card)) *
              (p ^ R.card * (1 - p) ^ (Cᶜ.card - R.card)) := by
          refine Finset.sum_congr rfl fun R hR => ?_
          have hRC : R ⊆ Cᶜ := mem_powerset.1 hR
          have hdisj : Disjoint S R := disjoint_left.2 fun x hxS hxR =>
            mem_compl.1 (hRC hxR) (hSC hxS)
          have hcompl : (S ∪ R)ᶜ = (C \ S) ∪ (Cᶜ \ R) := by
            ext x
            by_cases hxC : x ∈ C
            · simp [hxC, show x ∉ R from fun h => mem_compl.1 (hRC h) hxC]
            · simp [hxC, show x ∉ S from fun h => hxC (hSC h)]
          have hdisj2 : Disjoint (C \ S) (Cᶜ \ R) := disjoint_left.2 fun x h1 h2 =>
            mem_compl.1 (mem_sdiff.1 h2).1 (mem_sdiff.1 h1).1
          unfold faultWeight
          rw [prod_const, prod_const, card_union_of_disjoint hdisj, hcompl,
            card_union_of_disjoint hdisj2, card_sdiff_of_subset hSC, card_sdiff_of_subset hRC,
            pow_add, pow_add]
          ring
      _ = (p ^ S.card * (1 - p) ^ (C.card - S.card)) *
            ∑ R ∈ Cᶜ.powerset, p ^ R.card * (1 - p) ^ (Cᶜ.card - R.card) :=
          (Finset.mul_sum _ _ _).symm
      _ = p ^ S.card * (1 - p) ^ (C.card - S.card) := by
          rw [Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, mul_one]
  · intro R₁ hR₁ R₂ hR₂ hEq
    have hdisj₁ : Disjoint S R₁ := disjoint_left.2 fun x hxS hxR =>
      mem_compl.1 (mem_powerset.1 hR₁ hxR) (hSC hxS)
    have hdisj₂ : Disjoint S R₂ := disjoint_left.2 fun x hxS hxR =>
      mem_compl.1 (mem_powerset.1 hR₂ hxR) (hSC hxS)
    have h := congrArg (· \ S) hEq
    simpa [union_sdiff_cancel_left hdisj₁, union_sdiff_cancel_left hdisj₂] using h

namespace SimpleGraph

variable [Fintype V] [DecidableEq V]

/-- **FGL17 Theorem 12, independent-noise bound (`eq:probiid`)**
(Fawzi–Grospellier–Leverrier, `arXiv:1711.08351v2`, Theorem 12, eq. `eq:probiid`).
In a graph `G` of maximum degree at most `d ≥ 3`, let `E` be an independent random subset with
per-vertex probability `p` (`faultWeight (fun _ => p)`), `0 < α ≤ 1`, `0 ≤ p ≤ α`, and
`K(d) * iidAlphaRate α p < 1` (i.e., `K(d) * 2^{-D₂(α ‖ p)} < 1`). Then for every `t ≥ 1`,
`P[MaxConn_α(E) ≥ t] ≤ |V| / ((d - 2) * (1 - K(d) 2^{-D₂(α ‖ p)})) * (K(d) 2^{-D₂(α ‖ p)})^t`. -/
theorem prob_maxConnAlpha_ge_le_iid (G : SimpleGraph V) [DecidableRel G.Adj] {d t : ℕ}
    (hd : 3 ≤ d) (hΔ : ∀ v, (G.neighborFinset v).card ≤ d) (ht : 1 ≤ t)
    {p α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hpα : p ≤ α)
    (hr : fglK d * iidAlphaRate α p < 1) :
    ∑ E with t ≤ G.maxConnAlpha α E, faultWeight (fun _ => p) E ≤
      (Fintype.card V : ℝ) / (((d - 2 : ℕ) : ℝ) * (1 - fglK d * iidAlphaRate α p)) *
        (fglK d * iidAlphaRate α p) ^ t := by
  classical
  have hp1 : p ≤ 1 := hpα.trans hα1
  have hwnonneg : ∀ E : Finset V, 0 ≤ faultWeight (fun _ => p) E :=
    faultWeight_nonneg (fun _ => hp0) (fun _ => hp1)
  have hunion :
      ∑ E with t ≤ G.maxConnAlpha α E, faultWeight (fun _ => p) E ≤
        ∑ C ∈ G.connectedClustersGE t,
          ∑ E with IsAlphaSubset α E C, faultWeight (fun _ => p) E := by
    calc ∑ E with t ≤ G.maxConnAlpha α E, faultWeight (fun _ => p) E
        ≤ ∑ E with t ≤ G.maxConnAlpha α E,
            ∑ C ∈ G.connectedClustersGE t,
              if IsAlphaSubset α E C then faultWeight (fun _ => p) E else 0 := by
          refine Finset.sum_le_sum fun E hE => ?_
          obtain ⟨X, hXt, hXc, hXa⟩ := (G.le_maxConnAlpha_iff α E ht).mp (mem_filter.mp hE).2
          calc faultWeight (fun _ => p) E
              = if IsAlphaSubset α E X then faultWeight (fun _ => p) E else 0 :=
                (ite_eq_left hXa).symm
            _ ≤ ∑ C ∈ G.connectedClustersGE t,
                  if IsAlphaSubset α E C then faultWeight (fun _ => p) E else 0 :=
                single_le_sum
                  (f := fun C => if IsAlphaSubset α E C then faultWeight (fun _ => p) E else 0)
                  (fun C _ => by split_ifs <;> [exact hwnonneg E; exact le_rfl])
                  (mem_connectedClustersGE.mpr ⟨hXt, hXc⟩)
      _ ≤ ∑ E : Finset V, ∑ C ∈ G.connectedClustersGE t,
            if IsAlphaSubset α E C then faultWeight (fun _ => p) E else 0 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E _ _ =>
            sum_nonneg fun C _ => by split_ifs <;> [exact hwnonneg E; exact le_rfl]
      _ = ∑ C ∈ G.connectedClustersGE t,
            ∑ E with IsAlphaSubset α E C, faultWeight (fun _ => p) E := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_filter]
  have hgeom :
      ∑ C ∈ G.connectedClustersGE t,
        ∑ E with IsAlphaSubset α E C, faultWeight (fun _ => p) E ≤
      (Fintype.card V : ℝ) / ((d - 2 : ℕ) : ℝ) *
        (fglK d * iidAlphaRate α p) ^ t / (1 - fglK d * iidAlphaRate α p) := by
    refine BadFamily.sum_cluster_le_geom (G.connectedClustersGE t)
      (iidAlphaRate_nonneg hp0 hp1) (by positivity) (fglK_pos hd).le hr (fun C _ => ?_)
      (fun _ hs => G.card_connectedClustersGE_filter_card_le_fglK hd hΔ hs)
      (fun _ hC => (mem_connectedClustersGE.mp hC).1)
    have hmarg := sum_faultWeight_filter_inter C (fun S => α * (C.card : ℝ) ≤ S.card) p
    change ∑ E with α * (C.card : ℝ) ≤ ((C ∩ E).card : ℝ), faultWeight (fun _ => p) E ≤
      iidAlphaRate α p ^ C.card
    rw [hmarg]
    exact sum_powerset_alphaSubset_iid_le C hα0 hα1 hp0 hpα
  refine (hunion.trans hgeom).trans (le_of_eq ?_)
  have hd2 : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 : 0 < 1 - fglK d * iidAlphaRate α p := by linarith
  field_simp

/-- Strictly increasing monotonicity of `iidAlphaRate α` on `[0, α]`. -/
theorem strictMonoOn_iidAlphaRate {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    StrictMonoOn (iidAlphaRate α) (Set.Icc 0 α) := by
  rcases hα1.lt_or_eq with hα1 | rfl
  · intro p₁ hp₁ p₂ hp₂ hlt
    rcases hp₁.1.eq_or_lt with rfl | hp₁_pos
    · rw [iidAlphaRate_zero hα0]
      exact iidAlphaRate_pos hlt (lt_of_le_of_lt hp₂.2 hα1)
    · have hp₂_pos : 0 < p₂ := hp₁_pos.trans hlt
      have hp₁_lt1 : p₁ < 1 := lt_of_le_of_lt hp₁.2 hα1
      have hp₂_lt1 : p₂ < 1 := lt_of_le_of_lt hp₂.2 hα1
      have hlog : ∀ p ∈ Set.Ioc 0 α,
          iidAlphaRate α p =
            Real.exp (Real.binEntropy α + α * Real.log p + (1 - α) * Real.log (1 - p)) := by
        intro p hp
        have hp1 : p < 1 := lt_of_le_of_lt hp.2 hα1
        unfold iidAlphaRate
        rw [Real.rpow_def_of_pos hp.1, Real.rpow_def_of_pos (sub_pos.2 hp1),
          ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hlog p₁ ⟨hp₁_pos, hp₁.2⟩, hlog p₂ ⟨hp₂_pos, hp₂.2⟩, Real.exp_lt_exp]
      let g : ℝ → ℝ := fun p => Real.binEntropy α + α * Real.log p + (1 - α) * Real.log (1 - p)
      have hcont : ContinuousOn g (Set.Icc p₁ p₂) := by
        refine (continuousOn_const.add (continuousOn_const.mul ?_)).add
          (continuousOn_const.mul ?_)
        · exact Real.continuousOn_log.mono fun x hx => ne_of_gt (hp₁_pos.trans_le hx.1)
        · exact (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
            fun x hx => ne_of_gt (sub_pos.2 (lt_of_le_of_lt hx.2 hp₂_lt1)))
      have hderiv : ∀ x ∈ Set.Ioo p₁ p₂, 0 < deriv g x := by
        intro x hx
        have hx0 : 0 < x := hp₁_pos.trans hx.1
        have hxα : x < α := hx.2.trans_le hp₂.2
        have hx1 : 0 < 1 - x := sub_pos.2 (hxα.trans hα1)
        have hd1 : HasDerivAt (fun t => α * Real.log t) (α * x⁻¹) x :=
          (Real.hasDerivAt_log hx0.ne').const_mul α
        have hd2 : HasDerivAt (fun t => (1 - α) * Real.log (1 - t))
            ((1 - α) * ((1 - x)⁻¹ * (-1))) x := by
          have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
            have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
            simpa [Pi.sub_def] using h
          exact ((Real.hasDerivAt_log hx1.ne').comp x hsub).const_mul (1 - α)
        have hdg : HasDerivAt g (0 + α * x⁻¹ + (1 - α) * ((1 - x)⁻¹ * (-1))) x :=
          ((hasDerivAt_const x (Real.binEntropy α)).add hd1).add hd2
        rw [hdg.deriv]
        have heq : 0 + α * x⁻¹ + (1 - α) * ((1 - x)⁻¹ * -1) = (α - x) / (x * (1 - x)) := by
          field_simp [hx0.ne', hx1.ne']
          ring
        rw [heq]
        exact div_pos (sub_pos.2 hxα) (mul_pos hx0 hx1)
      have hsm := strictMonoOn_of_deriv_pos (convex_Icc p₁ p₂) hcont
        (by simpa [interior_Icc] using hderiv)
      exact hsm ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · intro p₁ _ p₂ _ hlt
    simpa [iidAlphaRate_one] using hlt

/-- **Existence and uniqueness of the FGL17 i.i.d. threshold `p_iid`**
(FGL17, `arXiv:1711.08351v2`, Theorem 12). For `d ≥ 3` and `0 < α ≤ 1`, there is a unique
`p_iid ∈ (0, α)` satisfying `K(d) * iidAlphaRate α p_iid = 1` (i.e., `D₂(α ‖ p_iid) = log₂ K(d)`),
every `0 ≤ p < p_iid` satisfies `K(d) * iidAlphaRate α p < 1` (hence the bound
`prob_maxConnAlpha_ge_le_iid`), and `p_ls ≤ p_iid` (with strict inequality `p_ls < p_iid` whenever
`α < 1`). -/
theorem existsUnique_fglIIDThreshold {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃! p_iid : ℝ, p_iid ∈ Set.Ioo 0 α ∧ fglK d * iidAlphaRate α p_iid = 1 ∧
      fglAlphaThreshold d α ≤ p_iid ∧ (α < 1 → fglAlphaThreshold d α < p_iid) ∧
      ∀ p : ℝ, 0 ≤ p → p < p_iid → fglK d * iidAlphaRate α p < 1 := by
  have hK_gt1 : 1 < fglK d := by
    unfold fglK
    have h1 : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d - 1 by omega)
    have h2 : (1 : ℝ) ≤ (1 + 1 / ((d - 2 : ℕ) : ℝ)) ^ (d - 2) :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    nlinarith
  have hKpos : 0 < fglK d := by linarith
  have hcont : ContinuousOn (fun p => fglK d * iidAlphaRate α p) (Set.Icc 0 α) := by
    refine continuousOn_const.mul ((continuousOn_const.mul ?_).mul ?_)
    · exact continuousOn_id.rpow_const fun _ _ => Or.inr hα0.le
    · exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx => by
        rcases hα1.lt_or_eq with hαlt | rfl
        · exact Or.inl (sub_pos.2 (lt_of_le_of_lt hx.2 hαlt)).ne'
        · exact Or.inr (by linarith)
  have h0 : fglK d * iidAlphaRate α 0 = 0 := by rw [iidAlphaRate_zero hα0, mul_zero]
  have hα_val : fglK d * iidAlphaRate α α = fglK d := by rw [iidAlphaRate_self hα0 hα1, mul_one]
  have hmem : (1 : ℝ) ∈ Set.Icc (fglK d * iidAlphaRate α 0) (fglK d * iidAlphaRate α α) := by
    rw [h0, hα_val]; exact ⟨by linarith, hK_gt1.le⟩
  obtain ⟨p_iid, hp_mem, hp_eq⟩ := intermediate_value_Icc hα0.le hcont hmem
  have hmono := strictMonoOn_iidAlphaRate hα0 hα1
  have hp_pos : 0 < p_iid := by
    rcases hp_mem.1.eq_or_lt with rfl | hpos
    · linarith
    · exact hpos
  have hp_lt_α : p_iid < α := by
    rcases hp_mem.2.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  have hpls_pos : 0 < fglAlphaThreshold d α := fglAlphaThreshold_pos hd α
  have hpls_rpow : fglK d * (Real.exp (Real.binEntropy α) * (fglAlphaThreshold d α) ^ α) = 1 := by
    have h := div_fglAlphaThreshold_rpow hd hα0 hpls_pos.le (p := fglAlphaThreshold d α)
    rw [div_self hpls_pos.ne', Real.one_rpow] at h
    exact h.symm
  have hpls_lt_α : fglAlphaThreshold d α < α := by
    by_contra hge
    rw [not_lt] at hge
    have hpow : α ^ α ≤ (fglAlphaThreshold d α) ^ α :=
      Real.rpow_le_rpow hα0.le hge hα0.le
    have h1 : 1 ≤ Real.exp (Real.binEntropy α) * α ^ α := by
      have hself := iidAlphaRate_self hα0 hα1
      unfold iidAlphaRate at hself
      have hle : (1 - α) ^ (1 - α) ≤ 1 := by
        rcases hα1.lt_or_eq with hαlt | rfl
        · exact Real.rpow_le_one (sub_pos.2 hαlt).le (by linarith) (by linarith)
        · simp
      have hnonneg : 0 ≤ Real.exp (Real.binEntropy α) * α ^ α := by positivity
      nlinarith
    have h2 : fglK d * 1 ≤ fglK d * (Real.exp (Real.binEntropy α) * (fglAlphaThreshold d α) ^ α) :=
      mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)) hKpos.le
    linarith
  have hpls_eval : fglK d * iidAlphaRate α (fglAlphaThreshold d α) =
      (1 - fglAlphaThreshold d α) ^ (1 - α) := by
    unfold iidAlphaRate
    have hmul : fglK d * (Real.exp (Real.binEntropy α) * (fglAlphaThreshold d α) ^ α *
        (1 - fglAlphaThreshold d α) ^ (1 - α)) =
        (fglK d * (Real.exp (Real.binEntropy α) * (fglAlphaThreshold d α) ^ α)) *
          (1 - fglAlphaThreshold d α) ^ (1 - α) := by ring
    rw [hmul, hpls_rpow, one_mul]
  have hpls_le_piid : fglAlphaThreshold d α ≤ p_iid := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : fglK d * iidAlphaRate α p_iid < fglK d * iidAlphaRate α (fglAlphaThreshold d α) :=
      mul_lt_mul_of_pos_left
        (hmono ⟨hp_pos.le, hp_lt_α.le⟩ ⟨hpls_pos.le, hpls_lt_α.le⟩ hlt) hKpos
    have h2 : fglK d * iidAlphaRate α (fglAlphaThreshold d α) ≤ 1 := by
      rw [hpls_eval]
      exact Real.rpow_le_one (by linarith [hpls_lt_α.le, hα1]) (by linarith) (by linarith)
    linarith
  have hpls_lt_piid : α < 1 → fglAlphaThreshold d α < p_iid := by
    intro hαlt
    refine lt_of_le_of_ne hpls_le_piid ?_
    rintro rfl
    have hlt1 : (1 - fglAlphaThreshold d α) ^ (1 - α) < 1 :=
      Real.rpow_lt_one (by linarith) (by linarith) (sub_pos.2 hαlt)
    linarith [hpls_eval]
  refine ⟨p_iid, ⟨⟨hp_pos, hp_lt_α⟩, hp_eq, hpls_le_piid, hpls_lt_piid, fun p hp0 hpp => ?_⟩, ?_⟩
  · have hlt := hmono ⟨hp0, hpp.le.trans hp_lt_α.le⟩ ⟨hp_pos.le, hp_lt_α.le⟩ hpp
    linarith [mul_lt_mul_of_pos_left hlt hKpos]
  · rintro q ⟨hq_mem, hq_eq, -, -, -⟩
    rcases lt_trichotomy q p_iid with hlt | rfl | hgt
    · have := mul_lt_mul_of_pos_left
        (hmono ⟨hq_mem.1.le, hq_mem.2.le⟩ ⟨hp_pos.le, hp_lt_α.le⟩ hlt) hKpos
      linarith
    · rfl
    · have := mul_lt_mul_of_pos_left
        (hmono ⟨hp_pos.le, hp_lt_α.le⟩ ⟨hq_mem.1.le, hq_mem.2.le⟩ hgt) hKpos
      linarith

end SimpleGraph

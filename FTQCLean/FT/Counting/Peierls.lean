/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.Decoders
import FTQCLean.FT.Counting.Peierls.BadFamily
import FTQCLean.Stabilizer.CSS

/-!
# Peierls percolation thresholds for cluster-halving decoders

The unified decoding interface (`DistProblem`, `Decoder`, `IsMinWeight`, `IsClusterHalving`,
and their heralded-erasure counterparts) is defined in `FTQCLean.FT.Counting.Peierls.Decoders`.
This file proves the Peierls percolation decoding threshold theorems for bounded-degree adjacency
graphs and `(r, c)`-LDPC parity-check matrices under local stochastic noise.

Given a binary distance problem `P = (H, L)` on coordinates `ι`, two distinct coordinates are
adjacent in the coordinate adjacency graph `P.adjGraph` if some row of `H` acts nontrivially on
both. When every row of `H` has weight at most `r` and every column has weight at most `c`, the
adjacency graph has maximum degree at most `(r - 1) * c`. Any vector `e` with `H *ᵥ e = 0` splits
across the connected components of `P.adjGraph` induced on `supp e`: each component restriction
`e|_C` also lies in `ker H`. Consequently:
* any logical operator `e` (`H *ᵥ e = 0`, `L *ᵥ e ≠ 0`) has a connected component `C` whose
  restriction `e|_C` is itself logical, hence `|C| ≥ d` whenever `P.DistGE d`;
* every minimum-weight syndrome decoder is *cluster-halving*: on every connected component `C` of
  the residual error `f + dec (H *ᵥ f)`, at least half of the coordinates of `C` lie in `supp f`
  (`|C| ≤ 2 * |C ∩ supp f|`).

Combining cluster-halving with the connected-set counting bound
(`SimpleGraph.card_connectedFinset_le`) and the abstract bad-family Peierls bounds
(`BadFamily.prob_exists_halfFaulty_le`, `BadFamily.prob_exists_erasureHalfFaulty_le`) yields
explicit non-asymptotic exponential suppression of logical failure probability both for pure local
stochastic Pauli noise below `p₀ = (2 * e * Δ) ^ (-2)` and for joint heralded-erasure and Pauli
noise below `e * Δ * (p_E + 2 * √p_P) < 1`. Finally, `CSSCode.xDistProblem` and
`CSSCode.zDistProblem` specialize the interface to CSS codes.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead* (`1310.2984v3`),
  Section 3 and Theorem 3;
* H. Zhou et al., *Algorithmic Fault Tolerance for Fast Quantum Computing* (`2406.17653v2`),
  SI Theorem 10;
* Z. He, Q. T. Nguyen, C. A. Pattison, *Composable fault tolerance* (`2508.08246v2`),
  Section 5.

## Main definitions

* `SimpleGraph.connectedClustersGE`: the family of connected finsets of size at least `d`.
* `CSSCode.xDistProblem`, `CSSCode.zDistProblem`: `X`- and `Z`-error distance problems of a CSS
  code.

## Main statements

* `SimpleGraph.prob_exists_halfFaulty_connected_le`: graph Peierls percolation bound (pure Pauli).
* `SimpleGraph.prob_exists_erasureHalfFaulty_connected_le`: graph Peierls percolation bound with
  heralded erasures (`e * Δ * (p_E + 2 * √p_P) < 1`).
* `Decoder.IsClusterHalving.prob_logicalFail_le`,
  `Decoder.IsClusterHalving.prob_logicalFail_le_of_ldpc`: Gottesman Theorem 3 logical failure
  probability bound.
* `ErasureDecoder.IsClusterHalving.prob_logicalFail_le`,
  `ErasureDecoder.IsClusterHalving.prob_logicalFail_le_of_ldpc`: heralded-erasure logical failure
  probability bound.
* `CSSCode.distGE_xDistProblem_iff`, `CSSCode.distGE_zDistProblem_iff`,
  `CSSCode.prob_xLogicalFail_le_of_ldpc`, `CSSCode.prob_zLogicalFail_le_of_ldpc`: CSS code
  specializations.
-/

open Finset Matrix

/-! ### Graph Peierls percolation threshold theorems -/

/-- Threshold reformulation: `p < ((2 * e * Δ) ^ 2)⁻¹` with `0 ≤ p` and `1 ≤ Δ` implies the
Peierls convergence condition `2 * e * Δ * √p < 1`. -/
theorem two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq {Δ : ℕ} {p : ℝ} (hΔ1 : 1 ≤ Δ) (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1 := by
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have hc_pos : 0 < 2 * Real.exp 1 * (Δ : ℝ) := by positivity
  have hsq : (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp0, one_pow]
    have hinv : p * (2 * Real.exp 1 * (Δ : ℝ)) ^ 2 < 1 := by
      have h := mul_lt_mul_of_pos_right hp (pow_pos hc_pos 2)
      rwa [inv_mul_cancel₀ (pow_ne_zero 2 hc_pos.ne')] at h
    linarith
  nlinarith [mul_nonneg hc_pos.le (Real.sqrt_nonneg p)]

/-- Below the convergence condition of the Peierls bound the error rate is at most `1`. -/
theorem le_one_of_two_mul_exp_mul_sqrt_lt_one {Δ : ℕ} {p : ℝ} (hΔ1 : 1 ≤ Δ)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) : p ≤ 1 := by
  have hΔ : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hc : (1 : ℝ) ≤ 2 * Real.exp 1 * (Δ : ℝ) := by nlinarith
  exact Real.sqrt_le_one.1 ((le_mul_of_one_le_left (Real.sqrt_nonneg p) hc).trans hr.le)

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- The family of connected finsets in `G` of cardinality at least `d`. -/
def connectedClustersGE (G : SimpleGraph V) (d : ℕ) [DecidablePred G.IsConnectedFinset] :
    Finset (Finset V) :=
  Finset.univ.filter fun C => d ≤ C.card ∧ G.IsConnectedFinset C

@[simp]
theorem mem_connectedClustersGE {G : SimpleGraph V} {d : ℕ}
    [DecidablePred G.IsConnectedFinset] {C : Finset V} :
    C ∈ G.connectedClustersGE d ↔ d ≤ C.card ∧ G.IsConnectedFinset C := by
  simp [connectedClustersGE]

/-- The connected clusters of size exactly `s ≥ d` number at most `|V| / (d e Δ) (e Δ)^s`.
Each cluster was counted once for each of its `s ≥ d` possible roots. -/
theorem card_connectedClustersGE_filter_card_le_div_dist (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ d : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    [DecidablePred G.IsConnectedFinset] {s : ℕ} (hds : d ≤ s) :
    (#((G.connectedClustersGE d).filter fun C => C.card = s) : ℝ) ≤
      (Fintype.card V : ℝ) / d / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s := by
  have hfilt :
      ((G.connectedClustersGE d).filter fun C => C.card = s) =
        Finset.univ.filter fun C : Finset V => C.card = s ∧ G.IsConnectedFinset C := by
    ext C
    simp only [mem_filter, mem_connectedClustersGE, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hconn⟩, hcard⟩
      exact ⟨hcard, hconn⟩
    · rintro ⟨hcard, hconn⟩
      exact ⟨⟨hcard.symm ▸ hds, hconn⟩, hcard⟩
  rw [hfilt]
  have hlam_pos : 0 < Real.exp 1 * (Δ : ℝ) := by
    have : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
    positivity
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 1 ≤ s := hd1.trans hds
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ (s : ℝ) * (#{C : Finset V | C.card = s ∧ G.IsConnectedFinset C} : ℝ) := by
      gcongr
    _ ≤ (Fintype.card V : ℝ) * (Real.exp 1 * Δ) ^ (s - 1) :=
      G.mul_card_connectedFinset_le hΔ s
    _ = _ := by
      conv_rhs => rw [← Nat.sub_add_cancel hs, pow_succ']
      field_simp

/-- The connected clusters of size exactly `s ≥ d` number at most `|V| / (e Δ) (e Δ)^s`. -/
theorem card_connectedClustersGE_filter_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ d : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    [DecidablePred G.IsConnectedFinset] {s : ℕ} (hds : d ≤ s) :
    (#((G.connectedClustersGE d).filter fun C => C.card = s) : ℝ) ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s := by
  refine (G.card_connectedClustersGE_filter_card_le_div_dist hΔ hΔ1 hd1 hds).trans ?_
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  gcongr
  exact div_le_self (by positivity) hd

/-- Sum a fixed-witness estimate over all connected sets of size at least `d`. The
per-set estimate may come from a weighted decoder and need not be a cardinality event. -/
theorem sum_connectedClustersGE_le (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d)
    {f : Finset V → ℝ} {q : ℝ} (hq : 0 ≤ q) (hr : Real.exp 1 * Δ * q < 1)
    (hf : ∀ C ∈ G.connectedClustersGE d, f C ≤ q ^ C.card) :
    ∑ C ∈ G.connectedClustersGE d, f C ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * Δ) *
        (Real.exp 1 * Δ * q) ^ d / (1 - Real.exp 1 * Δ * q) :=
  BadFamily.sum_cluster_le_geom _ hq (by positivity) (by positivity) hr hf
    (fun _ hs => G.card_connectedClustersGE_filter_card_le hΔ hΔ1 hd hs)
    (fun _ hC => (mem_connectedClustersGE.mp hC).1)

/-- **Integer half-distance Peierls bound.** Group witnesses by the number of
faults they require. Both sizes `2 k - 1` and `2 k` cost at least `k` faults.
This retains the ceiling in the exponent, even when the distance is odd. -/
theorem sum_connectedClustersGE_le_half (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d)
    {f : Finset V → ℝ} {q : ℝ} (hq : 0 ≤ q) (hr : (Real.exp 1 * Δ) ^ 2 * q < 1)
    (hf : ∀ C ∈ G.connectedClustersGE d, f C ≤ q ^ ((C.card + 1) / 2)) :
    ∑ C ∈ G.connectedClustersGE d, f C ≤
      (Fintype.card V : ℝ) / d / (Real.exp 1 * Δ) * (1 + 1 / (Real.exp 1 * Δ)) *
        ((Real.exp 1 * Δ) ^ 2 * q) ^ ((d + 1) / 2) / (1 - (Real.exp 1 * Δ) ^ 2 * q) := by
  classical
  let S := G.connectedClustersGE d
  let lam := Real.exp 1 * Δ
  let A := (Fintype.card V : ℝ) / d / lam
  have hlam : 0 < lam := mul_pos (Real.exp_pos _) (by exact_mod_cast hΔ1)
  have hA : 0 ≤ A := by unfold A; positivity
  have count (s : ℕ) : (#(S.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s := by
    by_cases hs : d ≤ s
    · exact G.card_connectedClustersGE_filter_card_le_div_dist hΔ hΔ1 hd hs
    have hempty : (S.filter fun C => C.card = s) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro C hC
      obtain ⟨hc, rfl⟩ := mem_filter.mp hC
      exact hs (mem_connectedClustersGE.mp hc).1
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  refine BadFamily.sum_by_size_le_geom S (fun C => (C.card + 1) / 2) hq
    (by positivity) (by positivity) hr hf ?_ ?_
  · intro k hk
    have sub : (S.filter fun C => (C.card + 1) / 2 = k) ⊆
        (S.filter fun C => C.card = 2 * k) ∪ (S.filter fun C => C.card = 2 * k - 1) := by
      intro C hC
      obtain ⟨hc, he⟩ := mem_filter.mp hC
      simp only [mem_union, mem_filter, hc, true_and]
      omega
    calc
      _ ≤ (#(S.filter fun C => C.card = 2 * k) : ℝ) +
          (#(S.filter fun C => C.card = 2 * k - 1) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
      _ ≤ A * lam ^ (2 * k) + A * lam ^ (2 * k - 1) := add_le_add (count _) (count _)
      _ = A * (1 + 1 / lam) * (lam ^ 2) ^ k := by
        rw [← pow_mul, pow_sub₀ _ hlam.ne' (by omega : 1 ≤ 2 * k), pow_one]
        ring
  · intro C hC
    have := (mem_connectedClustersGE.mp hC).1
    omega

/-- Strengthened graph Peierls bound (Gottesman, arXiv:1310.2984, Theorem 3).
Keeping the root multiplicity saves a factor of the minimum witness size `d`. -/
theorem prob_exists_halfFaulty_connected_le_div_dist [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset V → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ Φ).card,
        w Φ ≤
      (Fintype.card V : ℝ) / d / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  have hp1 := le_one_of_two_mul_exp_mul_sqrt_lt_one hΔ1 hr
  have hmul :
      2 * (Real.exp 1 * (Δ : ℝ)) * Real.sqrt p = 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p := by
    ring
  have hsum_eq :
      (∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ Φ).card,
          w Φ) =
        ∑ Φ with ∃ C ∈ G.connectedClustersGE d, C.card ≤ 2 * (C ∩ Φ).card, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and, mem_connectedClustersGE, and_assoc]
  rw [hsum_eq, ← hmul]
  exact BadFamily.prob_exists_halfFaulty_le h (G.connectedClustersGE d) hp1 (by positivity)
    (by positivity) (hmul.symm ▸ hr)
    (fun s hds => G.card_connectedClustersGE_filter_card_le_div_dist hΔ hΔ1 hd1 hds)
    (fun C hC => (mem_connectedClustersGE.1 hC).1)

/-- **Graph Peierls percolation bound (pure Pauli noise)** (Gottesman `1310.2984v3`, Theorem 3;
Zhou et al. `2406.17653v2`, SI Theorem 10): in a graph `G` of maximum degree at most `Δ ≥ 1`,
under local stochastic noise of uniform rate `p` with `2 * e * Δ * √p < 1`, the probability that
some connected cluster of size at least `d ≥ 1` has at least half of its vertices faulty is at
most `(|V| / (e * Δ)) * (2 * e * Δ * √p) ^ d / (1 - 2 * e * Δ * √p)`. -/
theorem prob_exists_halfFaulty_connected_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset V → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ Φ).card,
        w Φ ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  refine (G.prob_exists_halfFaulty_connected_le_div_dist hΔ hΔ1 hd1 h hr).trans ?_
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hden := sub_pos.mpr hr
  gcongr
  exact div_le_self (by positivity) hd

/-- **Graph Peierls percolation bound with heralded erasures**: in a graph `G` of maximum degree
at most `Δ ≥ 1`, under joint local stochastic erasure–Pauli noise with rates `pE` and `pP`
satisfying `e * Δ * (pE + 2 * √pP) < 1`, the probability that some connected cluster `C` of size
at least `d ≥ 1` satisfies `|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|` is at most
`(|V| / (e * Δ)) * (e * Δ * (pE + 2 * √pP)) ^ d / (1 - e * Δ * (pE + 2 * √pP))`. -/
theorem prob_exists_erasureHalfFaulty_connected_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset (Bool × V) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
        C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card,
        w Φ ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have hpE0 : 0 ≤ pE := h.rate_nonneg (false, v₀)
    have hpP0 : 0 ≤ pP := h.rate_nonneg (true, v₀)
    have hpP1 : pP ≤ 1 := by
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hΔ_ge1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      have hlam_ge1 : (1 : ℝ) ≤ Real.exp 1 * (Δ : ℝ) := by nlinarith
      have hsqrt_le : Real.sqrt pP ≤ 1 := by nlinarith [Real.sqrt_nonneg pP]
      have hsq : (Real.sqrt pP) ^ 2 ≤ 1 ^ 2 := by nlinarith [Real.sqrt_nonneg pP]
      rwa [Real.sq_sqrt hpP0, one_pow] at hsq
    have hsum_eq :
        (∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
            C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card,
            w Φ) =
          ∑ Φ with ∃ C ∈ G.connectedClustersGE d,
            C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card,
            w Φ := by
      refine sum_congr ?_ fun _ _ => rfl
      ext Φ
      simp only [mem_filter, mem_univ, true_and, mem_connectedClustersGE, and_assoc]
    rw [hsum_eq]
    exact BadFamily.prob_exists_erasureHalfFaulty_le h (G.connectedClustersGE d) hpE0 hpP0 hpP1
      (by positivity) (by positivity) hr
      (fun s hds => G.card_connectedClustersGE_filter_card_le hΔ hΔ1 hd1 hds)
      (fun C hC => (mem_connectedClustersGE.1 hC).1)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hempty :
        (Finset.univ.filter fun Φ : Finset (Bool × V) =>
          ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
            C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card) = ∅ := by
      rw [filter_eq_empty_iff]
      intro Φ _ ⟨C, hdC, _, _⟩
      have hC0 : C = ∅ := eq_empty_of_isEmpty C
      rw [hC0, card_empty] at hdC
      omega
    rw [hempty, sum_empty, Fintype.card_eq_zero, Nat.cast_zero, zero_div, zero_mul, zero_div]

end SimpleGraph

/-! ### Decoding threshold theorems for binary distance problems -/

namespace Decoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

/-- **Gottesman (`1310.2984v3`) Theorem 3**: for any binary distance problem `P` of distance at
least `d ≥ 1` whose adjacency graph has maximum degree at most `Δ ≥ 1`, any cluster-halving
decoder `dec`, and any local stochastic noise `w` of uniform rate `p` with `2 * e * Δ * √p < 1`,
the logical decoding failure probability is at most
`(|ι| / (e * Δ)) * (2 * e * Δ * √p) ^ d / (1 - 2 * e * Δ * √p)`. -/
theorem IsClusterHalving.prob_logicalFail_le {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  let _ := Classical.decPred P.adjGraph.IsConnectedFinset
  calc ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ
      ≤ ∑ Φ with ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
          C.card ≤ 2 * (C ∩ Φ).card, w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
        have hfail : P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0 :=
          (mem_filter.1 hΦ).2
        obtain ⟨C, hdC, hconn, hhalf⟩ := hdec.exists_halfFaulty_cluster_of_fail hd hfail
        rw [F2.support_indicator] at hhalf
        exact mem_filter.2 ⟨mem_univ Φ, C, hdC, hconn, hhalf⟩
    _ ≤ (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
          (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
          (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) :=
        P.adjGraph.prob_exists_halfFaulty_connected_le hΔ hΔ1 hd1 h hr

/-- **LDPC specialization of Gottesman Theorem 3**: if `P.H` has row weights at most `r` and
column weights at most `c` with `1 ≤ (r - 1) * c`, then any cluster-halving decoder achieves
exponential suppression of logical failure below `2 * e * (r - 1) * c * √p < 1`. -/
theorem IsClusterHalving.prob_logicalFail_le_of_ldpc {dec : Decoder P}
    (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (P.H.row k) ≤ r) (hcol : ∀ i, hammingNorm (P.H.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) :=
  hdec.prob_logicalFail_le (P.degree_adjGraph_le hrow hcol) hrc hd hd1 h hr

/-- Minimum-weight decoders satisfy the Gottesman Theorem 3 Peierls logical failure bound. -/
theorem IsMinWeight.prob_logicalFail_le {dec : Decoder P} (hmin : dec.IsMinWeight)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) :=
  hmin.isClusterHalving.prob_logicalFail_le hΔ hΔ1 hd hd1 h hr

end Decoder

namespace ErasureDecoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

/-- **Heralded-erasure Peierls decoding threshold theorem**: for any binary distance problem `P`
of distance at least `d ≥ 1` whose adjacency graph has maximum degree at most `Δ ≥ 1`, any
erasure-cluster-halving decoder `dec` (in particular any erasure-aware minimum-weight decoder),
and any joint local stochastic erasure–Pauli noise `w` with rates `pE, pP` satisfying
`e * Δ * (pE + 2 * √pP) < 1`, the probability that there exists a compatible error realization
causing a logical decoding failure is at most
`(|ι| / (e * Δ)) * (e * Δ * (pE + 2 * √pP)) ^ d / (1 - e * Δ * (pE + 2 * √pP))`. -/
theorem IsClusterHalving.prob_logicalFail_le {dec : ErasureDecoder P}
    (hdec : dec.IsClusterHalving) {Δ d : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        P.L *ᵥ (f + dec.decode (erasureSet Φ) (P.H *ᵥ f)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) := by
  let _ := Classical.decPred P.adjGraph.IsConnectedFinset
  calc ∑ Φ with ∃ f : ι → F2,
          F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
          P.L *ᵥ (f + dec.decode (erasureSet Φ) (P.H *ᵥ f)) ≠ 0, w Φ
      ≤ ∑ Φ with ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
          C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card,
          w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
        obtain ⟨f, hcompat, hfail⟩ := (mem_filter.1 hΦ).2
        obtain ⟨C, hdC, hconn, hhalf⟩ :=
          hdec.exists_erasureHalfFaulty_cluster_of_fail hd hcompat hfail
        exact mem_filter.2 ⟨mem_univ Φ, C, hdC, hconn, hhalf⟩
    _ ≤ (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
          (Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
          (1 - Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) :=
        P.adjGraph.prob_exists_erasureHalfFaulty_connected_le hΔ hΔ1 hd1 h hr

/-- **LDPC specialization of the heralded-erasure Peierls decoding threshold theorem**. -/
theorem IsClusterHalving.prob_logicalFail_le_of_ldpc {dec : ErasureDecoder P}
    (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (P.H.row k) ≤ r) (hcol : ∀ i, hammingNorm (P.H.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        P.L *ᵥ (f + dec.decode (erasureSet Φ) (P.H *ᵥ f)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) :=
  hdec.prob_logicalFail_le (P.degree_adjGraph_le hrow hcol) hrc hd hd1 h hr

/-- Erasure-aware minimum-weight decoders satisfy the heralded-erasure Peierls logical failure
bound. -/
theorem IsMinWeight.prob_logicalFail_le {dec : ErasureDecoder P} (hmin : dec.IsMinWeight)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        P.L *ᵥ (f + dec.decode (erasureSet Φ) (P.H *ᵥ f)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) :=
  hmin.isClusterHalving.prob_logicalFail_le hΔ hΔ1 hd hd1 h hr

end ErasureDecoder

/-! ### CSS code specialization -/

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- A canonical binary matrix whose kernel equals `C.C_X`, obtained as a generator matrix of
`C.C_X.dual`. -/
noncomputable def xLogicalMatrix (C : CSSCode ι) :
    Matrix (Fin (Module.finrank F2 C.C_X.dual)) ι F2 :=
  (LinearCode.exists_generator C.C_X.dual).choose

/-- A vector is annihilated by `C.xLogicalMatrix` if and only if it is an `X`-stabilizer of `C`. -/
theorem xLogicalMatrix_mulVec_eq_zero_iff (C : CSSCode ι) (x : ι → F2) :
    C.xLogicalMatrix *ᵥ x = 0 ↔ x ∈ C.C_X := by
  have hgen : LinearCode.ofGenerator C.xLogicalMatrix = C.C_X.dual :=
    (LinearCode.exists_generator C.C_X.dual).choose_spec.2
  have hchk : LinearCode.ofCheck C.xLogicalMatrix = C.C_X := by
    rw [← LinearCode.dual_ofGenerator, hgen, LinearCode.dual_dual]
  rw [← LinearCode.mem_ofCheck, hchk]

/-- The binary distance problem for `X`-type errors of a CSS code `C` equipped with a `Z`-check
matrix `HZ : Matrix ρZ ι F2`. Its check matrix is `HZ` and its observable matrix vanishes on a
vector if and only if that vector belongs to `C.C_X`. -/
noncomputable def xDistProblem {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    (HZ : Matrix ρZ ι F2) : DistProblem ρZ (Fin (Module.finrank F2 C.C_X.dual)) ι where
  H := HZ
  L := C.xLogicalMatrix

/-- The binary distance problem for `Z`-type errors of a CSS code `C` equipped with an `X`-check
matrix `HX : Matrix ρX ι F2`. Its check matrix is `HX` and its observable matrix vanishes on a
vector if and only if that vector belongs to `C.C_Z`. -/
noncomputable def zDistProblem {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    (HX : Matrix ρX ι F2) : DistProblem ρX (Fin (Module.finrank F2 C.C_Z.dual)) ι :=
  C.dual.xDistProblem HX

@[simp]
theorem xDistProblem_H {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι) (HZ : Matrix ρZ ι F2) :
    (C.xDistProblem HZ).H = HZ :=
  rfl

@[simp]
theorem zDistProblem_H {ρX : Type*} [Fintype ρX] (C : CSSCode ι) (HX : Matrix ρX ι F2) :
    (C.zDistProblem HX).H = HX :=
  rfl

theorem xDistProblem_L_mulVec_eq_zero_iff {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    (HZ : Matrix ρZ ι F2) (x : ι → F2) :
    (C.xDistProblem HZ).L *ᵥ x = 0 ↔ x ∈ C.C_X :=
  C.xLogicalMatrix_mulVec_eq_zero_iff x

theorem zDistProblem_L_mulVec_eq_zero_iff {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    (HX : Matrix ρX ι F2) (z : ι → F2) :
    (C.zDistProblem HX).L *ᵥ z = 0 ↔ z ∈ C.C_Z :=
  C.dual.xLogicalMatrix_mulVec_eq_zero_iff z

/-- When the rows of `HZ` generate `C.C_Z`, the nontrivial logical operators of `C.xDistProblem HZ`
are precisely the vectors in `C.C_Z.dual \ C.C_X`. -/
theorem isLogical_xDistProblem_iff {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z) (x : ι → F2) :
    (C.xDistProblem HZ).IsLogical x ↔ x ∈ C.C_Z.dual ∧ x ∉ C.C_X := by
  have hchk : LinearCode.ofCheck HZ = C.C_Z.dual := by
    rw [← LinearCode.dual_ofGenerator, hZ]
  rw [DistProblem.IsLogical, xDistProblem_H, ne_eq, xDistProblem_L_mulVec_eq_zero_iff,
    ← LinearCode.mem_ofCheck, hchk]

/-- When the rows of `HX` generate `C.C_X`, the nontrivial logical operators of `C.zDistProblem HX`
are precisely the vectors in `C.C_X.dual \ C.C_Z`. -/
theorem isLogical_zDistProblem_iff {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X) (z : ι → F2) :
    (C.zDistProblem HX).IsLogical z ↔ z ∈ C.C_X.dual ∧ z ∉ C.C_Z :=
  C.dual.isLogical_xDistProblem_iff hX z

/-- When the rows of `HZ` generate `C.C_Z`, the distance predicate of `C.xDistProblem HZ` coincides
with `C.XDistGE`. -/
theorem distGE_xDistProblem_iff {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z) (d : ℕ) :
    (C.xDistProblem HZ).DistGE d ↔ C.XDistGE d := by
  simp only [DistProblem.DistGE, isLogical_xDistProblem_iff C hZ, XDistGE]
  constructor
  · intro h x hx hlt
    by_contra hnot
    exact absurd (h x ⟨hx, hnot⟩) (not_le.2 hlt)
  · intro h x ⟨hx, hnot⟩
    by_contra hlt
    exact hnot (h x hx (not_le.1 hlt))

/-- When the rows of `HX` generate `C.C_X`, the distance predicate of `C.zDistProblem HX` coincides
with `C.ZDistGE`. -/
theorem distGE_zDistProblem_iff {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X) (d : ℕ) :
    (C.zDistProblem HX).DistGE d ↔ C.ZDistGE d :=
  C.dual.distGE_xDistProblem_iff hX d

/-- Check-matrix specialization: `((ofCheck HX HZ h).xDistProblem HZ).DistGE d ↔ XDistGE d`. -/
theorem distGE_xDistProblem_ofCheck_iff {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) (d : ℕ) :
    ((ofCheck HX HZ h).xDistProblem HZ).DistGE d ↔ (ofCheck HX HZ h).XDistGE d :=
  (ofCheck HX HZ h).distGE_xDistProblem_iff rfl d

/-- Check-matrix specialization: `((ofCheck HX HZ h).zDistProblem HX).DistGE d ↔ ZDistGE d`. -/
theorem distGE_zDistProblem_ofCheck_iff {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) (d : ℕ) :
    ((ofCheck HX HZ h).zDistProblem HX).DistGE d ↔ (ofCheck HX HZ h).ZDistGE d :=
  (ofCheck HX HZ h).distGE_zDistProblem_iff rfl d

/-- **CSS LDPC `X`-error decoding threshold**: for a CSS code `C` with `Z`-check matrix `HZ`
generating `C.C_Z`, `X`-distance at least `d ≥ 1`, row weights at most `r`, and column weights at
most `c` (`1 ≤ (r - 1) * c`), any cluster-halving decoder fails logically
(`f + dec (HZ *ᵥ f) ∉ C_X`) under local stochastic `X`-error noise of rate `p` with
`2 * e * (r - 1) * c * √p < 1` with probability at most the Peierls bound. -/
theorem prob_xLogicalFail_le_of_ldpc [DecidableEq ι] {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    [DecidablePred (· ∈ C.C_X)] {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : Decoder (C.xDistProblem HZ)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with F2.indicator Φ + dec.decode (HZ *ᵥ F2.indicator Φ) ∉ C.C_X, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) := by
  have hsum_eq :
      (∑ Φ with F2.indicator Φ + dec.decode (HZ *ᵥ F2.indicator Φ) ∉ C.C_X, w Φ) =
        ∑ Φ with (C.xDistProblem HZ).L *ᵥ
            (F2.indicator Φ + dec.decode ((C.xDistProblem HZ).H *ᵥ F2.indicator Φ)) ≠ 0, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and, xDistProblem_H, ne_eq,
      xDistProblem_L_mulVec_eq_zero_iff]
  rw [hsum_eq]
  exact hdec.prob_logicalFail_le_of_ldpc hrow hcol hrc
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hd1 h hr

/-- **CSS LDPC `Z`-error decoding threshold**: dual counterpart of `prob_xLogicalFail_le_of_ldpc`
for `Z`-errors corrected using an `X`-check matrix `HX` generating `C.C_X`. -/
theorem prob_zLogicalFail_le_of_ldpc [DecidableEq ι] {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    [DecidablePred (· ∈ C.C_Z)] {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : Decoder (C.zDistProblem HX)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with F2.indicator Φ + dec.decode (HX *ᵥ F2.indicator Φ) ∉ C.C_Z, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) := by
  let _ : DecidablePred (· ∈ C.dual.C_X) := inferInstanceAs (DecidablePred (· ∈ C.C_Z))
  exact C.dual.prob_xLogicalFail_le_of_ldpc hX hdec hrow hcol hrc hd hd1 h hr

/-- **CSS LDPC `X`-error decoding threshold with heralded erasures**: for a CSS code `C` with
`Z`-check matrix `HZ` generating `C.C_Z`, `X`-distance at least `d ≥ 1`, row weights at most `r`,
and column weights at most `c` (`1 ≤ (r - 1) * c`), any erasure-cluster-halving decoder fails
logically on a compatible error realization under joint local stochastic erasure–Pauli noise with
`e * (r - 1) * c * (pE + 2 * √pP) < 1` with probability at most the Peierls bound. -/
theorem prob_xErasureLogicalFail_le_of_ldpc [DecidableEq ι] {ρZ : Type*} [Fintype ρZ]
    (C : CSSCode ι) [DecidablePred (· ∈ C.C_X)] {HZ : Matrix ρZ ι F2}
    (hZ : LinearCode.ofGenerator HZ = C.C_Z) {dec : ErasureDecoder (C.xDistProblem HZ)}
    (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d)
    {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        f + dec.decode (erasureSet Φ) (HZ *ᵥ f) ∉ C.C_X, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) := by
  have hsum_eq :
      (∑ Φ with ∃ f : ι → F2,
          F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
          f + dec.decode (erasureSet Φ) (HZ *ᵥ f) ∉ C.C_X, w Φ) =
        ∑ Φ with ∃ f : ι → F2,
          F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
          (C.xDistProblem HZ).L *ᵥ
            (f + dec.decode (erasureSet Φ) ((C.xDistProblem HZ).H *ᵥ f)) ≠ 0, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and, xDistProblem_H, ne_eq,
      xDistProblem_L_mulVec_eq_zero_iff]
  rw [hsum_eq]
  exact hdec.prob_logicalFail_le_of_ldpc hrow hcol hrc
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hd1 h hr

/-- **CSS LDPC `Z`-error decoding threshold with heralded erasures**: dual counterpart of
`prob_xErasureLogicalFail_le_of_ldpc`. -/
theorem prob_zErasureLogicalFail_le_of_ldpc [DecidableEq ι] {ρX : Type*} [Fintype ρX]
    (C : CSSCode ι) [DecidablePred (· ∈ C.C_Z)] {HX : Matrix ρX ι F2}
    (hX : LinearCode.ofGenerator HX = C.C_X) {dec : ErasureDecoder (C.zDistProblem HX)}
    (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d)
    {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        f + dec.decode (erasureSet Φ) (HX *ᵥ f) ∉ C.C_Z, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) := by
  let _ : DecidablePred (· ∈ C.dual.C_X) := inferInstanceAs (DecidablePred (· ∈ C.C_Z))
  exact C.dual.prob_xErasureLogicalFail_le_of_ldpc hX hdec hrow hcol hrc hd hd1 h hr

end CSSCode

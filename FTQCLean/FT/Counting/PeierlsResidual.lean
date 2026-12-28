/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls

/-!
# Local-stochastic residual errors after cluster-halving decoding (Gottesman Theorem 3, part 2)

This module proves the **residual-error local-stochastic bound** (both unconditional/joint and
conditional on no logical error) for any cluster-halving syndrome decoder — and in particular any
minimum-weight decoder — on a binary distance problem `P = (H, L)` or an `(r, c)`-LDPC CSS code,
closing the second half of Theorem 3 of D. Gottesman, *Fault-Tolerant Quantum Computation with
Constant Overhead* (`arXiv:1310.2984v3`) and addressing
`docs/paper-gaps/gottesman14_theorem3_residual.tex`.

## Argument

Let `dec : Decoder P` be cluster-halving (`dec.IsClusterHalving`), and for a fault set
`Φ : Finset ι` let `res Φ = F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)` be the residual
error. For any subset `T ⊆ F2.support (res Φ)`, the union `C_T` of the connected components of
`F2.support (res Φ)` meeting `T` in `P.adjGraph` is an isolated subset of `F2.support (res Φ)`
that forms a cluster cover of `T` (`P.adjGraph.IsClusterCover T C_T`). By `dec.IsClusterHalving`,
at least half of the coordinates of `C_T` lie in `Φ` (`#C_T ≤ 2 * #(C_T ∩ Φ)`).

Summing over all cluster covers of `T` via `SimpleGraph.card_clusterCover_le` under local
stochastic noise `IsLocalStochastic w (fun _ => p)` with `2 * e * Δ * √p < 1` yields:
* `Decoder.IsClusterHalving.prob_subset_residual_le`: unconditionally, for every nonempty `T`,
  `P[T ⊆ supp (res Φ)] ≤ e^{|T| - 1} (2 √p)^{|T|} / (1 - 2 e Δ √p)`.
* `Decoder.IsClusterHalving.prob_subset_residual_cond_le`: whenever the logical-failure bound
  `ε = (|ι| / (e Δ)) (2 e Δ √p)^d / (1 - 2 e Δ √p)` satisfies `ε < 1`, conditioning on no
  logical error multiplies the bound by `(1 - ε)⁻¹` (and by `2` when `ε ≤ 1/2`), making explicit
  the conditioning step highlighted in `docs/paper-gaps/gottesman14_theorem3_residual.tex`.
* `Decoder.IsClusterHalving.isLocalStochastic_residual_cond`: the pushforward law of
  `F2.support (res Φ)` conditioned on no logical error is literally `IsLocalStochastic` with
  explicit uniform per-coordinate rate
  `q_eff = max 1 ((1 - ε)⁻¹ / (e (1 - 2 e Δ √p))) * (2 e √p)`.
* `CSSCode.isLocalStochastic_xResidual_cond`, `CSSCode.isLocalStochastic_zResidual_cond`:
  `(r, c)`-LDPC CSS code specializations.
-/

open Finset Matrix SimpleGraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **Half-faulty cluster covers are rare.** In a graph `G` of maximum degree at most `Δ ≥ 1`,
under local stochastic noise `IsLocalStochastic w (fun _ => p)` with `2 e Δ √p < 1`, the
probability that a nonempty vertex set `T` has a cluster cover `P` with `#P ≤ 2 * #(P ∩ Φ)` is
at most `e^{|T| - 1} (2 √p)^{|T|} / (1 - 2 e Δ √p)`. -/
theorem prob_exists_halfFaulty_clusterCover_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset V → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) (T : Finset V) (hT : T.Nonempty) :
    ∑ Φ with ∃ P : Finset V, G.IsClusterCover T P ∧ P.card ≤ 2 * (P ∩ Φ).card, w Φ ≤
      Real.exp ((T.card : ℝ) - 1) * (2 * Real.sqrt p) ^ T.card /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := le_one_of_two_mul_exp_mul_sqrt_lt_one hΔ1 hr
  set 𝒞 : Finset (Finset V) := univ.filter fun P => G.IsClusterCover T P with h𝒞
  set lam : ℝ := Real.exp 1 * (Δ : ℝ) with hlamdef
  have hlam0 : 0 < lam := by
    have : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
    positivity
  have hlamq : 2 * lam * Real.sqrt p = 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p := by
    rw [hlamdef]; ring
  set A : ℝ := Real.exp ((T.card : ℝ) - 1) / lam ^ T.card with hAdef
  have hcount : ∀ s, T.card ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s := by
    intro s hs
    have hfilt : #(𝒞.filter fun C => C.card = s) = #(univ.filter fun C : Finset V =>
        C.card = s ∧ G.IsClusterCover T C) := by
      congr 1; ext C; simp only [h𝒞, mem_filter, mem_univ, true_and]; tauto
    rw [hfilt]
    refine (G.card_clusterCover_le hΔ T hT s).trans_eq ?_
    rw [hAdef, ← hlamdef, pow_sub₀ _ hlam0.ne' hs]
    field_simp
  have hd : ∀ C ∈ 𝒞, T.card ≤ C.card := fun C hC => card_le_card (mem_filter.1 hC).2.1
  have hpeierls := BadFamily.prob_exists_halfFaulty_le h 𝒞 hp1
    (by rw [hAdef]; positivity) hlam0.le (hlamq.symm ▸ hr) hcount hd
  have hrew : (∑ Φ with ∃ P : Finset V, G.IsClusterCover T P ∧ P.card ≤ 2 * (P ∩ Φ).card, w Φ) =
      ∑ Φ with ∃ C ∈ 𝒞, C.card ≤ 2 * (C ∩ Φ).card, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [h𝒞, mem_filter, mem_univ, true_and]
  rw [hrew]
  refine hpeierls.trans_eq ?_
  have hnum : A * (2 * lam * Real.sqrt p) ^ T.card =
      Real.exp ((T.card : ℝ) - 1) * (2 * Real.sqrt p) ^ T.card := by
    have hmul : (2 * lam * Real.sqrt p) ^ T.card = lam ^ T.card * (2 * Real.sqrt p) ^ T.card := by
      rw [← mul_pow]; congr 1; ring
    rw [hAdef, hmul, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hlam0.ne')]
  rw [hnum, hlamq]

end SimpleGraph

namespace Decoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

/-- The residual error `f + dec (H *ᵥ f)` produced by `dec` on a fault set `Φ`. -/
def residualOfSet (dec : Decoder P) (Φ : Finset ι) : ι → F2 :=
  F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)

/-- Every subset `T` of the residual error of a cluster-halving decoder is covered by a
half-faulty cluster cover in `P.adjGraph`. -/
theorem IsClusterHalving.exists_halfFaulty_clusterCover_of_subset_residual {dec : Decoder P}
    (hdec : dec.IsClusterHalving) {Φ T : Finset ι} (hT : T ⊆ F2.support (dec.residualOfSet Φ)) :
    ∃ C : Finset ι, P.adjGraph.IsClusterCover T C ∧ C.card ≤ 2 * (C ∩ Φ).card := by
  classical
  set S : Finset ι := F2.support (dec.residualOfSet Φ)
  set C : Finset ι := S.filter fun v => ∃ t ∈ T, v ∈ P.adjGraph.componentOf S t
  have hCS : C ⊆ S := filter_subset _ _
  have hTC : T ⊆ C := fun t ht =>
    mem_filter.2 ⟨hT ht, t, ht, SimpleGraph.self_mem_componentOf (hT ht)⟩
  have hcov : P.adjGraph.IsClusterCover T C := by
    refine ⟨hTC, fun v hv => ?_⟩
    obtain ⟨_, t, ht, hvt⟩ := mem_filter.1 hv
    have hcomp_sub : P.adjGraph.componentOf S t ⊆ C := fun u hu =>
      mem_filter.2 ⟨SimpleGraph.componentOf_subset P.adjGraph S t hu, t, ht, hu⟩
    have hconn := SimpleGraph.isConnectedFinset_componentOf (G := P.adjGraph) (hT ht)
    have hreach := hconn.preconnected
      ⟨t, SimpleGraph.self_mem_componentOf (hT ht)⟩ ⟨v, hvt⟩
    exact ⟨t, ht, hreach.map
      (⟨fun x => ⟨x.val, hcomp_sub x.property⟩, fun hadj => hadj⟩ :
        P.adjGraph.induce (P.adjGraph.componentOf S t : Set ι) →g
          P.adjGraph.induce (C : Set ι))⟩
  have hiso : ∀ u ∈ C, ∀ v ∈ S \ C, ¬ P.adjGraph.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨_, t, ht, hut⟩ := mem_filter.1 hu
    obtain ⟨hvS, hvNotC⟩ := mem_sdiff.1 hv
    obtain ⟨htS, huS, htu⟩ := SimpleGraph.mem_componentOf.1 hut
    have hstep : (P.adjGraph.induce (S : Set ι)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
    have hvt : v ∈ P.adjGraph.componentOf S t :=
      SimpleGraph.mem_componentOf.2 ⟨htS, hvS, htu.trans hstep.reachable⟩
    exact hvNotC (mem_filter.2 ⟨hvS, t, ht, hvt⟩)
  have hhalf := hdec.2 (F2.indicator Φ) C hCS hiso
  rw [F2.support_indicator] at hhalf
  exact ⟨C, hcov, hhalf⟩

/-- **Unconditional / joint local-stochastic residual bound** (Gottesman `1310.2984v3`, Theorem 3,
second half). For any cluster-halving decoder `dec` on a graph of max degree `≤ Δ ≥ 1` under
local stochastic noise `IsLocalStochastic w (fun _ => p)` with `2 e Δ √p < 1`, every nonempty
subset `T` appears in the residual support with probability at most
`e^{|T| - 1} (2 √p)^{|T|} / (1 - 2 e Δ √p)`. -/
theorem IsClusterHalving.prob_subset_residual_le {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {Δ : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset ι → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) (T : Finset ι) (hT : T.Nonempty) :
    ∑ Φ with T ⊆ F2.support (dec.residualOfSet Φ), w Φ ≤
      Real.exp ((T.card : ℝ) - 1) * (2 * Real.sqrt p) ^ T.card /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  classical
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _)
    (P.adjGraph.prob_exists_halfFaulty_clusterCover_le hΔ hΔ1 h hr T hT)
  simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
  exact hdec.exists_halfFaulty_clusterCover_of_subset_residual hΦ

/-- **Conditional local-stochastic residual bound given no logical error**
(Gottesman `1310.2984v3`, Theorem 3, second half; addresses
`docs/paper-gaps/gottesman14_theorem3_residual.tex`). Whenever the logical-failure bound
`ε = (|ι| / (e Δ)) (2 e Δ √p)^d / (1 - 2 e Δ √p)` satisfies `ε < 1`, the no-logical-error event
`P.L *ᵥ dec.residualOfSet Φ = 0` has positive probability `≥ 1 - ε`, and for every nonempty `T`,
`P[T ⊆ supp (dec.residualOfSet Φ) | no logical error]` is at most
`(1 - ε)⁻¹ * e^{|T| - 1} (2 √p)^{|T|} / (1 - 2 e Δ √p)`. -/
theorem IsClusterHalving.prob_subset_residual_cond_le {dec : Decoder P}
    (hdec : dec.IsClusterHalving) {Δ d : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {w : Finset ι → ℝ} {p ε : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1)
    (hε_ge : (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ≤ ε)
    (hε1 : ε < 1) :
    0 < ∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0, w Φ ∧
    ∀ T : Finset ι, T.Nonempty →
      (∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0 ∧ T ⊆ F2.support (dec.residualOfSet Φ), w Φ) /
        (∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0, w Φ) ≤
        (1 - ε)⁻¹ * (Real.exp ((T.card : ℝ) - 1) * (2 * Real.sqrt p) ^ T.card /
          (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) := by
  classical
  have hfail : ∑ Φ with P.L *ᵥ dec.residualOfSet Φ ≠ 0, w Φ ≤ ε :=
    (hdec.prob_logicalFail_le hΔ hΔ1 hd hd1 h hr).trans hε_ge
  have hsum : (∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0, w Φ) +
      (∑ Φ with P.L *ᵥ dec.residualOfSet Φ ≠ 0, w Φ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, h.sum_eq_one]
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  have hok_ge : 1 - ε ≤ ∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0, w Φ := by linarith
  have hok_pos : 0 < ∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0, w Φ := h1ε.trans_le hok_ge
  refine ⟨hok_pos, fun T hT => ?_⟩
  have hjoint :
      ∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0 ∧ T ⊆ F2.support (dec.residualOfSet Φ), w Φ ≤
      Real.exp ((T.card : ℝ) - 1) * (2 * Real.sqrt p) ^ T.card /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _)
      (hdec.prob_subset_residual_le hΔ hΔ1 h hr T hT)
    simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
    exact hΦ.2
  have hnum0 :
      0 ≤ ∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0 ∧ T ⊆ F2.support (dec.residualOfSet Φ), w Φ :=
    sum_nonneg fun _ _ => h.nonneg _
  rw [div_eq_inv_mul]
  calc (∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0, w Φ)⁻¹ *
        (∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0 ∧ T ⊆ F2.support (dec.residualOfSet Φ), w Φ)
      ≤ (1 - ε)⁻¹ *
        (∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0 ∧ T ⊆ F2.support (dec.residualOfSet Φ), w Φ) :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ hok_pos h1ε).2 hok_ge) hnum0
    _ ≤ (1 - ε)⁻¹ * (Real.exp ((T.card : ℝ) - 1) * (2 * Real.sqrt p) ^ T.card /
          (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) :=
        mul_le_mul_of_nonneg_left hjoint (inv_nonneg.2 h1ε.le)

/-- Pushforward distribution of `F2.support (dec.residualOfSet Φ)` conditioned on no logical
error. -/
noncomputable def condResidualDist (dec : Decoder P) (w : Finset ι → ℝ) : Finset ι → ℝ :=
  fun R =>
    (∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0 ∧ F2.support (dec.residualOfSet Φ) = R, w Φ) /
      (∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0, w Φ)

/-- **Literal `IsLocalStochastic` law of the conditional residual error**
(Gottesman `1310.2984v3`, Theorem 3, second half). Under the hypotheses of
`prob_subset_residual_cond_le`, the conditional residual distribution `dec.condResidualDist w` is
`IsLocalStochastic` with uniform per-coordinate rate
`q_eff = max 1 ((1 - ε)⁻¹ / (e (1 - 2 e Δ √p))) * (2 e √p)`. In particular, as `p → 0` with
bounded `ε < 1`, `q_eff = O(√p)` can be made smaller than any target `p₀ / 3`. -/
theorem IsClusterHalving.isLocalStochastic_residual_cond {dec : Decoder P}
    (hdec : dec.IsClusterHalving) {Δ d : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {w : Finset ι → ℝ} {p ε : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1)
    (hε_ge : (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ≤ ε)
    (hε1 : ε < 1) :
    IsLocalStochastic (dec.condResidualDist w)
      (fun _ => max 1 ((1 - ε)⁻¹ / (Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p))) *
        (2 * Real.exp 1 * Real.sqrt p)) := by
  classical
  obtain ⟨hok_pos, hcond⟩ :=
    hdec.prob_subset_residual_cond_le hΔ hΔ1 hd hd1 h hr hε_ge hε1
  have h1r : 0 < 1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p := by linarith
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  set Z : ℝ := ∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0, w Φ
  set c : ℝ := max 1 ((1 - ε)⁻¹ / (Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_ge : (1 - ε)⁻¹ / (Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) ≤ c :=
    le_max_right _ _
  have hpush : ∀ T : Finset ι,
      ∑ R with T ⊆ R, dec.condResidualDist w R =
        (∑ Φ with P.L *ᵥ dec.residualOfSet Φ = 0 ∧
            T ⊆ F2.support (dec.residualOfSet Φ), w Φ) / Z := by
    intro T
    simp only [condResidualDist, ← Finset.sum_div]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := univ.filter fun Φ =>
        P.L *ᵥ dec.residualOfSet Φ = 0 ∧ T ⊆ F2.support (dec.residualOfSet Φ))
      (t := univ.filter fun R : Finset ι => T ⊆ R)
      (g := fun Φ => F2.support (dec.residualOfSet Φ))
      (f := w)
      (fun Φ hΦ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hΦ).2.2⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun R hR => Finset.sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and] at hR ⊢
    constructor
    · rintro ⟨hL, rfl⟩; exact ⟨⟨hL, hR⟩, rfl⟩
    · rintro ⟨⟨hL, _⟩, rfl⟩; exact ⟨hL, rfl⟩
  refine
    { nonneg := fun R =>
        div_nonneg (sum_nonneg fun _ _ => h.nonneg _) hok_pos.le
      sum_eq_one := by
        have h0 := hpush ∅
        have hall : (univ.filter fun R : Finset ι => ∅ ⊆ R) = univ := by ext R; simp
        have hok : (univ.filter fun Φ => P.L *ᵥ dec.residualOfSet Φ = 0 ∧
            ∅ ⊆ F2.support (dec.residualOfSet Φ)) =
            univ.filter fun Φ => P.L *ᵥ dec.residualOfSet Φ = 0 := by ext Φ; simp
        rw [hall, hok] at h0
        rw [h0, div_self hok_pos.ne']
      sum_superset_le := fun T => ?_ }
  rw [hpush T, prod_const]
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have hok : (univ.filter fun Φ => P.L *ᵥ dec.residualOfSet Φ = 0 ∧
        ∅ ⊆ F2.support (dec.residualOfSet Φ)) =
        univ.filter fun Φ => P.L *ᵥ dec.residualOfSet Φ = 0 := by ext Φ; simp
    rw [hok, div_self hok_pos.ne', card_empty, pow_zero]
  · refine (hcond T hT).trans ?_
    have hexp_eq : Real.exp ((T.card : ℝ) - 1) = (Real.exp 1) ^ T.card / Real.exp 1 := by
      rw [Real.exp_sub, ← Real.exp_natCast_mul, mul_one]
    have hrew : (1 - ε)⁻¹ * (Real.exp ((T.card : ℝ) - 1) * (2 * Real.sqrt p) ^ T.card /
          (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) =
        ((1 - ε)⁻¹ / (Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p))) *
          (2 * Real.exp 1 * Real.sqrt p) ^ T.card := by
      rw [hexp_eq]
      have hmul : (Real.exp 1) ^ T.card * (2 * Real.sqrt p) ^ T.card =
          (2 * Real.exp 1 * Real.sqrt p) ^ T.card := by
        rw [← mul_pow]; congr 1; ring
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      rw [div_mul_eq_mul_div, hmul]
      field_simp [he, h1r.ne', h1ε.ne']
    rw [hrew, mul_pow c]
    have hc_pow : c ≤ c ^ T.card := le_self_pow₀ hc1 hT.card_pos.ne'
    have hbase : 0 ≤ (2 * Real.exp 1 * Real.sqrt p) ^ T.card := by positivity
    exact mul_le_mul_of_nonneg_right (hc_ge.trans hc_pow) hbase

/-- Specialization of `isLocalStochastic_residual_cond` to minimum-weight decoders. -/
theorem IsMinWeight.isLocalStochastic_residual_cond {dec : Decoder P} (hmin : dec.IsMinWeight)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {w : Finset ι → ℝ} {p ε : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1)
    (hε_ge : (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ≤ ε)
    (hε1 : ε < 1) :
    IsLocalStochastic (dec.condResidualDist w)
      (fun _ => max 1 ((1 - ε)⁻¹ / (Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p))) *
        (2 * Real.exp 1 * Real.sqrt p)) :=
  hmin.isClusterHalving.isLocalStochastic_residual_cond hΔ hΔ1 hd hd1 h hr hε_ge hε1

end Decoder

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gottesman Theorem 3 (part 2) for `(r, c)`-LDPC CSS codes, `X`-error sector**:
conditioned on no `X`-logical error, the residual error of any cluster-halving decoder is
literally `IsLocalStochastic` with explicit uniform per-qubit rate `O(√p)`. -/
theorem isLocalStochastic_xResidual_cond {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : Decoder (C.xDistProblem HZ)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d)
    {w : Finset ι → ℝ} {p ε : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1)
    (hε_ge : (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ≤ ε)
    (hε1 : ε < 1) :
    IsLocalStochastic (dec.condResidualDist w)
      (fun _ => max 1 ((1 - ε)⁻¹ /
          (Real.exp 1 * (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p))) *
        (2 * Real.exp 1 * Real.sqrt p)) :=
  hdec.isLocalStochastic_residual_cond
    ((C.xDistProblem HZ).degree_adjGraph_le hrow hcol) hrc
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hd1 h hr hε_ge hε1

/-- **Gottesman Theorem 3 (part 2) for `(r, c)`-LDPC CSS codes, `Z`-error sector**:
conditioned on no `Z`-logical error, the residual error of any cluster-halving decoder is
literally `IsLocalStochastic` with explicit uniform per-qubit rate `O(√p)`. -/
theorem isLocalStochastic_zResidual_cond {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : Decoder (C.zDistProblem HX)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d)
    {w : Finset ι → ℝ} {p ε : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1)
    (hε_ge : (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ≤ ε)
    (hε1 : ε < 1) :
    IsLocalStochastic (dec.condResidualDist w)
      (fun _ => max 1 ((1 - ε)⁻¹ /
          (Real.exp 1 * (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p))) *
        (2 * Real.exp 1 * Real.sqrt p)) :=
  C.dual.isLocalStochastic_xResidual_cond hX hdec hrow hcol hrc hd hd1 h hr hε_ge hε1

end CSSCode

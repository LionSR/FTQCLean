/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.WeightedMatching

/-!
# Weighted matching with arbitrary weights

`FT/Decoding/Matching/WeightedMatching.lean` bounds the failure probability of a matching decoder
whose costs `-log (ε e)` come from the bounds `ε e` for the rates of the links. A decoder can also
use other costs, for example the same cost for every link (matching of minimum weight, `1206.0800`),
or costs that are fixed while the rates change. Here the cost of the link `e` is `-log (y e)` for
any weights `0 < y e ≤ 1`.

Let the link `e` have rate at most `r e`. A given path is contained in the residual error of the
decoder with probability at most `∏ (r e / y e + y e)`. With `y = √r` this is `∏ 2 √(r e)`, the
least value. The failure probability decays exponentially in the distance if, for some `ρ < 1`, the
sum of `c e / (ρ + c e)` with `c e = r e / y e + y e` over the links at a vertex is at most `1` for
every vertex.

## Main definitions

* `MatchingGraph.linkFactor r y e`: the factor `r e / y e + y e` of a link.

## Main statements

* `MatchingGraph.prob_halfFaulty_le_of_weight`: the probability for one path.
* `MatchingGraph.prob_logicalFail_le_of_weight`: the bound `|S| κ² K ρ ^ (d - 1) / (1 - ρ)` on the
  probability of a logical error.
* `MatchingGraph.div_add_le_of_div_one_add_le`: a condition for `ρ = 1` with some room gives the
  condition for a smaller `ρ`.
-/

open Finset Matrix

/-- A decoder of least cost for the costs `c` has least cost for the costs `a c`, `a ≥ 0`. -/
theorem Decoder.IsMinCost.const_mul {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
    {P : DistProblem Con Obs ι} {c : ι → ℝ} {dec : Decoder P} (h : dec.IsMinCost c) {a : ℝ}
    (ha : 0 ≤ a) : dec.IsMinCost fun μ => a * c μ := by
  have hF : ∀ e : ι → F2, F2.cost (fun μ => a * c μ) e = a * F2.cost c e := fun e => by
    simp only [F2.cost, mul_sum, mul_ite, mul_zero]
  refine ⟨h.1, fun f e he => ?_⟩
  rw [hF, hF]
  exact mul_le_mul_of_nonneg_left (h.2 f e he) ha

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι}

/-- The factor of a link with the rate `r e` and the cost `-log (y e)` in the bound for the
probability of a path. -/
noncomputable def linkFactor (r y : Sym2 V → ℝ) (e : Sym2 V) : ℝ := r e / y e + y e

theorem linkFactor_nonneg {r y : Sym2 V → ℝ} (hr : ∀ e, 0 ≤ r e) (hy : ∀ e, 0 ≤ y e)
    (e : Sym2 V) : 0 ≤ linkFactor r y e := add_nonneg (div_nonneg (hr e) (hy e)) (hy e)

/-- If `∑ c / (1 + c) ≤ ρ` then `∑ c / (ρ + c) ≤ 1`, for `ρ ≤ 1`. -/
theorem div_add_le_of_div_one_add_le {α : Type*} {s : Finset α} {c : α → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hc : ∀ x ∈ s, 0 ≤ c x) (h : ∑ x ∈ s, c x / (1 + c x) ≤ ρ) :
    ∑ x ∈ s, c x / (ρ + c x) ≤ 1 := by
  calc ∑ x ∈ s, c x / (ρ + c x) ≤ ∑ x ∈ s, ρ⁻¹ * (c x / (1 + c x)) := by
        refine sum_le_sum fun x hx => ?_
        have h0 := hc x hx
        rw [inv_mul_eq_div, div_div]
        exact div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith)
    _ ≤ 1 := by rw [← mul_sum, inv_mul_le_iff₀ hρ, mul_one]; exact h

variable [DecidableEq ι]

open Classical in
/-- **Rate interpolation for one path.** If a half-cost witness must use
at least `j` links and every link rate is decreased by a common factor
`z ≤ 1`, the product bound improves by `z ^ j`. -/
theorem prob_halfFaulty_le_scaled [DecidableEq V] {w : Finset ι → ℝ} {q : ι → ℝ}
    (hw : IsLocalStochastic w q) (lab : ι → Option (Sym2 V)) {r y : Sym2 V → ℝ}
    {E : Finset (Sym2 V)} {T : Sym2 V → Prop} {κ : ℝ} (hκ : 1 ≤ κ) (hr : ∀ e ∈ E, 0 ≤ r e)
    (hy : ∀ e ∈ E, 0 < y e)
    {z : ℝ} {j : ℕ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hcount : ∀ C ⊆ E, 2 * ∑ e ∈ C, Real.log (y e) ≤ ∑ e ∈ E, Real.log (y e) → j ≤ C.card)
    (hrate : ∀ e ∈ E, linkRate lab q e ≤ z * ((if T e then κ else 1) * r e))
    (hT : (E.filter T).card ≤ 2) :
    eventProb w (fun Φ => ∃ C ⊆ E, (∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e) ∧
        2 * ∑ e ∈ C, Real.log (y e) ≤ ∑ e ∈ E, Real.log (y e)) ≤
      z ^ j * κ ^ 2 * ∏ e ∈ E, linkFactor r y e := by
  have hq : ∀ μ, 0 ≤ q μ := hw.rate_nonneg
  have hterm : ∀ C ∈ E.powerset, 0 ≤ z ^ j * κ ^ 2 * ((∏ e ∈ C, r e / y e) * ∏ e ∈ E \ C, y e) := by
    intro C hC
    refine mul_nonneg (by positivity) (mul_nonneg (prod_nonneg fun e he => ?_)
      (prod_nonneg fun e he => (hy e (mem_sdiff.1 he).1).le))
    exact div_nonneg (hr e (mem_powerset.1 hC he)) (hy e (mem_powerset.1 hC he)).le
  have hC : ∀ C ∈ E.powerset.filter fun C => 2 * ∑ e ∈ C, Real.log (y e) ≤ ∑ e ∈ E, Real.log (y e),
      eventProb w (fun Φ => ∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e) ≤
        z ^ j * κ ^ 2 * ((∏ e ∈ C, r e / y e) * ∏ e ∈ E \ C, y e) := by
    intro C hC
    obtain ⟨hCE, hlog⟩ := mem_filter.1 hC
    rw [mem_powerset] at hCE
    have hpC : 0 < ∏ e ∈ C, y e := prod_pos fun e he => hy e (hCE he)
    have hpD : 0 < ∏ e ∈ E \ C, y e := prod_pos fun e he => hy e (mem_sdiff.1 he).1
    have h1 : ∏ e ∈ C, y e ≤ ∏ e ∈ E \ C, y e := by
      refine (Real.log_le_log_iff hpC hpD).1 ?_
      rw [Real.log_prod fun e he => (hy e (hCE he)).ne',
        Real.log_prod fun e he => (hy e (mem_sdiff.1 he).1).ne']
      have := sum_sdiff (f := fun e => Real.log (y e)) hCE
      linarith
    have h2 : ∏ e ∈ C, (if T e then κ else 1) ≤ κ ^ 2 := by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
      exact pow_le_pow_right₀ hκ ((card_le_card (filter_subset_filter _ hCE)).trans hT)
    have hrC : 0 ≤ ∏ e ∈ C, r e / y e :=
      prod_nonneg fun e he => div_nonneg (hr e (hCE he)) (hy e (hCE he)).le
    have h3 : ∏ e ∈ C, r e = (∏ e ∈ C, r e / y e) * ∏ e ∈ C, y e := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun e he => (div_mul_cancel₀ _ (hy e (hCE he)).ne').symm
    calc eventProb w (fun Φ => ∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e)
        ≤ ∏ e ∈ C, linkRate lab q e := by
          rw [← sum_filter_eq_eventProb]
          exact hw.sum_forall_mem_label_le lab C
      _ ≤ ∏ e ∈ C, z * ((if T e then κ else 1) * r e) :=
          prod_le_prod₀ (fun e _ => linkRate_nonneg hq e) fun e he => hrate e (hCE he)
      _ = z ^ C.card * (∏ e ∈ C, if T e then κ else 1) * ∏ e ∈ C, r e := by
          rw [prod_mul_distrib,prod_const,prod_mul_distrib,mul_assoc]
      _ ≤ z ^ j * κ ^ 2 * ((∏ e ∈ C, r e / y e) * ∏ e ∈ E \ C, y e) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (pow_nonneg hz _) |>.trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz hz1 (hcount C hCE hlog))
              (sq_nonneg κ))) (h3.trans_le (mul_le_mul_of_nonneg_left h1 hrC))
            (prod_nonneg fun e he => hr e (hCE he)) (by positivity)
  refine (eventProb_le_sum hw.nonneg _
    (fun C Φ => ∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e) (fun Φ ⟨C, hCE, h1, h2⟩ =>
      ⟨C, mem_filter.2 ⟨mem_powerset.2 hCE, h2⟩, h1⟩) hC).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun C hC _ => hterm C hC).trans_eq ?_
  rw [← mul_sum]
  simp only [linkFactor]
  rw [prod_add]

open Classical in
/-- **A given set `E` of links has half of its cost on links that occurred** with probability at
most `κ² ∏ (r e / y e + y e)`, for links of cost `-log (y e)` and rate at most `r e`; at most two of
the links have a larger rate, by a factor of at most `κ`. -/
theorem prob_halfFaulty_le_of_weight [DecidableEq V] {w : Finset ι → ℝ} {q : ι → ℝ}
    (hw : IsLocalStochastic w q) (lab : ι → Option (Sym2 V)) {r y : Sym2 V → ℝ}
    {E : Finset (Sym2 V)} {T : Sym2 V → Prop} {κ : ℝ} (hκ : 1 ≤ κ) (hr : ∀ e ∈ E, 0 ≤ r e)
    (hy : ∀ e ∈ E, 0 < y e) (hrate : ∀ e ∈ E, linkRate lab q e ≤ (if T e then κ else 1) * r e)
    (hT : (E.filter T).card ≤ 2) :
    eventProb w (fun Φ => ∃ C ⊆ E, (∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e) ∧
        2 * ∑ e ∈ C, Real.log (y e) ≤ ∑ e ∈ E, Real.log (y e)) ≤
      κ ^ 2 * ∏ e ∈ E, linkFactor r y e := by
  simpa only [one_pow,one_mul] using prob_halfFaulty_le_scaled hw lab hκ hr hy
    (j := 0) zero_le_one le_rfl (fun _ _ _ => Nat.zero_le _)
    (fun e he => (hrate e he).trans_eq (one_mul _).symm) hT

variable [AddCommGroup V] (G : MatchingGraph P V) {r y : Sym2 V → ℝ}

open Classical in
/-- Rate interpolation for a walk with at least `j` links in
each half-cost witness. -/
theorem prob_halfFaultyWalk_le_scaled [DecidableEq V] (hr : ∀ e, 0 ≤ r e) (hy : ∀ e, 0 ≤ y e)
    (hy0 : ∀ μ e, G.lab μ = some e → 0 < y e) {w : Finset ι → ℝ} {q : ι → ℝ}
    (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    {z : ℝ} {j : ℕ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hrate : ∀ e, linkRate G.lab q e ≤ z * (G.boundaryFactor κ e * r e)) (a : V) (l : List V)
    (hcount : ∀ E : Finset (Sym2 V), (∀ e ∈ E, ∃ μ, G.lab μ = some e) → l.length = E.card →
      ∀ C ⊆ E, 2 * ∑ e ∈ C, Real.log (y e) ≤ ∑ e ∈ E, Real.log (y e) → j ≤ C.card) :
    eventProb w (G.HalfFaultyWalk y a l) ≤
      z ^ j * κ ^ 2 * ((stepEdges a l).map (linkFactor r y)).prod := by
  by_cases hg : (∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
      ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2
  · have h1 := prob_halfFaulty_le_scaled hw G.lab hκ (E := (stepEdges a l).toFinset)
      (r := r) (y := y) (fun e _ => hr e) (fun e he => by
        obtain ⟨μ, hμ⟩ := hg.1 e (List.mem_toFinset.1 he)
        exact hy0 μ e hμ)
      hz hz1 (hcount _ (fun e he => hg.1 e (List.mem_toFinset.mp he)) (by
        rw [List.toFinset_card_of_nodup hg.2.1,length_stepEdges])) (fun e _ => hrate e) hg.2.2
    refine (eventProb_mono hw.nonneg fun Φ h => h.2).trans (h1.trans_eq ?_)
    rw [List.prod_toFinset _ hg.2.1]
  · rw [eventProb_eq_zero fun Φ h => hg h.1]
    have : 0 ≤ ((stepEdges a l).map (linkFactor r y)).prod := List.prod_nonneg fun z hz => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
      exact linkFactor_nonneg hr hy x
    positivity

open Classical in
/-- The probability of `HalfFaultyWalk` is at most `κ² ∏ (r e / y e + y e)` over the edges `e` of
the walk. -/
theorem prob_halfFaultyWalk_le_of_weight [DecidableEq V] (hr : ∀ e, 0 ≤ r e) (hy : ∀ e, 0 ≤ y e)
    (hy0 : ∀ μ e, G.lab μ = some e → 0 < y e) {w : Finset ι → ℝ} {q : ι → ℝ}
    (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * r e) (a : V) (l : List V) :
    eventProb w (G.HalfFaultyWalk y a l) ≤
      κ ^ 2 * ((stepEdges a l).map (linkFactor r y)).prod := by
  simpa only [one_pow,one_mul] using G.prob_halfFaultyWalk_le_scaled hr hy hy0 hw hκ
    (j := 0) zero_le_one le_rfl (fun e => (hrate e).trans_eq (one_mul _).symm) a l
    (fun _ _ _ _ _ _ => Nat.zero_le _)

/-- The walks of length `n + 1` from `a` together have probability at most `κ² K ρ ^ n`. -/
theorem prob_exists_word_le_of_weight [DecidableEq V] {steps : Finset V}
    (hneg : ∀ x ∈ steps, -x ∈ steps) (hr : ∀ e, 0 ≤ r e) (hy : ∀ e, 0 ≤ y e)
    (hy0 : ∀ μ e, G.lab μ = some e → 0 < y e) {w : Finset ι → ℝ} {q : ι → ℝ}
    (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * r e) {ρ K : ℝ} (hρ0 : 0 < ρ)
    (hsum : ∀ u, ∑ x ∈ steps, linkFactor r y s(u, u + x) / (ρ + linkFactor r y s(u, u + x)) ≤ 1)
    (hK0 : 0 ≤ K) (hK : ∀ u, ∀ x ∈ steps, ρ + linkFactor r y s(u, u + x) ≤ K) (a : V) (n : ℕ) :
    eventProb w (fun Φ => ∃ l ∈ NBWord.words (negStep hneg) (n + 1),
      G.HalfFaultyWalk y a (l.map Subtype.val) Φ) ≤ κ ^ 2 * (K * ρ ^ n) := by
  let act : V → steps → V := fun u x => u + x.val
  let W : V → steps → ℝ := fun u x => linkFactor r y s(u, u + x.val)
  have hW : ∀ (l : List steps) (a : V),
      ((stepEdges a (l.map Subtype.val)).map (linkFactor r y)).prod =
        NBWord.weight act W a l := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons x l ih => intro a; simp only [List.map_cons, stepEdges_cons, List.prod_cons, ih]; rfl
  have h1 : ∀ l ∈ NBWord.words (negStep hneg) (n + 1),
      eventProb w (G.HalfFaultyWalk y a (l.map Subtype.val)) ≤
        κ ^ 2 * NBWord.weight act W a l := fun l _ =>
    hW l a ▸ G.prob_halfFaultyWalk_le_of_weight hr hy hy0 hw hκ hrate a (l.map Subtype.val)
  have h2 : ∑ l ∈ NBWord.words (negStep hneg) (n + 1), NBWord.weight act W a l ≤ K * ρ ^ n := by
    refine NBWord.sum_words_le (fun u x => linkFactor_nonneg hr hy _) (fun u x => ?_) hρ0
      (fun u => ?_) hK0 (fun u (x : steps) => hK u x.val x.property) n a
    · simp only [act, negStep, add_neg_cancel_right, Sym2.eq_swap]
    · exact (sum_coe_sort steps fun x => linkFactor r y s(u, u + x) /
        (ρ + linkFactor r y s(u, u + x))).trans_le (hsum u)
  refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) h1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

open Classical in
/-- **Threshold bound for matching with arbitrary weights.** Let the noise be local stochastic, let
the rate of every link `e` be at most `r e` (at most `κ r e` if the link touches the boundary), and
let the decoder minimize the cost `-log (y e)`. If `∑ e, c e / (ρ + c e) ≤ 1` with
`c e = r e / y e + y e` for the edges `e` at every vertex, with `ρ < 1`, and if every path from `A`
to `B` has at least `d` links, then a logical error has probability at most
`|S| κ² K ρ ^ (d - 1) / (1 - ρ)`, where `S` contains the vertices of `A` at which a link ends. -/
theorem prob_logicalFail_le_of_weight [DecidableEq V] {steps : Finset V}
    (hneg : ∀ x ∈ steps, -x ∈ steps) (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hr : ∀ e, 0 ≤ r e) (hy : ∀ e, 0 ≤ y e) (hy1 : ∀ μ e, G.lab μ = some e → y e ≤ 1)
    (hy0 : ∀ μ e, G.lab μ = some e → 0 < y e)
    {h : V →+ ℤ} (hh : ∀ x ∈ steps, h x ≤ 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    {S : Finset V} (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost y))
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * r e)
    {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ steps, linkFactor r y s(u, u + x) / (ρ + linkFactor r y s(u, u + x)) ≤ 1)
    (hK0 : 0 ≤ K) (hK : ∀ u, ∀ x ∈ steps, ρ + linkFactor r y s(u, u + x) ≤ K) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      S.card * (κ ^ 2 * (K * (ρ ^ (d - 1) / (1 - ρ)))) := by
  rw [sum_filter_eq_eventProb, ← nsmul_eq_mul, ← sum_const]
  refine eventProb_le_sum hw.nonneg S _
    (fun Φ hΦ => G.exists_halfFaultyWalk hneg hsteps hy1 hy0 hh hA hB hd hS hdec hΦ) fun a _ => ?_
  have hstep : ∀ n ∈ Icc d (Fintype.card ι),
      eventProb w (fun Φ => ∃ l ∈ NBWord.words (negStep hneg) n,
        G.HalfFaultyWalk y a (l.map Subtype.val) Φ) ≤ κ ^ 2 * (K * ρ ^ (n - 1)) := by
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (mem_Icc.1 hn).1; omega⟩
    exact G.prob_exists_word_le_of_weight hneg hr hy hy0 hw hκ hrate hρ0 hsum hK0 hK a n
  refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) hstep).trans ?_
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK0) (by positivity)
  calc ∑ n ∈ Icc d (Fintype.card ι), ρ ^ (n - 1)
      = ∑ n ∈ Ico (d - 1) (Fintype.card ι), ρ ^ n := by
        refine sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
          (intro n hn; simp only [mem_Icc, mem_Ico] at *; omega)
    _ ≤ ρ ^ (d - 1) / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ0.le hρ1

end MatchingGraph

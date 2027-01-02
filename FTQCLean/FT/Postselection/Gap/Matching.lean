/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.WeightedMatching
import FTQCLean.FT.Postselection.Gap.MinimumCost
import FTQCLean.FT.Counting.Peierls

/-!
# Postselected matching: the exponent of accepted failures

A minimum-cost matching decoder that rejects a syndrome if the gap is at most `γ`. With the costs
`-log (rate)` of the links, the counting argument for the matching threshold changes only by a
constant factor:

* a run that is **accepted and fails** has probability at most `e^(-γ/2)` times the bound for the
  failure of the matching decoder (`MatchingGraph.prob_accepted_fail_le`);
* a run is **rejected** with probability at most `e^(γ/2)` times this bound
  (`MatchingGraph.prob_rejected_le`).

With the bound `C ρ ^ d` and `γ = 2 g d log (1/ρ)`, `0 ≤ g < 1`, the two probabilities are at most
`C ρ ^ ((1 + g) d)` and `C ρ ^ ((1 - g) d)`. So below the matching threshold the exponent grows by
the factor `1 + g`, while the probability of rejection still vanishes exponentially.

## The argument

Let `n` be a correction in the wrong class. The residual error contains a path `P` from one boundary
to the other, and adding `P` to `n` changes the class. If `n` cannot be improved by more than `δ` by
a logical operator, the links of `P` that occurred have cost at least `(cost P - δ) / 2`. For an
accepted failure `n` is the output of the decoder and `δ = -γ`. For a rejected syndrome `n` is one
of the two best corrections of different classes and `δ = γ`.

## Comparison with the literature

Chen et al., arXiv:2510.05222, find numerically that postselection raises the logical failure rate
to a power `b ≥ 2`, and support it with a large-deviation principle that they do not prove. The
complementary gap is used by Gidney, Newman, Brooks and Jones, arXiv:2312.04522. Meister, Pattison
and Preskill, arXiv:2405.07433, prove both bounds for the repetition code with independent bit flips
(Theorem 14), with the exponents `(1 + δ) / 2` and `(1 - δ) / 2` in the number of faults. For the
surface code they prove a bound for one syndrome (Theorem 13), and none for these probabilities.
The theorems here are bounds of Peierls type below an explicit rate; they do not
give the rate function or the behaviour close to the threshold. The factor `1 + g` is exact
for equal costs in the number of faults (`FTQCLean/FT/Postselection/Gap/MinimumCost.lean`).
-/

open Finset Matrix

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} [AddCommGroup V] (G : MatchingGraph P V) {ε : Sym2 V → ℝ}

open Classical in
/-- **A biased wrong correction gives a path from `A` to `B`** on which the links that occurred have
at least half of the cost, up to `δ`. The form with the end of the path. -/
theorem exists_biased_path_end [DecidableEq ι] [DecidableEq V] {steps : Finset V}
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hAB : ∀ v ∈ G.A, v ∉ G.B)
    {δ : ℝ} {Φ : Finset ι} {n : ι → F2}
    (hn : P.IsBiased (G.linkCost ε) δ (F2.indicator Φ) n) :
    ∃ a ∈ G.A, (∃ μ e, G.lab μ = some e ∧ a ∈ e) ∧ ∃ l : List V, (∀ x ∈ l, x ∈ steps) ∧
      a + l.sum ∈ G.B ∧ (∀ e ∈ stepEdges a l, ∀ v ∈ e, v ∈ G.A ∪ G.B → v = a ∨ v = a + l.sum) ∧
      0 < l.length ∧ l.length ≤ Fintype.card ι ∧
      (∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
      ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2 ∧
      ∃ C ⊆ (stepEdges a l).toFinset, (∀ e ∈ C, ∃ μ ∈ Φ, G.lab μ = some e) ∧
        2 * ∑ e ∈ C, Real.log (ε e) ≤
          ∑ e ∈ (stepEdges a l).toFinset, Real.log (ε e) + δ := by
  have hfail := hn.wrong
  set f : ι → F2 := F2.indicator Φ
  set r : ι → F2 := f + n
  have hHr : P.H *ᵥ r = 0 := by
    rw [show r = f + n from rfl, mulVec_add, hn.syndrome, F2.vec_add_self]
  obtain ⟨R, hR, hRcard, hsum⟩ := exists_oddLinks G.lab r
  have heven : ∀ v, v ∉ G.A → v ∉ G.B → ∑ e ∈ R, e.incidence {v} = 0 := by
    intro v hvA hvB
    by_cases hv : ∃ d, G.pos d = v
    · obtain ⟨d, rfl⟩ := hv
      rw [← hsum]
      have := congrFun hHr d
      simpa only [mulVec, dotProduct, G.H_eq, Pi.zero_apply] using this
    · refine sum_eq_zero fun e he => Sym2.incidence_eq_zero_of_forall_notMem ?_
      rintro u hu rfl
      obtain ⟨μ, -, hμ⟩ := hR e he
      exact hv (G.interior μ e hμ _ hu hvA hvB)
  have hodd : ∑ e ∈ R, e.incidence G.A ≠ 0 := by
    intro h0
    apply hfail
    funext o
    rw [← hsum] at h0
    simpa only [mulVec, dotProduct, G.L_eq, Pi.zero_apply] using h0
  obtain ⟨a, ha, b, hb, p, hp, hends⟩ := exists_isPath_of_relativeCycle heven hodd
  have hpR : ∀ e ∈ p.edges, e ∈ R := fun e he => by
    have := p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact mem_coe.1 this.1
  obtain ⟨l, hl, hlb, hlstep⟩ := exists_stepEdges_eq_edges p
  have hlsteps : ∀ x ∈ l, x ∈ steps := by
    intro x hx
    obtain ⟨u, hu⟩ := hlstep x hx
    obtain ⟨μ, -, hμ⟩ := hR _ (hpR _ hu)
    simpa using hsteps μ _ _ hμ
  have hnodup : (stepEdges a l).Nodup := hl ▸ hp.isTrail.edges_nodup
  have hlen : 0 < l.length := by
    rcases l with _ | ⟨x, l⟩
    · rw [List.sum_nil, add_zero] at hlb
      exact absurd hb (hAB b (hlb ▸ ha))
    · simp
  have hsubR : (stepEdges a l).toFinset ⊆ R := fun e he =>
    hpR e (hl ▸ List.mem_toFinset.1 he)
  have hne : (stepEdges a l) ≠ [] := by
    rw [ne_eq, ← List.length_eq_zero_iff, length_stepEdges]
    omega
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne
  refine ⟨a, ha, ?_, l, hlsteps, hlb ▸ hb, fun e he v hv hvAB => ?_,
    hlen, ?_, fun e he => ?_, hnodup, ?_, ?_⟩
  · have hpos := hlen
    cases l with
    | nil => simp at hpos
    | cons x l =>
      obtain ⟨μ, -, hμ⟩ := hR _ (hsubR (List.mem_toFinset.2 (List.mem_cons_self)))
      exact ⟨μ, _, hμ, Sym2.mem_mk_left _ _⟩
  · rw [hl] at he
    rw [hlb]
    exact hends v (p.mem_support_of_mem_edges he hv) hvAB
  · rw [← length_stepEdges a l, ← List.toFinset_card_of_nodup hnodup]
    exact (card_le_card hsubR).trans hRcard
  · obtain ⟨μ, -, hμ⟩ := hR _ (hsubR (List.mem_toFinset.2 he))
    exact ⟨μ, hμ⟩
  · rw [hl]
    exact card_filter_edges_touch_le_two hp hends
  -- one fault of the residual error on every link of the path
  set E := (stepEdges a l).toFinset
  have hchoice : ∀ e ∈ E, ∃ μ, r μ ≠ 0 ∧ G.lab μ = some e := fun e he => hR e (hsubR he)
  have : Nonempty ι := ⟨(hchoice e₀ (List.mem_toFinset.2 he₀)).choose⟩
  choose! g hg using hchoice
  have hginj : Set.InjOn g E := fun e he e' he' heq => by
    have h1 := (hg e he).2
    rw [heq, (hg e' he').2] at h1
    exact (Option.some_injective _ h1).symm
  have hcost : ∀ e ∈ E, G.linkCost ε (g e) = -Real.log (ε e) := fun e he => by
    simp [linkCost, (hg e he).2]
  have hclosed : P.H *ᵥ F2.indicator (E.image g) = 0 := by
    funext d
    simp only [mulVec, dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero, sum_ite_mem,
      univ_inter, Pi.zero_apply]
    rw [sum_image hginj, sum_congr rfl fun e he => by rw [G.H_eq, (hg e he).2]]
    simp only [Option.elim_some]
    rw [List.sum_toFinset _ hnodup, sum_incidence_stepEdges, hlb]
    refine Sym2.incidence_eq_zero_of_iff (iff_of_false ?_ ?_)
    · rintro rfl
      exact G.pos_notMem d (Or.inl ha)
    · rintro rfl
      exact G.pos_notMem d (Or.inr hb)
  have hab : a ∉ G.B ∧ b ∉ G.A := ⟨hAB a ha, fun h' => hAB b h' hb⟩
  have hlogical : P.L *ᵥ F2.indicator (E.image g) ≠ 0 := by
    obtain ⟨o, -⟩ := Function.ne_iff.1 hfail
    refine Function.ne_iff.2 ⟨o, ?_⟩
    simp only [mulVec, dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero, sum_ite_mem,
      univ_inter, Pi.zero_apply]
    rw [sum_image hginj, sum_congr rfl fun e he => by rw [G.L_eq, (hg e he).2]]
    simp only [Option.elim_some]
    rw [List.sum_toFinset _ hnodup, sum_incidence_stepEdges, hlb, Sym2.incidence_mk]
    simp [ha, hab.2]
  have hhalf := hn.cost_le_two_mul (s := E.image g)
    (fun μ hμ => by
      obtain ⟨e, he, rfl⟩ := mem_image.1 hμ
      exact (hg e he).1) hclosed hlogical
  rw [filter_image, sum_image hginj, sum_image (hginj.mono (coe_subset.2 (filter_subset _ _)))]
    at hhalf
  refine ⟨E.filter fun e => f (g e) ≠ 0, filter_subset _ _, fun e he => ?_, ?_⟩
  · obtain ⟨he, hf⟩ := mem_filter.1 he
    refine ⟨g e, ?_, (hg e he).2⟩
    by_contra hn
    exact hf (by simp [f, hn])
  · rw [sum_congr rfl hcost, sum_congr rfl fun e he => hcost e (mem_filter.1 he).1] at hhalf
    simp only [sum_neg_distrib] at hhalf
    linarith

open Classical in
/-- **A biased wrong correction gives a path from `A` to `B`** on which the links that occurred have
at least half of the cost, up to `δ`. -/
theorem exists_biased_path [DecidableEq ι] [DecidableEq V] {steps : Finset V}
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    {h : V →+ ℤ} (hh : ∀ x ∈ steps, h x ≤ 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    {δ : ℝ} {Φ : Finset ι} {n : ι → F2}
    (hn : P.IsBiased (G.linkCost ε) δ (F2.indicator Φ) n) :
    ∃ a ∈ G.A, (∃ μ e, G.lab μ = some e ∧ a ∈ e) ∧ ∃ l : List V, (∀ x ∈ l, x ∈ steps) ∧
      d ≤ l.length ∧ l.length ≤ Fintype.card ι ∧
      (∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
      ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2 ∧
      ∃ C ⊆ (stepEdges a l).toFinset, (∀ e ∈ C, ∃ μ ∈ Φ, G.lab μ = some e) ∧
        2 * ∑ e ∈ C, Real.log (ε e) ≤
          ∑ e ∈ (stepEdges a l).toFinset, Real.log (ε e) + δ := by
  have hAB : ∀ v ∈ G.A, v ∉ G.B := fun v h1 h2 => by
    have h3 := hA v h1
    have h4 := hB v h2
    omega
  obtain ⟨a, ha, h1, l, hl, hb, -, -, h2⟩ := G.exists_biased_path_end hsteps hAB hn
  refine ⟨a, ha, h1, l, hl, ?_, h2⟩
  have h3 := map_sum_le_length fun x hx => hh x (hl x hx)
  have h4 := hA a ha
  have h5 := hB _ hb
  rw [map_add] at h5
  omega

section Probability

variable [DecidableEq ι]

omit [AddCommGroup V] in
open Classical in
/-- **A given set `E` of links has half of its cost, up to `δ`, on links that occurred** with
probability at most `e^(δ/2) κ² ∏ 2 √(rate)`, if at most two of its links have a rate larger than
the design rate, by a factor of at most `κ`. -/
theorem prob_biased_set_le [DecidableEq V] {w : Finset ι → ℝ} {q : ι → ℝ}
    (hw : IsLocalStochastic w q) (lab : ι → Option (Sym2 V)) {ρ : Sym2 V → ℝ}
    {E : Finset (Sym2 V)} {T : Sym2 V → Prop} {κ δ : ℝ} (hκ : 1 ≤ κ) (hρ : ∀ e ∈ E, 0 < ρ e)
    (hrate : ∀ e ∈ E, linkRate lab q e ≤ (if T e then κ else 1) * ρ e)
    (hT : (E.filter T).card ≤ 2) :
    eventProb w (fun Φ => ∃ C ⊆ E, (∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e) ∧
        2 * ∑ e ∈ C, Real.log (ρ e) ≤ ∑ e ∈ E, Real.log (ρ e) + δ) ≤
      Real.exp (δ / 2) * κ ^ 2 * ∏ e ∈ E, 2 * √(ρ e) := by
  have hq : ∀ μ, 0 ≤ q μ := hw.rate_nonneg
  have hC : ∀ C ∈ E.powerset.filter fun C => 2 * ∑ e ∈ C, Real.log (ρ e) ≤ ∑ e ∈ E, Real.log (ρ e) +
      δ, eventProb w (fun Φ => ∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e) ≤
        κ ^ 2 * (Real.exp (δ / 2) * ∏ e ∈ E, √(ρ e)) := by
    intro C hC
    obtain ⟨hCE, hlog⟩ := mem_filter.1 hC
    rw [mem_powerset] at hCE
    have hpC : 0 < ∏ e ∈ C, ρ e := prod_pos fun e he => hρ e (hCE he)
    have hpE : 0 < ∏ e ∈ E, ρ e := prod_pos hρ
    have h1 : ∏ e ∈ C, ρ e ≤ Real.exp (δ / 2) * ∏ e ∈ E, √(ρ e) := by
      rw [← Real.sqrt_prod _ fun e he => (hρ e he).le]
      have hs : 0 < √(∏ e ∈ E, ρ e) := Real.sqrt_pos.2 hpE
      refine (Real.log_le_log_iff hpC (by positivity)).1 ?_
      rw [Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp, Real.log_sqrt hpE.le,
        Real.log_prod fun e he => (hρ e (hCE he)).ne', Real.log_prod fun e he => (hρ e he).ne']
      linarith
    have h2 : ∏ e ∈ C, (if T e then κ else 1) ≤ κ ^ 2 := by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
      exact pow_le_pow_right₀ hκ ((card_le_card (filter_subset_filter _ hCE)).trans hT)
    calc eventProb w (fun Φ => ∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e)
        ≤ ∏ e ∈ C, linkRate lab q e := by
          rw [← sum_filter_eq_eventProb]
          exact hw.sum_forall_mem_label_le lab C
      _ ≤ ∏ e ∈ C, (if T e then κ else 1) * ρ e :=
          prod_le_prod₀ (fun e _ => linkRate_nonneg hq e) fun e he => hrate e (hCE he)
      _ = (∏ e ∈ C, if T e then κ else 1) * ∏ e ∈ C, ρ e := prod_mul_distrib
      _ ≤ κ ^ 2 * (Real.exp (δ / 2) * ∏ e ∈ E, √(ρ e)) := mul_le_mul h2 h1 hpC.le (by positivity)
  have hprod : 0 ≤ κ ^ 2 * (Real.exp (δ / 2) * ∏ e ∈ E, √(ρ e)) := by positivity
  refine (eventProb_le_sum hw.nonneg _
    (fun C Φ => ∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e) (fun Φ ⟨C, hCE, h1, h2⟩ =>
      ⟨C, mem_filter.2 ⟨mem_powerset.2 hCE, h2⟩, h1⟩) hC).trans ?_
  rw [sum_const, nsmul_eq_mul, prod_mul_distrib, prod_const]
  have hcard : ((E.powerset.filter fun C => 2 * ∑ e ∈ C, Real.log (ρ e) ≤
      ∑ e ∈ E, Real.log (ρ e) + δ).card : ℝ) ≤ 2 ^ E.card := by
    exact_mod_cast (card_filter_le _ _).trans (card_powerset E).le
  exact (mul_le_mul_of_nonneg_right hcard hprod).trans_eq (by ring)

open Classical in
/-- The event of `exists_biased_path` for one walk: the walk that starts at `a` and has the
steps `l` consists of links, repeats no link, has at most two links at the boundary, and at least
half of its cost, up to `δ`, lies on links that occurred. -/
def BiasedWalk [DecidableEq V] (ε : Sym2 V → ℝ) (δ : ℝ) (a : V) (l : List V) (Φ : Finset ι) :
    Prop :=
  ((∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
    ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2) ∧
  ∃ C ⊆ (stepEdges a l).toFinset, (∀ e ∈ C, ∃ μ ∈ Φ, G.lab μ = some e) ∧
    2 * ∑ e ∈ C, Real.log (ε e) ≤
      ∑ e ∈ (stepEdges a l).toFinset, Real.log (ε e) + δ

open Classical in
/-- The probability of `BiasedWalk` is at most `e^(δ/2) κ² ∏ 2 √(ε e)` over the edges `e` of the
walk. -/
theorem prob_biasedWalk_le [DecidableEq V] (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {κ δ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e) (a : V) (l : List V) :
    eventProb w (G.BiasedWalk ε δ a l) ≤
      (Real.exp (δ / 2) * κ ^ 2) * ((stepEdges a l).map fun e => 2 * √(ε e)).prod := by
  by_cases hg : (∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
      ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2
  · have h1 := prob_biased_set_le hw G.lab hκ (δ := δ) (E := (stepEdges a l).toFinset) (ρ := ε)
      (fun e he => by
        obtain ⟨μ, hμ⟩ := hg.1 e (List.mem_toFinset.1 he)
        exact hε0 μ e hμ)
      (fun e _ => hrate e) hg.2.2
    refine (eventProb_mono hw.nonneg fun Φ h => h.2).trans (h1.trans_eq ?_)
    rw [List.prod_toFinset _ hg.2.1]
  · rw [eventProb_eq_zero fun Φ h => hg h.1]
    have : 0 ≤ ((stepEdges a l).map fun e => 2 * √(ε e)).prod := List.prod_nonneg fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      positivity
    positivity

/-- `exists_biased_path` in terms of the finite sets of non-backtracking words. -/
theorem exists_biasedWalk [DecidableEq V] {steps : Finset V} (hneg : ∀ x ∈ steps, -x ∈ steps)
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    {h : V →+ ℤ} (hh : ∀ x ∈ steps, h x ≤ 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    {S : Finset V} (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S)
    {δ : ℝ} {Φ : Finset ι} {n : ι → F2}
    (hΦ : P.IsBiased (G.linkCost ε) δ (F2.indicator Φ) n) :
    ∃ a ∈ S, ∃ k ∈ Icc d (Fintype.card ι), ∃ l ∈ NBWord.words (negStep hneg) k,
      G.BiasedWalk ε δ a (l.map Subtype.val) Φ := by
  obtain ⟨a, ha, ⟨μ, e, hμ, hae⟩, l, hl, hdl, hlN, hlk, hnd, hT, hC⟩ :=
    G.exists_biased_path hsteps hh hA hB hd hΦ
  lift l to List steps using hl
  rw [List.length_map] at hdl hlN
  refine ⟨a, hS a ha μ e hμ hae, l.length, mem_Icc.2 ⟨hdl, hlN⟩, l,
    NBWord.mem_words.2 ⟨rfl, ?_⟩, ⟨hlk, hnd, hT⟩, hC⟩
  have h1 := isChain_ne_neg_of_nodup hnd
  rw [List.isChain_map] at h1
  exact h1.imp fun x y hxy h => hxy (congrArg Subtype.val h)

/-- The walks of length `n + 1` from `a` together have probability at most `e^(δ/2) κ² K ρ ^ n`. -/
theorem prob_exists_biased_word_le [DecidableEq V] {steps : Finset V} (hneg : ∀ x ∈ steps, -x ∈
    steps) (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e) {w : Finset ι → ℝ} {q : ι → ℝ}
    (hw : IsLocalStochastic w q) {κ δ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e) {ρ K : ℝ} (hρ0 : 0 < ρ)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1)
    (hK0 : 0 ≤ K) (hK : ∀ u, ∀ x ∈ steps, ρ + 2 * √(ε s(u, u + x)) ≤ K) (a : V) (n : ℕ) :
    eventProb w (fun Φ => ∃ l ∈ NBWord.words (negStep hneg) (n + 1),
      G.BiasedWalk ε δ a (l.map Subtype.val) Φ) ≤ (Real.exp (δ / 2) * κ ^ 2) * (K * ρ ^ n) := by
  let act : V → steps → V := fun u x => u + x.val
  let W : V → steps → ℝ := fun u x => 2 * √(ε s(u, u + x.val))
  have hW : ∀ (l : List steps) (a : V),
      ((stepEdges a (l.map Subtype.val)).map fun e => 2 * √(ε e)).prod =
        NBWord.weight act W a l := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons x l ih => intro a; simp only [List.map_cons, stepEdges_cons, List.prod_cons, ih]; rfl
  have h1 : ∀ l ∈ NBWord.words (negStep hneg) (n + 1),
      eventProb w (G.BiasedWalk ε δ a (l.map Subtype.val)) ≤
        (Real.exp (δ / 2) * κ ^ 2) * NBWord.weight act W a l := fun l _ =>
    hW l a ▸ G.prob_biasedWalk_le hε0 hw hκ hrate a (l.map Subtype.val)
  have h2 : ∑ l ∈ NBWord.words (negStep hneg) (n + 1), NBWord.weight act W a l ≤ K * ρ ^ n := by
    refine NBWord.sum_words_le (fun u x => ?_) (fun u x => ?_) hρ0 (fun u => ?_) hK0
      (fun u (x : steps) => hK u x.val x.property) n a
    · positivity
    · simp only [act, negStep, add_neg_cancel_right, Sym2.eq_swap]
    · exact (sum_coe_sort steps fun x => 2 * √(ε s(u, u + x)) /
        (ρ + 2 * √(ε s(u, u + x)))).trans_le (hsum u)
  refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) h1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The biased bound for weighted matching.** Under the hypotheses of
`MatchingGraph.prob_logicalFail_le`, the probability that some correction in the wrong class cannot
be improved by more than `δ` by a logical operator is at most `e^(δ/2)` times the bound
`|S| κ² K ρ ^ (d - 1) / (1 - ρ)` for the failure of the matching decoder. The number `δ` may be
negative. -/
theorem prob_isBiased_le [DecidableEq V] {steps : Finset V} (hneg : ∀ x ∈ steps, -x ∈ steps)
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e)
    {h : V →+ ℤ} (hh : ∀ x ∈ steps, h x ≤ 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    {S : Finset V} (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {κ δ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e)
    {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1)
    (hK0 : 0 ≤ K) (hK : ∀ u, ∀ x ∈ steps, ρ + 2 * √(ε s(u, u + x)) ≤ K) :
    eventProb w (fun Φ => ∃ n, P.IsBiased (G.linkCost ε) δ (F2.indicator Φ) n) ≤
      S.card * ((Real.exp (δ / 2) * κ ^ 2) * (K * (ρ ^ (d - 1) / (1 - ρ)))) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine eventProb_le_sum hw.nonneg S _
    (fun Φ ⟨_, hΦ⟩ => G.exists_biasedWalk hneg hsteps hh hA hB hd hS hΦ) fun a _ => ?_
  have hstep : ∀ n ∈ Icc d (Fintype.card ι),
      eventProb w (fun Φ => ∃ l ∈ NBWord.words (negStep hneg) n,
        G.BiasedWalk ε δ a (l.map Subtype.val) Φ) ≤ (Real.exp (δ / 2) * κ ^ 2) *
          (K * ρ ^ (n - 1)) := by
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (mem_Icc.1 hn).1; omega⟩
    exact G.prob_exists_biased_word_le hneg hε0 hw hκ hrate hρ0 hsum hK0 hK a n
  refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) hstep).trans ?_
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK0) (by positivity)
  calc ∑ n ∈ Icc d (Fintype.card ι), ρ ^ (n - 1)
      = ∑ n ∈ Ico (d - 1) (Fintype.card ι), ρ ^ n := by
        refine sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
          (intro n hn; simp only [mem_Icc, mem_Ico] at *; omega)
    _ ≤ ρ ^ (d - 1) / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ0.le hρ1

end Probability

section Postselection

variable [DecidableEq ι] [DecidableEq V] {steps : Finset V} {h : V →+ ℤ} {d : ℕ}
  {S : Finset V} {w : Finset ι → ℝ} {q : ι → ℝ} {κ γ ρ K : ℝ}

/-- **An accepted run fails with a larger exponent.** The probability that the gap is more than `γ`
and the minimum-cost decoder still leaves a logical error is at most `e^(-γ/2)` times the bound for
the decoder without postselection. -/
theorem prob_accepted_fail_le (hneg : ∀ x ∈ steps, -x ∈ steps)
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e) (hh : ∀ x ∈ steps, h x ≤ 1)
    (hA : ∀ a ∈ G.A, h a ≤ 0) (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S) {dec : Decoder P}
    (hdec : dec.IsMinCost (G.linkCost ε)) (hw : IsLocalStochastic w q) (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1)
    (hK0 : 0 ≤ K) (hK : ∀ u, ∀ x ∈ steps, ρ + 2 * √(ε s(u, u + x)) ≤ K) :
    eventProb w (fun Φ => ¬ P.SmallGap (G.linkCost ε) γ (P.H *ᵥ F2.indicator Φ) ∧
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      Real.exp (-γ / 2) * (S.card * (κ ^ 2 * (K * (ρ ^ (d - 1) / (1 - ρ))))) := by
  have hbias : ∀ Φ : Finset ι, (¬ P.SmallGap (G.linkCost ε) γ (P.H *ᵥ F2.indicator Φ) ∧
      P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) →
      ∃ n, P.IsBiased (G.linkCost ε) (-γ) (F2.indicator Φ) n :=
    fun Φ hΦ => ⟨_, DistProblem.isBiased_of_fail hdec hΦ.1 hΦ.2⟩
  refine (eventProb_mono hw.nonneg hbias).trans ?_
  refine (G.prob_isBiased_le hneg hsteps hε0 hh hA hB hd hS hw hκ hrate hρ0 hρ1 hsum hK0
    hK).trans_eq ?_
  ring

/-- **Few runs are rejected**: the gap is at most `γ` with probability at most `e^(γ/2)` times the
bound for the failure of the decoder without postselection. -/
theorem prob_rejected_le (hneg : ∀ x ∈ steps, -x ∈ steps)
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e) (hh : ∀ x ∈ steps, h x ≤ 1)
    (hA : ∀ a ∈ G.A, h a ≤ 0) (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S)
    (hw : IsLocalStochastic w q) (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1)
    (hK0 : 0 ≤ K) (hK : ∀ u, ∀ x ∈ steps, ρ + 2 * √(ε s(u, u + x)) ≤ K) (hγ : 0 ≤ γ) :
    eventProb w (fun Φ => P.SmallGap (G.linkCost ε) γ (P.H *ᵥ F2.indicator Φ)) ≤
      Real.exp (γ / 2) * (S.card * (κ ^ 2 * (K * (ρ ^ (d - 1) / (1 - ρ))))) := by
  refine (eventProb_mono hw.nonneg fun Φ hΦ =>
    DistProblem.exists_isBiased_of_smallGap hΦ hγ).trans ?_
  refine (G.prob_isBiased_le hneg hsteps hε0 hh hA hB hd hS hw hκ hrate hρ0 hρ1 hsum hK0
    hK).trans_eq ?_
  ring

end Postselection

end MatchingGraph

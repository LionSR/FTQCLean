/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import FTQCLean.ForMathlib.Probability.UnionBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The binomial count of hook positions on a fixed chain

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §7 ("Error-chain combinatorics",
toric.tex lines 1321–1376). A fault of the syndrome-measurement circuit flips one link of the
spacetime decoding graph (a *single error*) or two links meeting at a corner (a *hook*). DKLP
bound the probability that a fixed chain `C` is half covered by errors by distributing the hooks
along `C`: once the hook positions are chosen (a binomial number of ways), the remaining errors
are single errors, and each hook replaces two single-error factors `p_single²` by `p_hook`
(eq. (location_bound) and the count after it).

This file states that count for an arbitrary family of *mechanisms* `μ`, each flipping the links
`eff μ` (at most two), under a local stochastic law of rates `r`.

* `exists_cover`: if every link of `A` is flipped by a faulty mechanism, there are a set `J` of
  pairwise disjoint faulty hooks inside `A` and an injective choice of further faulty
  mechanisms for the other links of `A`, none of them in `J`.
* `sum_cover_le`: hence `P(A is covered) ≤ ∑_J ∏_{μ ∈ J} r μ ∏_{s ∈ A \ ⋃J} α s`, where
  `α s` (`touchRate`) is the total rate of the mechanisms meeting `s`.
* `sum_heavy_le`: **the binomial count.** If `α s ≤ θ s²` and every half-heavy subset `A ⊆ C`
  has `∏_A θ² ≤ ∏_C θ`, then
  `P(C ∩ pat F is half-heavy) ≤ ∏_{s ∈ C} 2 θ s ∏_{μ hook anchored at s} (1 + ρ μ / 4)` with
  `ρ μ = r μ / ∏_{t ∈ eff μ} θ t²` (`hookRatio`). The factor `2 ^ |C|` counts the subsets of
  `C`, and a hook covers two of its positions, which gives `2 ^ (|C| - 2|J|) = 2 ^ |C| / 4 ^ |J|`;
  this is DKLP's `C(H₂, H_hook) 2^(H₁ + H₂ - 2 H_hook)` with the hooks charged to an anchor link
  (DKLP's north-south link `H₂` for horizontal hooks).
* `sum_heavy_le_cost`: the same with `θ s = b ^ (- c s)` for the decoder costs `c`, and
  half-heaviness `∑_C c ≤ 2 ∑_{C ∩ pat F} c` (the residual of a minimum-cost decoder, DKLP §5.2).
* `sum_heavy_le_pairs`, `sum_heavy_le_cost_pairs`: the same bounds with the hook factors
  `1 + ρ μ / 4` taken over all hooks inside `C`, before they are charged to anchors; the
  transfer-matrix count (`FTQCLean.FT.Counting.TransitionWalkCount`) distributes them along
  the steps of a walk instead.

**Local fix (hook count, rates):** two differences from DKLP's count, both recorded in
`docs/paper-gaps/dklp02_hook_mechanisms.tex`, section "Binomial hook count". First, a hook that
meets the chain in one link only is charged at its own rate to that link: the per-link rate
`α s` is the total rate of the mechanisms meeting `s`, singles and hooks (DKLP replace such a hook
by a single error of rate `p_single`, which is a bound only when `p_single` includes it). Second,
the orientational entropy of the hooks (DKLP's factors `2 / 25` and `4 / 25`, toric.tex
lines 1359–1363) is not used: the count is on a fixed chain, so a hook costs the factor `1 / 4`
of its two positions only.
-/

open Finset

namespace HookPairs

variable {S M : Type*} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]

/-- The total rate of the mechanisms that flip the link `s` (DKLP §7: the probability of an
error on a given link, single errors and hooks meeting it). -/
def touchRate (eff : M → Finset S) (r : M → ℝ) (s : S) : ℝ :=
  ∑ μ with s ∈ eff μ, r μ

/-- The hooks inside `A`: mechanisms flipping exactly two links, both in `A` (DKLP §7). -/
def pairs (eff : M → Finset S) (A : Finset S) : Finset M :=
  univ.filter fun μ => (eff μ).card = 2 ∧ eff μ ⊆ A

/-- Sets of pairwise disjoint hooks inside `A` (the placements of hooks along a chain,
DKLP §7). -/
def disjointPairs (eff : M → Finset S) (A : Finset S) : Finset (Finset M) :=
  (pairs eff A).powerset.filter fun J =>
    ∀ μ ∈ J, ∀ ν ∈ J, μ ≠ ν → Disjoint (eff μ) (eff ν)

/-- The weight of a hook relative to the single-error weights of its two links:
`ρ μ = r μ / ∏_{t ∈ eff μ} θ t²` (DKLP §7: `p_hook / p_single²`, `q_hook / (p_single q_single)`
in eq. (location_bound)). -/
noncomputable def hookRatio (eff : M → Finset S) (r : M → ℝ) (θ : S → ℝ) (μ : M) : ℝ :=
  r μ / ∏ t ∈ eff μ, θ t ^ 2

omit [Fintype S] [Fintype M] in
/-- **Covers by hooks and single faults** (DKLP §7). If every link of `A` is flipped by a
mechanism of `F`, there are pairwise disjoint hooks `J ⊆ F` inside `A` and an injective choice
`τ` of mechanisms of `F`, outside `J`, for the links of `A` not covered by `J`. -/
theorem exists_cover [Fintype M] (eff : M → Finset S) (heff : ∀ μ, (eff μ).card ≤ 2)
    {A : Finset S} {F : Finset M} (hF : A ⊆ F.biUnion eff) :
    ∃ J ∈ disjointPairs eff A, J ⊆ F ∧ ∃ τ ∈ Fintype.piFinset
      (fun u : ↥(A \ J.biUnion eff) => univ.filter fun μ => u.val ∈ eff μ),
      Function.Injective τ ∧ (∀ u, τ u ∉ J) ∧ ∀ u, τ u ∈ F := by
  classical
  have hσ : ∀ s : ↥A, ∃ μ ∈ F, s.val ∈ eff μ := fun s => mem_biUnion.mp (hF s.property)
  choose σ hσF hσe using hσ
  set J := F.filter fun μ => (eff μ).card = 2 ∧ eff μ ⊆ A ∧
    ∀ s (hs : s ∈ A), s ∈ eff μ → σ ⟨s, hs⟩ = μ with hJ
  have key : ∀ μ ∈ J, ∀ s (hs : s ∈ A), s ∈ eff μ → σ ⟨s, hs⟩ = μ :=
    fun μ hμ => (mem_filter.mp hμ).2.2.2
  have notIn : ∀ u : ↥(A \ J.biUnion eff), ∀ μ ∈ J, u.val ∉ eff μ := fun u μ hμ hu =>
    (mem_sdiff.mp u.property).2 (mem_biUnion.mpr ⟨μ, hμ, hu⟩)
  refine ⟨J, ?_, filter_subset _ _, fun u => σ ⟨u.val, (mem_sdiff.mp u.property).1⟩, ?_, ?_, ?_, ?_⟩
  · simp only [disjointPairs, pairs, mem_filter, mem_powerset]
    refine ⟨fun μ hμ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hμ).2.1,
      (mem_filter.mp hμ).2.2.1⟩, ?_⟩
    intro μ hμ ν hν hne
    rw [disjoint_left]
    intro s hsμ hsν
    have hs : s ∈ A := (mem_filter.mp hμ).2.2.1 hsμ
    exact hne ((key μ hμ s hs hsμ).symm.trans (key ν hν s hs hsν))
  · rw [Fintype.mem_piFinset]
    exact fun u => mem_filter.mpr ⟨mem_univ _, hσe _⟩
  · intro u u' huu
    by_contra hne
    have hne' : u.val ≠ u'.val := fun h => hne (Subtype.ext h)
    set μ := σ ⟨u.val, (mem_sdiff.mp u.property).1⟩ with hμdef
    have hu : u.val ∈ eff μ := hσe _
    have hu' : u'.val ∈ eff μ := by
      have := hσe ⟨u'.val, (mem_sdiff.mp u'.property).1⟩
      simp only at huu
      rwa [← huu] at this
    have hpair : ({u.val, u'.val} : Finset S) ⊆ eff μ := by
      intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · exact hu
      · rw [mem_singleton.mp hs]; exact hu'
    have hcard2 : ({u.val, u'.val} : Finset S).card = 2 := card_pair hne'
    have heq : ({u.val, u'.val} : Finset S) = eff μ :=
      eq_of_subset_of_card_le hpair (by rw [hcard2]; exact heff μ)
    have hμJ : μ ∈ J := by
      refine mem_filter.mpr ⟨hσF _, by rw [← heq, hcard2], ?_, ?_⟩
      · rw [← heq]
        intro s hs
        rcases mem_insert.mp hs with rfl | hs
        · exact (mem_sdiff.mp u.property).1
        · rw [mem_singleton.mp hs]; exact (mem_sdiff.mp u'.property).1
      · intro s hs hsμ
        rw [← heq] at hsμ
        rcases mem_insert.mp hsμ with rfl | hsμ
        · rfl
        · obtain rfl := mem_singleton.mp hsμ
          exact huu.symm
    exact notIn u μ hμJ hu
  · intro u hu
    exact notIn u _ hu (hσe _)
  · exact fun u => hσF _

omit [Fintype S] [DecidableEq M] in
/-- The rates are nonnegative, so the total rate of a link is. -/
theorem touchRate_nonneg (eff : M → Finset S) {r : M → ℝ} (hr : ∀ μ, 0 ≤ r μ) (s : S) :
    0 ≤ touchRate eff r s :=
  sum_nonneg fun μ _ => hr μ

omit [Fintype S] in
/-- **Union bound over hook placements** (DKLP §7, toric.tex lines 1344–1350). Under a local
stochastic law `W` of rates `r` on mechanisms flipping at most two links each, the probability
that every link of `A` is flipped by a faulty mechanism is at most
`∑_J ∏_{μ ∈ J} r μ ∏_{s ∈ A \ ⋃J} α s` over the placements `J` of disjoint hooks inside `A`. -/
theorem sum_cover_le (eff : M → Finset S) (heff : ∀ μ, (eff μ).card ≤ 2)
    {W : Finset M → ℝ} {r : M → ℝ} (noise : IsLocalStochastic W r) (A : Finset S) :
    ∑ F with A ⊆ F.biUnion eff, W F ≤
      ∑ J ∈ disjointPairs eff A,
        (∏ μ ∈ J, r μ) * ∏ s ∈ A \ J.biUnion eff, touchRate eff r s := by
  classical
  have hr := noise.rate_nonneg
  let P := fun J : Finset M => Fintype.piFinset
    (fun u : ↥(A \ J.biUnion eff) => univ.filter fun μ => u.val ∈ eff μ)
  let G := fun (F J : Finset M) (τ : ↥(A \ J.biUnion eff) → M) =>
    Function.Injective τ ∧ (∀ u, τ u ∉ J) ∧ J ⊆ F ∧ ∀ u, τ u ∈ F
  have ite_nonneg (F J : Finset M) (τ : ↥(A \ J.biUnion eff) → M) :
      0 ≤ if G F J τ then W F else 0 := by
    split_ifs
    · exact noise.nonneg F
    · exact le_rfl
  calc ∑ F with A ⊆ F.biUnion eff, W F
      ≤ ∑ F, ∑ J ∈ disjointPairs eff A, ∑ τ ∈ P J, if G F J τ then W F else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun F _ => ?_
        split_ifs with hF
        · obtain ⟨J, hJ, hJF, τ, hτ, inj, out, hτF⟩ := exists_cover eff heff hF
          have h1 : W F ≤ ∑ τ ∈ P J, if G F J τ then W F else 0 := by
            have := single_le_sum (f := fun τ => if G F J τ then W F else 0)
              (fun τ _ => ite_nonneg F J τ) hτ
            simpa [G, inj, out, hJF, hτF] using this
          exact h1.trans (single_le_sum (f := fun J => ∑ τ ∈ P J, if G F J τ then W F else 0)
            (fun J _ => sum_nonneg fun τ _ => ite_nonneg F J τ) hJ)
        · exact sum_nonneg fun J _ => sum_nonneg fun τ _ => ite_nonneg F J τ
    _ = ∑ J ∈ disjointPairs eff A, ∑ τ ∈ P J, ∑ F, if G F J τ then W F else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun J _ => ?_
        rw [sum_comm]
    _ ≤ ∑ J ∈ disjointPairs eff A, ∑ τ ∈ P J, (∏ μ ∈ J, r μ) * ∏ u, r (τ u) := by
        refine sum_le_sum fun J _ => sum_le_sum fun τ _ => ?_
        by_cases good : Function.Injective τ ∧ ∀ u, τ u ∉ J
        · have hdisj : Disjoint J (univ.image τ) := by
            rw [disjoint_left]
            intro μ hμ hμ'
            obtain ⟨u, _, rfl⟩ := mem_image.mp hμ'
            exact good.2 u hμ
          calc ∑ F, (if G F J τ then W F else 0)
              ≤ ∑ F with J ∪ univ.image τ ⊆ F, W F := by
                rw [sum_filter]
                refine sum_le_sum fun F _ => ?_
                by_cases hG : G F J τ
                · have hsub : J ∪ univ.image τ ⊆ F := union_subset hG.2.2.1 (by
                    intro μ hμ
                    obtain ⟨u, _, rfl⟩ := mem_image.mp hμ
                    exact hG.2.2.2 u)
                  rw [ite_eq_left hG, ite_eq_left hsub]
                · split_ifs
                  · exact noise.nonneg F
                  · exact le_rfl
            _ ≤ ∏ μ ∈ J ∪ univ.image τ, r μ := noise.sum_superset_le _
            _ = (∏ μ ∈ J, r μ) * ∏ u, r (τ u) := by
                rw [prod_union hdisj, prod_image fun x _ y _ h => good.1 h]
        · have hz : ∀ F, (if G F J τ then W F else 0) = 0 := fun F =>
            ite_eq_right fun hG => absurd ⟨hG.1, hG.2.1⟩ good
          simp only [hz, sum_const_zero]
          exact mul_nonneg (prod_nonneg fun μ _ => hr μ) (prod_nonneg fun u _ => hr _)
    _ = ∑ J ∈ disjointPairs eff A,
          (∏ μ ∈ J, r μ) * ∏ s ∈ A \ J.biUnion eff, touchRate eff r s := by
        refine sum_congr rfl fun J _ => ?_
        rw [← mul_sum]
        congr 1
        rw [← prod_univ_sum (t := fun u : ↥(A \ J.biUnion eff) =>
          univ.filter fun μ => u.val ∈ eff μ) (f := fun _ μ => r μ)]
        rw [← prod_coe_sort (A \ J.biUnion eff) (touchRate eff r)]
        rfl

omit [Fintype S] [DecidableEq M] in
/-- The chains containing a fixed set `B` inside `C` number at most `2 ^ (|C| - |B|)`. -/
theorem card_filter_superset_le (C B : Finset S) (hB : B ⊆ C) :
    (C.powerset.filter fun A => B ⊆ A).card ≤ 2 ^ (C.card - B.card) := by
  have sub : C.powerset.filter (fun A => B ⊆ A) ⊆ (C \ B).powerset.image fun X => X ∪ B := by
    intro A hA
    obtain ⟨hAC, hBA⟩ := mem_filter.mp hA
    refine mem_image.mpr ⟨A \ B, mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hAC)
      subset_rfl), ?_⟩
    exact sdiff_union_of_subset hBA
  calc _ ≤ _ := card_le_card sub
    _ ≤ ((C \ B).powerset).card := card_image_le
    _ = 2 ^ (C.card - B.card) := by rw [card_powerset, card_sdiff_of_subset hB]

omit [Fintype S] in
/-- **The binomial count of hook positions, hooks inside the chain** (DKLP §7, toric.tex
lines 1344–1376). Mechanisms `eff μ` of at most two links with a local stochastic law of rates
`r`; a weight `θ s > 0` per link with `α s ≤ θ s²` (`touchRate`); and a notion `half` of heavy
subsets of the chain `C` with `∏_A θ² ≤ ∏_C θ`. If the flipped pattern `pat F` is flipped by
faulty mechanisms, then
`P(C ∩ pat F is heavy) ≤ ∏_{s ∈ C} 2 θ s · ∏_{μ hook, eff μ ⊆ C} (1 + ρ μ / 4)`: only the hooks
with both links on the chain carry a factor. -/
theorem sum_heavy_le_pairs (eff : M → Finset S) (heff : ∀ μ, (eff μ).card ≤ 2)
    {W : Finset M → ℝ} {r : M → ℝ} (noise : IsLocalStochastic W r) (θ : S → ℝ)
    (hθ : ∀ s, 0 < θ s) (htouch : ∀ s, touchRate eff r s ≤ θ s ^ 2) (pat : Finset M → Finset S)
    (hpat : ∀ F, pat F ⊆ F.biUnion eff) (C : Finset S) (half : Finset S → Prop)
    [DecidablePred half] (hhalf : ∀ A ⊆ C, half A → ∏ s ∈ A, θ s ^ 2 ≤ ∏ s ∈ C, θ s) :
    ∑ F with half (C ∩ pat F), W F ≤
      (∏ s ∈ C, 2 * θ s) * ∏ μ ∈ pairs eff C, (1 + hookRatio eff r θ μ / 4) := by
  classical
  set ρ := hookRatio eff r θ with hρdef
  have hr := noise.rate_nonneg
  have hθ2 : ∀ μ, 0 < ∏ t ∈ eff μ, θ t ^ 2 := fun μ => prod_pos fun t _ => pow_pos (hθ t) 2
  have hρ : ∀ μ, 0 ≤ ρ μ := fun μ => div_nonneg (hr μ) (hθ2 μ).le
  have hθC : 0 ≤ ∏ s ∈ C, θ s := prod_nonneg fun s _ => (hθ s).le
  have term_nonneg : ∀ J : Finset M, 0 ≤ (∏ μ ∈ J, ρ μ) * ∏ s ∈ C, θ s := fun J =>
    mul_nonneg (prod_nonneg fun μ _ => hρ μ) hθC
  have mem_dP : ∀ {A J}, J ∈ disjointPairs eff A ↔
      (∀ μ ∈ J, (eff μ).card = 2 ∧ eff μ ⊆ A) ∧
        ∀ μ ∈ J, ∀ ν ∈ J, μ ≠ ν → Disjoint (eff μ) (eff ν) := by
    intro A J
    simp only [disjointPairs, pairs, mem_filter, mem_powerset, subset_iff, mem_univ, true_and]
  have pwd : ∀ {A J}, J ∈ disjointPairs eff A → (J : Set M).PairwiseDisjoint eff :=
    fun hJ μ hμ ν hν hne => (mem_dP.mp hJ).2 μ hμ ν hν hne
  have cardU : ∀ {A J}, J ∈ disjointPairs eff A → (J.biUnion eff).card = 2 * J.card := by
    intro A J hJ
    rw [card_biUnion (pwd hJ), sum_congr rfl fun μ hμ => (mem_dP.mp hJ).1 μ hμ |>.1]
    simp [mul_comm]
  have subU : ∀ {A J}, J ∈ disjointPairs eff A → J.biUnion eff ⊆ A := fun hJ =>
    biUnion_subset.mpr fun μ hμ => ((mem_dP.mp hJ).1 μ hμ).2
  calc ∑ F with half (C ∩ pat F), W F
      ≤ ∑ A ∈ C.powerset with half A, ∑ F with A ⊆ F.biUnion eff, W F := by
        calc _ ≤ ∑ F ∈ (C.powerset.filter half).biUnion
                (fun A => univ.filter fun F => A ⊆ F.biUnion eff), W F :=
              sum_le_sum_of_subset_of_nonneg (fun F hF => mem_biUnion.mpr ⟨C ∩ pat F,
                mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, (mem_filter.mp hF).2⟩,
                mem_filter.mpr ⟨mem_univ _, inter_subset_right.trans (hpat F)⟩⟩)
                (fun F _ _ => noise.nonneg F)
          _ ≤ _ := sum_biUnion_le_sum_of_nonneg _ _ _ noise.nonneg
    _ ≤ ∑ A ∈ C.powerset with half A, ∑ J ∈ disjointPairs eff A,
          (∏ μ ∈ J, r μ) * ∏ s ∈ A \ J.biUnion eff, touchRate eff r s :=
        sum_le_sum fun A _ => sum_cover_le eff heff noise A
    _ ≤ ∑ A ∈ C.powerset with half A, ∑ J ∈ disjointPairs eff A,
          (∏ μ ∈ J, ρ μ) * ∏ s ∈ C, θ s := by
        refine sum_le_sum fun A hA => sum_le_sum fun J hJ => ?_
        obtain ⟨hAC, hhA⟩ := mem_filter.mp hA
        have hrJ : ∏ μ ∈ J, r μ = (∏ μ ∈ J, ρ μ) * ∏ t ∈ J.biUnion eff, θ t ^ 2 := by
          rw [prod_biUnion (pwd hJ), ← prod_mul_distrib]
          refine prod_congr rfl fun μ _ => ?_
          rw [hρdef, hookRatio, div_mul_cancel₀ _ (hθ2 μ).ne']
        rw [hrJ, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun μ _ => hρ μ)
        calc (∏ t ∈ J.biUnion eff, θ t ^ 2) * ∏ s ∈ A \ J.biUnion eff, touchRate eff r s
            ≤ (∏ t ∈ J.biUnion eff, θ t ^ 2) * ∏ s ∈ A \ J.biUnion eff, θ s ^ 2 :=
              mul_le_mul_of_nonneg_left (prod_le_prod₀
                (fun s _ => touchRate_nonneg eff hr s) (fun s _ => htouch s))
                (prod_nonneg fun t _ => sq_nonneg _)
          _ = ∏ s ∈ A, θ s ^ 2 := by rw [mul_comm, prod_sdiff (subU hJ)]
          _ ≤ ∏ s ∈ C, θ s := hhalf A (mem_powerset.mp hAC) hhA
    _ ≤ ∑ A ∈ C.powerset, ∑ J ∈ disjointPairs eff A, (∏ μ ∈ J, ρ μ) * ∏ s ∈ C, θ s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ =>
          sum_nonneg fun J _ => term_nonneg J
    _ = ∑ J ∈ disjointPairs eff C, ∑ A ∈ C.powerset with J.biUnion eff ⊆ A,
          (∏ μ ∈ J, ρ μ) * ∏ s ∈ C, θ s := by
        refine sum_comm' fun A J => ?_
        simp only [mem_filter, mem_powerset, mem_dP]
        constructor
        · rintro ⟨hAC, h1, h2⟩
          exact ⟨⟨hAC, biUnion_subset.mpr fun μ hμ => (h1 μ hμ).2⟩,
            fun μ hμ => ⟨(h1 μ hμ).1, (h1 μ hμ).2.trans hAC⟩, h2⟩
        · rintro ⟨⟨hAC, hU⟩, h1, h2⟩
          exact ⟨hAC, fun μ hμ => ⟨(h1 μ hμ).1, (subset_biUnion_of_mem eff hμ).trans hU⟩, h2⟩
    _ ≤ ∑ J ∈ disjointPairs eff C, (2 ^ C.card * ∏ s ∈ C, θ s) * ∏ μ ∈ J, ρ μ / 4 := by
        refine sum_le_sum fun J hJ => ?_
        rw [sum_const, nsmul_eq_mul]
        have hc := card_filter_superset_le C (J.biUnion eff) (subU hJ)
        rw [cardU hJ] at hc
        have h2J : 2 * J.card ≤ C.card := by
          have := card_le_card (subU hJ); rwa [cardU hJ] at this
        have hpow : (2 : ℝ) ^ (C.card - 2 * J.card) * 4 ^ J.card = 2 ^ C.card := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, Nat.sub_add_cancel h2J]
        have hc' : ((C.powerset.filter fun A => J.biUnion eff ⊆ A).card : ℝ) ≤
            2 ^ (C.card - 2 * J.card) := by exact_mod_cast hc
        calc _ ≤ (2 : ℝ) ^ (C.card - 2 * J.card) * ((∏ μ ∈ J, ρ μ) * ∏ s ∈ C, θ s) :=
              mul_le_mul_of_nonneg_right hc' (term_nonneg J)
          _ = _ := by
              rw [prod_div_distrib, prod_const, ← hpow]
              field_simp
    _ ≤ (2 ^ C.card * ∏ s ∈ C, θ s) * ∑ J ∈ (pairs eff C).powerset, ∏ μ ∈ J, ρ μ / 4 := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun J _ _ => prod_nonneg fun μ _ => div_nonneg (hρ μ) (by norm_num))
          (mul_nonneg (by positivity) hθC)
    _ = (2 ^ C.card * ∏ s ∈ C, θ s) * ∏ μ ∈ pairs eff C, (ρ μ / 4 + 1) := by
        rw [prod_add]
        simp
    _ = (∏ s ∈ C, 2 * θ s) * ∏ μ ∈ pairs eff C, (1 + ρ μ / 4) := by
        rw [prod_mul_distrib, prod_const]
        exact congrArg _ (prod_congr rfl fun μ _ => add_comm _ _)

/-- **The binomial count of hook positions** (DKLP §7, toric.tex lines 1344–1376). Mechanisms
`eff μ` of at most two links with a local stochastic law of rates `r`; a weight `θ s > 0` per
link with `α s ≤ θ s²` (`touchRate`); an anchor `anc μ ∈ eff μ` for every hook; and a notion
`half` of heavy subsets of the chain `C` with `∏_A θ² ≤ ∏_C θ`. If the flipped pattern
`pat F` is flipped by faulty mechanisms, then
`P(C ∩ pat F is heavy) ≤ ∏_{s ∈ C} 2 θ s ∏_{μ hook, anc μ = s} (1 + ρ μ / 4)`. -/
theorem sum_heavy_le (eff : M → Finset S) (heff : ∀ μ, (eff μ).card ≤ 2)
    {W : Finset M → ℝ} {r : M → ℝ} (noise : IsLocalStochastic W r) (θ : S → ℝ)
    (hθ : ∀ s, 0 < θ s) (htouch : ∀ s, touchRate eff r s ≤ θ s ^ 2) (anc : M → S)
    (hanc : ∀ μ, (eff μ).card = 2 → anc μ ∈ eff μ) (pat : Finset M → Finset S)
    (hpat : ∀ F, pat F ⊆ F.biUnion eff) (C : Finset S) (half : Finset S → Prop)
    [DecidablePred half] (hhalf : ∀ A ⊆ C, half A → ∏ s ∈ A, θ s ^ 2 ≤ ∏ s ∈ C, θ s) :
    ∑ F with half (C ∩ pat F), W F ≤
      ∏ s ∈ C, 2 * θ s * ∏ μ ∈ pairs eff univ with anc μ = s,
        (1 + hookRatio eff r θ μ / 4) := by
  classical
  set ρ := hookRatio eff r θ
  have hr := noise.rate_nonneg
  have hθ2 : ∀ μ, 0 < ∏ t ∈ eff μ, θ t ^ 2 := fun μ => prod_pos fun t _ => pow_pos (hθ t) 2
  have hρ : ∀ μ, 0 ≤ ρ μ := fun μ => div_nonneg (hr μ) (hθ2 μ).le
  calc ∑ F with half (C ∩ pat F), W F
      ≤ (∏ s ∈ C, 2 * θ s) * ∏ μ ∈ pairs eff C, (1 + ρ μ / 4) :=
        sum_heavy_le_pairs eff heff noise θ hθ htouch pat hpat C half hhalf
    _ ≤ (∏ s ∈ C, 2 * θ s) *
          ∏ s ∈ C, ∏ μ ∈ pairs eff univ with anc μ = s, (1 + ρ μ / 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun s _ => by
          have := hθ s; positivity)
        rw [prod_fiberwise_eq_prod_filter]
        have hsub : pairs eff C ⊆ (pairs eff univ).filter fun μ => anc μ ∈ C := by
          intro μ hμ
          simp only [pairs, mem_filter, mem_univ, true_and, subset_univ, and_true] at hμ ⊢
          exact ⟨hμ.1, hμ.2 (hanc μ hμ.1)⟩
        have one_le : ∀ μ, 1 ≤ 1 + ρ μ / 4 := fun μ => by
          have := hρ μ; linarith
        exact prod_le_prod_of_subset_of_one_le₀ hsub
          (fun μ _ => (zero_le_one.trans (one_le μ))) fun μ _ _ => one_le μ
    _ = ∏ s ∈ C, 2 * θ s * ∏ μ ∈ pairs eff univ with anc μ = s, (1 + ρ μ / 4) := by
        rw [← prod_mul_distrib]

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] in
/-- Half-heaviness of a minimum-cost decoder's residual (DKLP §5.2) in product form: with
`θ s = b ^ (- c s)`, `b ≥ 1`, a subset `A` with `∑_C c ≤ 2 ∑_A c` has
`∏_A θ² ≤ ∏_C θ`. -/
theorem prod_sq_le_of_cost (c : S → ℕ) {b : ℝ} (hb : 1 ≤ b) {A C : Finset S}
    (hA : ∑ s ∈ C, c s ≤ 2 * ∑ s ∈ A, c s) :
    ∏ s ∈ A, ((b ^ c s)⁻¹) ^ 2 ≤ ∏ s ∈ C, (b ^ c s)⁻¹ := by
  have hb0 : 0 < b := by linarith
  have e1 : ∏ s ∈ A, ((b ^ c s)⁻¹) ^ 2 = b⁻¹ ^ ∑ s ∈ A, 2 * c s := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun s _ => by rw [inv_pow, ← pow_mul, inv_pow, mul_comm]
  have e2 : ∏ s ∈ C, (b ^ c s)⁻¹ = b⁻¹ ^ ∑ s ∈ C, c s := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun s _ => by rw [inv_pow]
  rw [e1, e2, ← mul_sum]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb) hA

/-- **The binomial hook count for a minimum-cost decoder** (DKLP §5.2 and §7). Decoder costs
`c s ∈ ℕ` and a base `b ≥ 1` give the single-error weights `θ s² = b ^ (- 2 c s)` (DKLP's
`p_single`, `q_single` in the weight `H log p_single⁻¹ + V log q_single⁻¹`). If the total rate
of the mechanisms meeting each link is at most `θ s²`, the residual pattern of the decoder is
half-heavy on `C` (`∑_C c ≤ 2 ∑_{C ∩ pat F} c`) with probability at most
`∏_{s ∈ C} 2 θ s ∏_{μ hook anchored at s} (1 + ρ μ / 4)`. -/
theorem sum_heavy_le_cost (eff : M → Finset S) (heff : ∀ μ, (eff μ).card ≤ 2)
    {W : Finset M → ℝ} {r : M → ℝ} (noise : IsLocalStochastic W r) (c : S → ℕ) {b : ℝ}
    (hb : 1 ≤ b) (htouch : ∀ s, touchRate eff r s ≤ ((b ^ c s)⁻¹) ^ 2) (anc : M → S)
    (hanc : ∀ μ, (eff μ).card = 2 → anc μ ∈ eff μ) (pat : Finset M → Finset S)
    (hpat : ∀ F, pat F ⊆ F.biUnion eff) (C : Finset S) :
    ∑ F with ∑ s ∈ C, c s ≤ 2 * ∑ s ∈ C ∩ pat F, c s, W F ≤
      ∏ s ∈ C, 2 * (b ^ c s)⁻¹ * ∏ μ ∈ pairs eff univ with anc μ = s,
        (1 + hookRatio eff r (fun t => (b ^ c t)⁻¹) μ / 4) := by
  have hb0 : 0 < b := by linarith
  exact sum_heavy_le eff heff noise (fun t => (b ^ c t)⁻¹) (fun s => by positivity) htouch
    anc hanc pat hpat C (fun A => ∑ s ∈ C, c s ≤ 2 * ∑ s ∈ A, c s) fun A _ hA =>
      prod_sq_le_of_cost c hb hA

omit [Fintype S] in
/-- **The binomial hook count for a minimum-cost decoder, hooks inside the chain** (DKLP §5.2
and §7). As `sum_heavy_le_cost`, with the hook factors only for the hooks whose two links both
lie on `C`: the residual pattern of a minimum-cost decoder is half-heavy on `C` with probability
at most `∏_{s ∈ C} 2 θ s · ∏_{μ hook, eff μ ⊆ C} (1 + ρ μ / 4)`, `θ s = b ^ (- c s)`. -/
theorem sum_heavy_le_cost_pairs (eff : M → Finset S) (heff : ∀ μ, (eff μ).card ≤ 2)
    {W : Finset M → ℝ} {r : M → ℝ} (noise : IsLocalStochastic W r) (c : S → ℕ) {b : ℝ}
    (hb : 1 ≤ b) (htouch : ∀ s, touchRate eff r s ≤ ((b ^ c s)⁻¹) ^ 2)
    (pat : Finset M → Finset S) (hpat : ∀ F, pat F ⊆ F.biUnion eff) (C : Finset S) :
    ∑ F with ∑ s ∈ C, c s ≤ 2 * ∑ s ∈ C ∩ pat F, c s, W F ≤
      (∏ s ∈ C, 2 * (b ^ c s)⁻¹) *
        ∏ μ ∈ pairs eff C, (1 + hookRatio eff r (fun t => (b ^ c t)⁻¹) μ / 4) := by
  have hb0 : 0 < b := by linarith
  exact sum_heavy_le_pairs eff heff noise (fun t => (b ^ c t)⁻¹) (fun s => by positivity)
    htouch pat hpat C (fun A => ∑ s ∈ C, c s ≤ 2 * ∑ s ∈ A, c s) fun A _ hA =>
      prod_sq_le_of_cost c hb hA

end HookPairs

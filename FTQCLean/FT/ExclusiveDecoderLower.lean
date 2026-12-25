/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.DecoderLower
import FTQCLean.FT.Noise.ExclusiveLower

/-!
# Decoder-independent lower bounds under exclusive noise, uniformly in the circuit size

Let `G` be a set of fault mechanisms at distinct sites whose flip is undetectable but changes the
outcome: every decoder gets `E` or `E ∆ G` wrong. Under exclusive noise with rate `r` per
mechanism and total rate at most `p` per site, the decoded law is at least
`C(|G|, k) r^k (1 - p)^k` away from the ideal outcome, for every `k` with `|G| < 2k ≤ 2|G|`.

The bound does not depend on the number of sites of the circuit. Work with the per-site choices
`c` of exclusive noise. Flipping the sites of `G` between "no fault" and "the mechanism of `G`"
(`toggle`) maps the choices with `k` mechanisms of `G` to those with `|G| - k`, and changes the
fault path by `G`. Each choice and its flip agree off the sites of `G`, so the other sites
contribute a common factor, which sums to `1`. At a tie `|G| = 2k` the flip maps the choices with
`k` mechanisms of `G` to themselves, and the bound holds with half the weight.

## Main definitions

* `ExclusivePairs.toggle σ G c`: flip every site of `G` between no fault and its mechanism of
  `G`.
* `ExclusivePairs.onSet σ G c`: the mechanisms of `G` switched on by the choice `c`.

## Main results

* `ExclusivePairs.choicePath_toggle`: flipping changes the fault path by `G`.
* `ExclusivePairs.sum_offProd_eq_choose`: the choices with `k` mechanisms of `G` switched on carry
  total weight `C(|G|, k)` off the sites of `G`.
* `ExclusivePairs.le_tvDist_mixedLaw_exclusive`: the lower bound for outcome maps.
* `MinWeightConverse.le_tvDist_mixedDecodedOutLaw_exclusive`: the lower bound for every decoder.
* `ExclusivePairs.le_tvDist_mixedLaw_exclusive_tie`,
  `MinWeightConverse.le_tvDist_mixedDecodedOutLaw_exclusive_tie`: the same at a tie.
-/

open Finset ComposableFT MinWeightConverse

namespace ExclusivePairs

variable {Loc Site : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Site] [DecidableEq Site]
variable {σ : Loc → Site}

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem choiceOf_spec {G : Finset Loc} {s : Site} {g : Loc} (h : choiceOf σ G s = some g) :
    g ∈ G ∧ σ g = s := by
  by_cases hex : ∃ l ∈ G, σ l = s
  · simp only [choiceOf, hex, ↓reduceDIte, Option.some.injEq] at h
    subst h
    exact Classical.choose_spec hex
  · simp [choiceOf, hex] at h

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem choiceOf_self {G : Finset Loc} (hG : Set.InjOn σ G) {g : Loc} (hg : g ∈ G) :
    choiceOf σ G (σ g) = some g :=
  choiceOf_of_mem hG hg

variable (σ) in
/-- Flip every site of `G` between no fault and its mechanism of `G`; keep the other sites. -/
noncomputable def toggle (G : Finset Loc) (c : Site → Option Loc) (s : Site) : Option Loc :=
  match choiceOf σ G s with
  | none => c s
  | some g => if c s = none then some g else none

variable (σ) in
/-- The mechanisms of `G` switched on by the choice `c`. -/
def onSet (G : Finset Loc) (c : Site → Option Loc) : Finset Loc :=
  G.filter fun g => c (σ g) = some g

omit [Fintype Loc] [Fintype Site] [DecidableEq Site] in
theorem onSet_subset (G : Finset Loc) (c : Site → Option Loc) : onSet σ G c ⊆ G :=
  filter_subset _ _

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_of_none {G : Finset Loc} {c : Site → Option Loc} {s : Site}
    (h : choiceOf σ G s = none) : toggle σ G c s = c s := by
  simp [toggle, h]

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_of_some {G : Finset Loc} {c : Site → Option Loc} {s : Site} {g : Loc}
    (h : choiceOf σ G s = some g) :
    toggle σ G c s = if c s = none then some g else none := by
  simp [toggle, h]

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_self {G : Finset Loc} (hG : Set.InjOn σ G) (c : Site → Option Loc) {g : Loc}
    (hg : g ∈ G) : toggle σ G c (σ g) = if c (σ g) = none then some g else none :=
  toggle_of_some (choiceOf_self hG hg)

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_of_not_mem {G : Finset Loc} {c : Site → Option Loc} {s : Site}
    (hs : s ∉ G.image σ) : toggle σ G c s = c s :=
  toggle_of_none (choiceOf_of_not_mem fun l hl h => hs (mem_image.2 ⟨l, hl, h⟩))

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem isCol_toggle {G : Finset Loc} (hG : Set.InjOn σ G) (c : Site → Option Loc) :
    ∀ g ∈ G, toggle σ G c (σ g) = none ∨ toggle σ G c (σ g) = some g := by
  intro g hg
  rw [toggle_self hG c hg]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [Fintype Loc] [Fintype Site] in
theorem onSet_toggle {G : Finset Loc} (hG : Set.InjOn σ G) {c : Site → Option Loc}
    (hc : ∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) :
    onSet σ G (toggle σ G c) = G \ onSet σ G c := by
  ext g
  simp only [onSet, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun ⟨_, h'⟩ => ?_⟩
    rw [toggle_self hG c hg, h'] at h
    simp at h
  · rintro ⟨hg, h⟩
    refine ⟨hg, ?_⟩
    rw [toggle_self hG c hg]
    rcases hc g hg with h0 | h0
    · simp [h0]
    · exact absurd ⟨hg, h0⟩ h

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem toggle_toggle {G : Finset Loc} {c : Site → Option Loc}
    (hc : ∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) :
    toggle σ G (toggle σ G c) = c := by
  funext s
  cases h : choiceOf σ G s with
  | none => rw [toggle_of_none h, toggle_of_none h]
  | some g =>
    obtain ⟨hg, rfl⟩ := choiceOf_spec h
    rw [toggle_of_some h, toggle_of_some h]
    rcases hc g hg with h0 | h0 <;> simp [h0]

omit [Fintype Site] in
/-- **Flipping the sites of `G` changes the fault path by `G`.** -/
theorem choicePath_toggle {G : Finset Loc} (hG : Set.InjOn σ G) {c : Site → Option Loc}
    (hc : ∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) :
    choicePath σ (toggle σ G c) = symmDiff (choicePath σ c) G := by
  ext l
  rw [mem_choicePath, mem_symmDiff, mem_choicePath]
  cases h : choiceOf σ G (σ l) with
  | none =>
    rw [toggle_of_none h]
    have hl : l ∉ G := fun hl => by
      rw [choiceOf_self hG hl] at h
      exact Option.some_ne_none l h
    tauto
  | some g =>
    obtain ⟨hg, hgl⟩ := choiceOf_spec h
    rw [toggle_of_some h]
    have key : l ∈ G ↔ g = l := ⟨fun hl => hG hg hl hgl, fun e => e ▸ hg⟩
    rw [key, ← hgl]
    rcases hc g hg with h0 | h0 <;> simp [h0]

/-! ### Weights -/

variable {r p : ℝ}

omit [DecidableEq Loc] [Fintype Site] in
theorem one_sub_le_siteProb_none (hq : ∀ s, ∑ l with σ l = s, r ≤ p) (s : Site) :
    1 - p ≤ siteProb σ (fun _ => r) s none := by
  simp only [siteProb]
  linarith [hq s]

/-- The product of the site probabilities over the sites outside `G`. -/
noncomputable def offProd (σ : Loc → Site) (r : ℝ) (G : Finset Loc) (c : Site → Option Loc) : ℝ :=
  ∏ s ∈ (G.image σ)ᶜ, siteProb σ (fun _ => r) s (c s)

omit [DecidableEq Loc] in
theorem offProd_toggle (G : Finset Loc) (c : Site → Option Loc) :
    offProd σ r G (toggle σ G c) = offProd σ r G c :=
  prod_congr rfl fun _ hs => by rw [toggle_of_not_mem (mem_compl.1 hs)]

omit [DecidableEq Loc] in
theorem offProd_nonneg (hr0 : 0 ≤ r) (hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1) (G : Finset Loc)
    (c : Site → Option Loc) : 0 ≤ offProd σ r G c :=
  prod_nonneg fun s _ => siteProb_nonneg (fun _ => hr0) hq1 s _

omit [DecidableEq Loc] in
/-- The probability of a choice: the sites of `G`, times the other sites. -/
theorem prod_siteProb_eq {G : Finset Loc} (hG : Set.InjOn σ G) (c : Site → Option Loc) :
    ∏ s, siteProb σ (fun _ => r) s (c s) =
      (∏ g ∈ G, siteProb σ (fun _ => r) (σ g) (c (σ g))) * offProd σ r G c := by
  rw [offProd, ← prod_mul_prod_compl (G.image σ), prod_image hG]

omit [Fintype Site] in
/-- On the sites of `G`, a choice with `a` mechanisms of `G` switched on has probability at least
`r^a (1 - p)^(|G| - a)`. -/
theorem le_prod_col (hr0 : 0 ≤ r) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p)
    {G : Finset Loc} {c : Site → Option Loc}
    (hc : ∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) :
    r ^ (onSet σ G c).card * (1 - p) ^ (G.card - (onSet σ G c).card) ≤
      ∏ g ∈ G, siteProb σ (fun _ => r) (σ g) (c (σ g)) := by
  rw [← prod_filter_mul_prod_filter_not G fun g => c (σ g) = some g]
  have hcard : (G.filter fun g => ¬ c (σ g) = some g).card = G.card - (onSet σ G c).card := by
    rw [onSet, ← card_filter_add_card_filter_not (s := G) fun g => c (σ g) = some g]
    omega
  have hon : ∏ g ∈ G with c (σ g) = some g, siteProb σ (fun _ => r) (σ g) (c (σ g)) =
      r ^ (onSet σ G c).card := by
    rw [onSet, ← prod_const]
    refine prod_congr rfl fun g hg => ?_
    rw [(mem_filter.1 hg).2]
    simp [siteProb]
  rw [hon]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
  · rw [← hcard, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by linarith) fun g hg => ?_
    obtain ⟨hgG, hne⟩ := mem_filter.1 hg
    rcases hc g hgG with h0 | h0
    · rw [h0]; exact one_sub_le_siteProb_none hq _
    · exact absurd h0 hne

/-! ### Counting -/

omit [Fintype Loc] [Fintype Site] in
theorem choiceOf_of_subset {G Y : Finset Loc} (hG : Set.InjOn σ G) (hY : Y ⊆ G) {g : Loc}
    (hg : g ∈ G) : choiceOf σ Y (σ g) = if g ∈ Y then some g else none := by
  split_ifs with h
  · exact choiceOf_of_mem (hG.mono (coe_subset.2 hY)) h
  · exact choiceOf_of_not_mem fun l hl e => h (hG (hY hl) hg e ▸ hl)

/-- The choices that switch on exactly the mechanisms `Y ⊆ G` among the sites of `G` carry total
weight `1` off the sites of `G`. -/
theorem sum_pattern_offProd (G Y : Finset Loc) :
    ∑ c : Site → Option Loc,
        (if ∀ g ∈ G, c (σ g) = choiceOf σ Y (σ g) then offProd σ r G c else 0) = 1 := by
  set h : Site → Option Loc → ℝ := fun s o =>
    if s ∈ G.image σ then (if o = choiceOf σ Y s then 1 else 0) else siteProb σ (fun _ => r) s o
  have hprod : ∀ c : Site → Option Loc, ∏ s, h s (c s) =
      if ∀ g ∈ G, c (σ g) = choiceOf σ Y (σ g) then offProd σ r G c else 0 := by
    intro c
    rw [← prod_mul_prod_compl (G.image σ)]
    have h1 : ∏ s ∈ G.image σ, h s (c s) =
        ∏ s ∈ G.image σ, (if c s = choiceOf σ Y s then (1 : ℝ) else 0) :=
      prod_congr rfl fun s hs => by simp only [h, hs, ↓reduceIte]
    have h2 : ∏ s ∈ (G.image σ)ᶜ, h s (c s) = offProd σ r G c :=
      prod_congr rfl fun s hs => by simp only [h, mem_compl.1 hs, ↓reduceIte]
    rw [h1, h2, prod_boole]
    simp only [forall_mem_image, ite_mul, one_mul, zero_mul]
  simp_rw [← hprod]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  refine prod_eq_one fun s _ => ?_
  by_cases hs : s ∈ G.image σ
  · simp only [h, hs, ↓reduceIte, sum_ite_eq', mem_univ]
  · simp only [h, hs, ↓reduceIte]
    exact sum_siteProb s

/-- **Counting the choices.** The choices with exactly `k` mechanisms of `G` switched on, and
none of the other mechanisms at the sites of `G`, carry total weight `C(|G|, k)` off the sites of
`G`. -/
theorem sum_offProd_eq_choose {G : Finset Loc} (hG : Set.InjOn σ G) (k : ℕ) :
    ∑ c ∈ univ.filter (fun c : Site → Option Loc =>
        (∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) ∧ (onSet σ G c).card = k),
      offProd σ r G c = (G.card.choose k : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (g := onSet σ G) (t := G.powersetCard k)
    fun c hc => mem_powersetCard.2 ⟨filter_subset _ _, (mem_filter.1 hc).2.2⟩]
  rw [← card_powersetCard, cast_card]
  refine sum_congr rfl fun Y hY => ?_
  obtain ⟨hYG, hYk⟩ := mem_powersetCard.1 hY
  rw [← sum_pattern_offProd (σ := σ) (r := r) G Y, filter_filter, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hc, _⟩, rfl⟩ g hg
    rw [choiceOf_of_subset hG (onSet_subset G c) hg]
    by_cases h : c (σ g) = some g
    · have hm : g ∈ onSet σ G c := mem_filter.2 ⟨hg, h⟩
      simp only [hm, ↓reduceIte, h]
    · have hm : g ∉ onSet σ G c := fun h' => h (mem_filter.1 h').2
      simp only [hm, ↓reduceIte]
      exact (hc g hg).resolve_right h
  · intro hc
    have hc' : ∀ g ∈ G, c (σ g) = if g ∈ Y then some g else none := fun g hg => by
      rw [hc g hg, choiceOf_of_subset hG hYG hg]
    have hon : onSet σ G c = Y := by
      ext g
      simp only [onSet, mem_filter]
      constructor
      · rintro ⟨hg, h⟩
        rw [hc' g hg] at h
        by_contra hgY
        simp [hgY] at h
      · intro hgY
        exact ⟨hYG hgY, by rw [hc' g (hYG hgY)]; simp only [hgY, ↓reduceIte]⟩
    refine ⟨⟨fun g hg => ?_, by rw [hon, hYk]⟩, hon⟩
    rw [hc' g hg]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-! ### The lower bound -/

/-- **A choice or its flip gives a wrong outcome.** Let `G` be a set of mechanisms at distinct
sites such that, for every fault path `E`, the outcome `y` is wrong on `E` or on `E ∆ G`. The
choices with `k` mechanisms of `G` switched on have, together with their flips, wrong outcomes of
total weight at least `C(|G|, k) r^k (1 - p)^k`, if neither power increases from the choice to its
flip, which has `|G| - k` mechanisms of `G` switched on. -/
theorem choose_mul_le_sum_wrong {Out : Type*} [DecidableEq Out]
    (y : Finset Loc → Option Out) (x₀ : Option Out) {G : Finset Loc} (hG : Set.InjOn σ G)
    (hy : ∀ E, y E ≠ x₀ ∨ y (symmDiff E G) ≠ x₀) {k : ℕ} (hkG : k ≤ G.card)
    (hr0 : 0 ≤ r) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p)
    (hrk : r ^ k ≤ r ^ (G.card - k)) (hpk : (1 - p) ^ k ≤ (1 - p) ^ (G.card - k))
    {f : (Site → Option Loc) → ℝ}
    (hf : ∀ c, f c = if y (choicePath σ c) ≠ x₀ then ∏ s, siteProb σ (fun _ => r) s (c s) else 0) :
    (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) ≤
      ∑ c with (∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) ∧ (onSet σ G c).card = k,
        (f c + f (toggle σ G c)) := by
  have hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1 := fun s => (hq s).trans hp1
  have hf0 : ∀ c, 0 ≤ f c := fun c => by
    rw [hf]
    split_ifs
    · exact prod_nonneg fun s _ => siteProb_nonneg (fun _ => hr0) hq1 s _
    · exact le_rfl
  have h1p : 0 ≤ 1 - p := by linarith
  rw [← sum_offProd_eq_choose (r := r) hG k, sum_mul]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨hcol, hcard⟩ := (mem_filter.1 hc).2
  have hoff := offProd_nonneg hr0 hq1 G c
  rw [mul_comm]
  rcases hy (choicePath σ c) with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (hf0 _))
    rw [hf, ite_eq_left h, prod_siteProb_eq hG]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_prod_col hr0 hp1 hq hcol)) hoff
    rw [hcard]
    exact mul_le_mul_of_nonneg_left hpk (pow_nonneg hr0 _)
  · refine le_trans ?_ (le_add_of_nonneg_left (hf0 _))
    rw [← choicePath_toggle hG hcol] at h
    rw [hf, ite_eq_left h, prod_siteProb_eq hG, offProd_toggle]
    refine mul_le_mul_of_nonneg_right
      (le_trans ?_ (le_prod_col hr0 hp1 hq (isCol_toggle hG c))) hoff
    rw [onSet_toggle hG hcol, card_sdiff_of_subset (onSet_subset G c), hcard,
      show G.card - (G.card - k) = k by omega]
    exact mul_le_mul_of_nonneg_right hrk (pow_nonneg h1p _)

/-- Under exclusive noise the law of the outcome is away from the ideal one by at least the
weight of any set of choices with a wrong outcome. -/
theorem sum_wrong_le_tvDist {Out : Type*} [Fintype Out] [DecidableEq Out]
    (y : Finset Loc → Option Out) (x₀ : Option Out) (hr0 : 0 ≤ r)
    (hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1) (A : Finset (Site → Option Loc)) :
    ∑ c ∈ A, (if y (choicePath σ c) ≠ x₀ then ∏ s, siteProb σ (fun _ => r) s (c s) else 0) ≤
      tvDist (mixedLaw (exclusiveWeight σ fun _ => r) fun E => delta (y E)) (delta x₀) := by
  have hls := isLocalStochastic_exclusiveWeight (σ := σ) (q := fun _ => r) (fun _ => hr0) hq1
  refine le_trans ?_ (le_tvDist_mixedLaw_delta hls.nonneg hls.sum_eq_one y x₀
    (univ.filter fun E => y E ≠ x₀) fun E hE => (mem_filter.1 hE).2)
  rw [sum_exclusiveWeight (fun E => y E ≠ x₀)]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => ?_
  split_ifs
  · exact prod_nonneg fun s _ => siteProb_nonneg (fun _ => hr0) hq1 s _
  · exact le_rfl

/-- **Decoder-independent lower bound under exclusive noise.** Let `G` be a set of mechanisms at
distinct sites such that, for every fault path `E`, the outcome `y` is wrong on `E` or on
`E ∆ G`. Under exclusive noise with rate `r ≤ 1` per mechanism and total rate at most `p ≤ 1` per
site, for every `k` with `|G| < 2k` and `k ≤ |G|`, the law of the outcome is at least
`C(|G|, k) r^k (1 - p)^k` away from the point mass at the ideal outcome `x₀`. -/
theorem le_tvDist_mixedLaw_exclusive {Out : Type*} [Fintype Out] [DecidableEq Out]
    (y : Finset Loc → Option Out) (x₀ : Option Out) {G : Finset Loc} (hG : Set.InjOn σ G)
    (hy : ∀ E, y E ≠ x₀ ∨ y (symmDiff E G) ≠ x₀) {k : ℕ} (hk : G.card < 2 * k)
    (hkG : k ≤ G.card) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) ≤
      tvDist (mixedLaw (exclusiveWeight σ fun _ => r) fun E => delta (y E)) (delta x₀) := by
  set A := univ.filter (fun c : Site → Option Loc =>
    (∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) ∧ (onSet σ G c).card = k)
  have hinj : Set.InjOn (toggle σ G) A := fun c₁ h₁ c₂ h₂ e => by
    have e' := congrArg (toggle σ G) e
    rwa [toggle_toggle (mem_filter.1 h₁).2.1, toggle_toggle (mem_filter.1 h₂).2.1] at e'
  have hdisj : Disjoint A (A.image (toggle σ G)) := by
    rw [disjoint_left]
    intro c hc hc'
    obtain ⟨c', hc'A, rfl⟩ := mem_image.1 hc'
    obtain ⟨hcol', hcard'⟩ := (mem_filter.1 hc'A).2
    have h := (mem_filter.1 hc).2.2
    rw [onSet_toggle hG hcol', card_sdiff_of_subset (onSet_subset G c'), hcard'] at h
    omega
  refine (choose_mul_le_sum_wrong y x₀ hG hy hkG hr0 hp1 hq
    (pow_le_pow_of_le_one hr0 hr1 (by omega))
    (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)) fun _ => rfl).trans ?_
  rw [sum_add_distrib, ← sum_image hinj (f := fun c =>
    if y (choicePath σ c) ≠ x₀ then ∏ s, siteProb σ (fun _ => r) s (c s) else 0),
    ← sum_union hdisj]
  exact sum_wrong_le_tvDist y x₀ hr0 (fun s => (hq s).trans hp1) _

/-- **Decoder-independent lower bound under exclusive noise at a tie.** Let `G` be a set of
`2k` mechanisms at distinct sites such that, for every fault path `E`, the outcome `y` is wrong on
`E` or on `E ∆ G`. Under exclusive noise with rate `r ≤ 1` per mechanism and total rate at most
`p ≤ 1` per site, the law of the outcome is at least `C(2k, k) r^k (1 - p)^k / 2` away from the
point mass at the ideal outcome `x₀`. -/
theorem le_tvDist_mixedLaw_exclusive_tie {Out : Type*} [Fintype Out] [DecidableEq Out]
    (y : Finset Loc → Option Out) (x₀ : Option Out) {G : Finset Loc} (hG : Set.InjOn σ G)
    (hy : ∀ E, y E ≠ x₀ ∨ y (symmDiff E G) ≠ x₀) {k : ℕ} (hk : G.card = 2 * k)
    (hr0 : 0 ≤ r) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) / 2 ≤
      tvDist (mixedLaw (exclusiveWeight σ fun _ => r) fun E => delta (y E)) (delta x₀) := by
  set A := univ.filter (fun c : Site → Option Loc =>
    (∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) ∧ (onSet σ G c).card = k)
  have hmaps : ∀ c ∈ A, toggle σ G c ∈ A := by
    intro c hc
    obtain ⟨hcol, hcard⟩ := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨mem_univ _, isCol_toggle hG c, ?_⟩
    rw [onSet_toggle hG hcol, card_sdiff_of_subset (onSet_subset G c), hcard]
    omega
  have hsub : G.card - k = k := by omega
  have h := choose_mul_le_sum_wrong y x₀ hG hy (k := k) (by omega) hr0 hp1 hq (by rw [hsub])
    (by rw [hsub]) fun _ => rfl
  have hswap := sum_nbij' (s := A) (t := A)
    (f := fun c => if y (choicePath σ (toggle σ G c)) ≠ x₀ then
      ∏ s, siteProb σ (fun _ => r) s (toggle σ G c s) else 0)
    (g := fun c => if y (choicePath σ c) ≠ x₀ then ∏ s, siteProb σ (fun _ => r) s (c s) else 0)
    (toggle σ G) (toggle σ G) hmaps hmaps (fun c hc => toggle_toggle (mem_filter.1 hc).2.1)
    (fun c hc => toggle_toggle (mem_filter.1 hc).2.1) fun _ _ => rfl
  rw [sum_add_distrib, hswap] at h
  linarith [sum_wrong_le_tvDist y x₀ hr0 (fun s => (hq s).trans hp1) A]

end ExclusivePairs

theorem F2.indicator_symmDiff {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    F2.indicator (symmDiff A B) = F2.indicator A + F2.indicator B := by
  funext i
  simp only [Pi.add_apply, F2.indicator_apply, mem_symmDiff]
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
  · simp only [hA, hB, not_true_eq_false, and_false, or_self, ↓reduceIte]
    decide
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

theorem F2.indicator_add_symmDiff {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    F2.indicator A + F2.indicator (symmDiff A B) = F2.indicator B := by
  rw [F2.indicator_symmDiff, ← add_assoc]
  funext x
  simp only [Pi.add_apply, CharTwo.add_self_eq_zero, zero_add]

namespace MinWeightConverse

open FTQCLean.Semantics Matrix

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- **The lower bound for every decoder under exclusive noise, uniformly in the circuit size.**
If the clean circuit has the deterministic outcome `(d₀, o₀)` on `ρ` and `G` is a nontrivial
logical of the detector error model with its mechanisms at distinct sites, then under exclusive
noise with rate `r ≤ 1` per mechanism and total rate at most `p ≤ 1` per site, every decoder has
decoded output law at least `C(|G|, k) r^k (1 - p)^k` away from the ideal law, for every `k` with
`|G| < 2k ≤ 2|G|`. -/
theorem le_tvDist_mixedDecodedOutLaw_exclusive
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c) (dec : Decoder (dem c δ Λ))
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {Site : Type*} [Fintype Site] [DecidableEq Site] {σ : Λ.Mech → Site} {G : Finset Λ.Mech}
    (hG : Set.InjOn σ G) (hlog : (dem c δ Λ).IsLogical (F2.indicator G)) {k : ℕ}
    (hk : G.card < 2 * k) (hkG : k ≤ G.card) {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) ≤
      tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ (exclusiveWeight σ fun _ => r))
        (liftIdeal (delta o₀)) := by
  rw [liftIdeal_delta, mixedDecodedOutLaw_eq_of_det c δ Λ dec ρ d₀ o₀ hdet]
  exact ExclusivePairs.le_tvDist_mixedLaw_exclusive _ _ hG
    (fun E => decodeDetObs_ne_or_ne _ dec d₀ o₀ (by rwa [F2.indicator_add_symmDiff]))
    hk hkG hr0 hr1 hp0 hp1 hq

/-- **The lower bound for every decoder at a tie.** Let `G` be a nontrivial logical of the
detector error model with `2k` mechanisms at distinct sites, and let the clean detectors and
observables be deterministic. Under exclusive noise with rate `r` per mechanism and total rate at
most `p ≤ 1` per site, every decoder is at least `C(2k, k) r^k (1 - p)^k / 2` away from the ideal
outcome. For an even distance `d = 2k` this gives the exponent `d/2`, which the sharp cluster
bound matches. -/
theorem le_tvDist_mixedDecodedOutLaw_exclusive_tie
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c) (dec : Decoder (dem c δ Λ))
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {Site : Type*} [Fintype Site] [DecidableEq Site] {σ : Λ.Mech → Site} {G : Finset Λ.Mech}
    (hG : Set.InjOn σ G) (hlog : (dem c δ Λ).IsLogical (F2.indicator G)) {k : ℕ}
    (hk : G.card = 2 * k) {r p : ℝ} (hr0 : 0 ≤ r) (hp1 : p ≤ 1)
    (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) / 2 ≤
      tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ (exclusiveWeight σ fun _ => r))
        (liftIdeal (delta o₀)) := by
  rw [liftIdeal_delta, mixedDecodedOutLaw_eq_of_det c δ Λ dec ρ d₀ o₀ hdet]
  exact ExclusivePairs.le_tvDist_mixedLaw_exclusive_tie _ _ hG
    (fun E => decodeDetObs_ne_or_ne _ dec d₀ o₀ (by rwa [F2.indicator_add_symmDiff])) hk hr0 hp1 hq

end MinWeightConverse

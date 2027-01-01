/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Noise.NoisyCircuit

/-!
# Postselection: from local to global acceptance, at every level

The threshold for postselected computation of Aliferis, Gottesman and Preskill
(arXiv:quant-ph/0703264, "AGP-PS") bounds the probability that exRecs are bad, conditioned on
acceptance by every error detection, by a sum over sealed clusters (AGP-PS §7, Lemmas 4–6), and
repeats the bound level by level (§8). The repetition uses, for the bad locations of the reduced
circuit, the independence that only the bad `0`-locations have
(`docs/paper-gaps/postselection_c4_counts.tex`, section "The level reduction in the source"). This
file proves the two steps of the repaired argument of that note, which uses independence at level
`0` only.

* **Peeling** (`AdvNoise.sum_accWeight_le`). When the bad locations are independent with
  probability `0 < ε < 1`, as under locally correlated stochastic noise, let every fault path
  `B` of an event `E` have a part `p B ⊆ B` whose removal does not lower the probability of
  acceptance. Then
  `Pr(E ∧ acceptance) ≤ (∑ p, ρ ^ |p|) · Pr(acceptance)`, the sum over the possible parts and
  `ρ = ε / (1 - ε)`. The part is the set of faults of the sealed clusters joined to the bad exRecs;
  that removing it does not lower acceptance is the isolation property of sealed clusters (AGP-PS
  eqs. (10)–(11)), here required of the actual noise, at level `0`.
* **The step between levels** (`PostselectedClusters.IsBounded.of_isCover`). Write `S J` for the
  possible parts of a set `J` of requirements (a bad location, or a bad untruncated one) and say
  that `S` is bounded by `θ` if `∑ p ∈ S J, ρ ^ |p| ≤ ∏ i ∈ J, θ i`. If every part of the next level
  splits into a part of a certificate `C` and a part of further requirements inside a cluster
  interior `K` (`PostselectedClusters.IsCover`), the next level is bounded by any `θ'` with
  `∑ (K, C), (∏ i ∈ C, θ i) · ∏ i ∈ K, (1 + θ i) ≤ ∏ i ∈ J', θ' i`. The left side is the sum over
  clusters of AGP-PS Lemmas 4 and 5 and §10, with `ε` replaced by `θ` and `(1 - ε)⁻¹` by `1 + θ`.

At level one, with the parts of `J` being `J` itself (`PostselectedClusters.isBounded_singleton`),
the two steps give AGP-PS Lemma 4 in the form
`Pr(E | acceptance) ≤ ∑ (K, C), ρ ^ |C| · (1 - ε)^(-|K|)`
(`AdvNoise.sum_accWeight_le_of_isCover`).

**Scope restriction (hypotheses of the repaired argument):** in
`AdvNoise.sum_accWeight_le_of_isCover`, the form of AGP-PS Lemma 4, the
isolation inequality and the decomposition of parts are hypotheses; they are the content of the
gadgets, of the carving of bad clusters and of the noise model (AGP-PS Lemmas 1, 2 and §6). See
`docs/paper-gaps/postselection_c4_counts.tex`.

## Main definitions

* `AdvNoise.accWeight`: the probability of a fault path together with acceptance.
* `PostselectedClusters.IsBounded`, `PostselectedClusters.IsCover`.

## Main statements

* `AdvNoise.sum_accWeight_le`: peeling.
* `PostselectedClusters.IsBounded.of_isCover`: the step between levels.
* `AdvNoise.sum_accWeight_le_of_isCover`: AGP-PS Lemma 4, repaired.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§7–8, eqs. (10)–(14), Lemmas 4–6; D. Gottesman, *Surviving
as a Quantum Computer in a Classical World* (draft of 31 March 2026), L8920–8921, L13863.
-/

open Finset

/-- Under independent noise of rate `ε` the weight of a fault path `B` and that of `B \ q` for
`q ⊆ B` differ by the factor `(ε / (1 - ε)) ^ |q|`, in multiplied form. -/
theorem faultWeight_mul_pow_eq {Loc : Type*} [Fintype Loc] [DecidableEq Loc] (ε : ℝ)
    {B q : Finset Loc} (hq : q ⊆ B) :
    faultWeight (fun _ => ε) B * (1 - ε) ^ q.card =
      ε ^ q.card * faultWeight (fun _ => ε) (B \ q) := by
  have hd : Disjoint Bᶜ q := disjoint_left.mpr fun x hx hxq => (mem_compl.mp hx) (hq hxq)
  have hc : (B \ q)ᶜ = Bᶜ ∪ q := by
    ext x
    simp only [mem_compl, mem_sdiff, mem_union, not_and, not_not]
    exact ⟨fun h => (em (x ∈ B)).elim (fun hb => Or.inr (h hb)) Or.inl,
      fun h hb => h.resolve_left (not_not.mpr hb)⟩
  unfold faultWeight
  rw [hc, prod_union hd, ← prod_sdiff hq]
  simp only [prod_const]
  ring

namespace AdvNoise

variable {Loc Out : Type*} [Fintype Out] [Fintype Loc] [DecidableEq Loc]
  {N : NoisyCircuit Loc Out} {I : Type*} [Fintype I]

/-- The probability under the noise `ν` that the fault path is `Φ` and the outcome lies in
`acc`, the outcomes accepted by every error detection. -/
def accWeight (ν : AdvNoise N I) (acc : Finset Out) (Φ : Finset Loc) : ℝ :=
  ∑ i with ν.path i = Φ, ν.w i * ∑ x ∈ acc, N.out (ν.real i) x

omit [Fintype Loc] in
theorem accWeight_nonneg (ν : AdvNoise N I) (acc : Finset Out) (Φ : Finset Loc) :
    0 ≤ ν.accWeight acc Φ :=
  sum_nonneg fun i _ => mul_nonneg (ν.w_nonneg i)
    (sum_nonneg fun x _ => (N.isProbDist_out (ν.real i)).nonneg x)

/-- Summed over the fault paths, `accWeight` is the probability of acceptance. -/
theorem sum_accWeight (ν : AdvNoise N I) (acc : Finset Out) :
    ∑ Φ, ν.accWeight acc Φ = ∑ x ∈ acc, ν.out x := by
  unfold accWeight out
  rw [sum_fiberwise_of_maps_to (g := ν.path) (fun i _ => mem_univ _)
    fun i => ν.w i * ∑ x ∈ acc, N.out (ν.real i) x]
  simp_rw [mul_sum]
  exact sum_comm

variable {ε : ℝ}

/-- Removing the part `q ⊆ B` of a fault path whose removal does not lower the probability of
acceptance changes the weight of acceptance by at most the factor `(ε / (1 - ε)) ^ |q|`. -/
theorem accWeight_le_pow_mul {ν : AdvNoise N I}
    (hpath : ∀ Φ, ν.pathWeight Φ = faultWeight (fun _ => ε) Φ) (h0 : 0 < ε) (h1 : ε < 1)
    (acc : Finset Out)
    {B q : Finset Loc} (hq : q ⊆ B)
    (hiso : ν.accWeight acc B / ν.pathWeight B ≤
      ν.accWeight acc (B \ q) / ν.pathWeight (B \ q)) :
    ν.accWeight acc B ≤ (ε / (1 - ε)) ^ q.card * ν.accWeight acc (B \ q) := by
  have hpos : ∀ Φ : Finset Loc, 0 < faultWeight (fun _ => ε) Φ := fun Φ =>
    mul_pos (prod_pos fun _ _ => h0) (prod_pos fun _ _ => sub_pos.mpr h1)
  rw [hpath, hpath, div_le_div_iff₀ (hpos B) (hpos _)] at hiso
  have he : faultWeight (fun _ => ε) B =
      (ε / (1 - ε)) ^ q.card * faultWeight (fun _ => ε) (B \ q) := by
    have h1' : (0 : ℝ) < (1 - ε) ^ q.card := pow_pos (sub_pos.mpr h1) _
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff h1'.ne']
    exact faultWeight_mul_pow_eq ε hq
  rw [he] at hiso
  have hp := hpos (B \ q)
  nlinarith [hiso]

/-- **Peeling** (the repaired form of AGP-PS eqs. (10)–(14)). When the bad locations are
independent with probability `0 < ε < 1`, as under locally correlated stochastic noise, let every
fault path `B` of the event `E` have a part `part B ⊆ B` among the parts `P` whose removal does
not lower the probability of acceptance. Then the
probability of `E` together with acceptance is at most `∑ p ∈ P, (ε / (1 - ε)) ^ |p|` times the
probability of acceptance. Only the independence of the bad `0`-locations is used. -/
theorem sum_accWeight_le {ν : AdvNoise N I}
    (hpath : ∀ Φ, ν.pathWeight Φ = faultWeight (fun _ => ε) Φ) (h0 : 0 < ε) (h1 : ε < 1)
    (acc : Finset Out)
    (E P : Finset (Finset Loc)) (part : Finset Loc → Finset Loc)
    (hpart : ∀ B ∈ E, part B ⊆ B ∧ part B ∈ P)
    (hiso : ∀ B ∈ E, ν.accWeight acc B / ν.pathWeight B ≤
      ν.accWeight acc (B \ part B) / ν.pathWeight (B \ part B)) :
    ∑ B ∈ E, ν.accWeight acc B ≤ (∑ p ∈ P, (ε / (1 - ε)) ^ p.card) * ∑ x ∈ acc, ν.out x := by
  have hρ : 0 ≤ ε / (1 - ε) := div_nonneg h0.le (sub_pos.mpr h1).le
  calc ∑ B ∈ E, ν.accWeight acc B
      ≤ ∑ B ∈ E, (ε / (1 - ε)) ^ (part B).card * ν.accWeight acc (B \ part B) :=
        sum_le_sum fun B hB => accWeight_le_pow_mul hpath h0 h1 acc (hpart B hB).1 (hiso B hB)
    _ = ∑ p ∈ P, ∑ B ∈ E with part B = p, (ε / (1 - ε)) ^ p.card * ν.accWeight acc (B \ p) := by
        rw [← sum_fiberwise_of_maps_to (g := part) fun B hB => (hpart B hB).2]
        refine sum_congr rfl fun p _ => sum_congr rfl fun B hB => ?_
        rw [(mem_filter.mp hB).2]
    _ ≤ ∑ p ∈ P, (ε / (1 - ε)) ^ p.card * ∑ x ∈ acc, ν.out x := by
        refine sum_le_sum fun p _ => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ _)
        have hinj : ∀ B ∈ E.filter (part · = p), ∀ B' ∈ E.filter (part · = p),
            B \ p = B' \ p → B = B' := by
          intro B hB B' hB' hBB
          have hs := (hpart B (mem_filter.mp hB).1).1
          have hs' := (hpart B' (mem_filter.mp hB').1).1
          rw [(mem_filter.mp hB).2] at hs
          rw [(mem_filter.mp hB').2] at hs'
          rw [← sdiff_union_of_subset hs, ← sdiff_union_of_subset hs', hBB]
        rw [← sum_image hinj, ← ν.sum_accWeight acc]
        exact sum_le_univ_sum_of_nonneg fun Φ => ν.accWeight_nonneg acc Φ
    _ = (∑ p ∈ P, (ε / (1 - ε)) ^ p.card) * ∑ x ∈ acc, ν.out x := by rw [sum_mul]

end AdvNoise

namespace PostselectedClusters

variable {Loc ι κ : Type*}

/-- **The bound on the parts** of one level: `S J` are the possible parts (sets of faulty
`0`-locations) of a set `J` of requirements, and their weights `ρ ^ |p|` sum to at most the product
of `θ` over `J`. A requirement is a bad location of the level, or a bad untruncated one, and `θ`
its bound (`ε⁽ʲ⁾` or `ε̃⁽ʲ⁾` of AGP-PS eq. (55)). -/
def IsBounded (S : Finset ι → Finset (Finset Loc)) (ρ : ℝ) (θ : ι → ℝ) : Prop :=
  ∀ J, ∑ p ∈ S J, ρ ^ p.card ≤ ∏ i ∈ J, θ i

/-- **The parts of the next level split along clusters**: every possible part of a set `J'` of
requirements of the next level is the disjoint union of a part of a certificate `C` and a part of
a set of further requirements inside `K`, for one of the pairs `(K, C)` of `𝒦 J'`. In AGP-PS the
certificate is a malignant pair or three bad locations in each exRec of `J'` and one bad location
in each error detection by which the cluster grows, and `K` the rest of the cluster's interior
(Lemmas 4 and 5, §10). -/
def IsCover [DecidableEq Loc] (S : Finset ι → Finset (Finset Loc))
    (S' : Finset κ → Finset (Finset Loc)) (𝒦 : Finset κ → Finset (Finset ι × Finset ι)) : Prop :=
  ∀ J', ∀ p ∈ S' J', ∃ KC ∈ 𝒦 J', ∃ p₁ ∈ S KC.2, ∃ X ⊆ KC.1, ∃ p₂ ∈ S X,
    Disjoint p₁ p₂ ∧ p = p₁ ∪ p₂

/-- At level `0` the part of a set of bad locations is the set itself. -/
theorem isBounded_singleton (ρ : ℝ) : IsBounded (fun J : Finset Loc => {J}) ρ fun _ => ρ := by
  intro J
  simp

variable [DecidableEq Loc]

/-- The sum of the weights of the parts of the next level is at most the sum over the clusters
`(K, C)` of `(∏ i ∈ C, θ i) · ∏ i ∈ K, (1 + θ i)`. -/
theorem IsBounded.sum_le_of_isCover {S : Finset ι → Finset (Finset Loc)} {ρ : ℝ} {θ : ι → ℝ}
    (hS : IsBounded S ρ θ) (hρ : 0 ≤ ρ) (hθ : ∀ i, 0 ≤ θ i)
    {S' : Finset κ → Finset (Finset Loc)} {𝒦 : Finset κ → Finset (Finset ι × Finset ι)}
    (hc : IsCover S S' 𝒦) (J' : Finset κ) :
    ∑ p ∈ S' J', ρ ^ p.card ≤
      ∑ KC ∈ 𝒦 J', (∏ i ∈ KC.2, θ i) * ∏ i ∈ KC.1, (1 + θ i) := by
  -- the splittings `p = p₁ ∪ p₂` of the parts of the next level, cluster by cluster
  let T : Finset ι × Finset ι → Finset (Finset Loc × Σ _ : Finset ι, Finset Loc) := fun KC =>
    (S KC.2 ×ˢ KC.1.powerset.sigma S).filter fun q => Disjoint q.1 q.2.2
  have hsub : S' J' ⊆ ((𝒦 J').sigma T).image fun x => x.2.1 ∪ x.2.2.2 := by
    intro p hp
    obtain ⟨KC, hKC, p₁, hp₁, X, hX, p₂, hp₂, hd, rfl⟩ := hc J' p hp
    refine mem_image.mpr ⟨⟨KC, p₁, X, p₂⟩, ?_, rfl⟩
    simp only [T, mem_sigma, mem_filter, mem_product, mem_powerset]
    exact ⟨hKC, ⟨hp₁, hX, hp₂⟩, hd⟩
  have hpow : ∀ p : Finset Loc, 0 ≤ ρ ^ p.card := fun p => pow_nonneg hρ _
  calc ∑ p ∈ S' J', ρ ^ p.card
      ≤ ∑ p ∈ ((𝒦 J').sigma T).image (fun x => x.2.1 ∪ x.2.2.2), ρ ^ p.card :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hpow p
    _ ≤ ∑ x ∈ (𝒦 J').sigma T, ρ ^ (x.2.1 ∪ x.2.2.2).card :=
        sum_image_le_of_nonneg fun p _ => hpow p
    _ = ∑ KC ∈ 𝒦 J', ∑ q ∈ T KC, ρ ^ q.1.card * ρ ^ q.2.2.card := by
        rw [sum_sigma]
        refine sum_congr rfl fun KC _ => sum_congr rfl fun q hq => ?_
        rw [card_union_of_disjoint (mem_filter.mp hq).2, pow_add]
    _ ≤ ∑ KC ∈ 𝒦 J', ∑ q ∈ S KC.2 ×ˢ KC.1.powerset.sigma S, ρ ^ q.1.card * ρ ^ q.2.2.card :=
        sum_le_sum fun KC _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun q _ _ => mul_nonneg (hpow _) (hpow _)
    _ = ∑ KC ∈ 𝒦 J', (∑ p ∈ S KC.2, ρ ^ p.card) *
          ∑ X ∈ KC.1.powerset, ∑ p ∈ S X, ρ ^ p.card := by
        refine sum_congr rfl fun KC _ => ?_
        rw [sum_product, sum_mul]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_sigma, mul_sum]
        exact sum_congr rfl fun X _ => by rw [mul_sum]
    _ ≤ ∑ KC ∈ 𝒦 J', (∏ i ∈ KC.2, θ i) * ∑ X ∈ KC.1.powerset, ∏ i ∈ X, θ i :=
        sum_le_sum fun KC _ => mul_le_mul (hS KC.2) (sum_le_sum fun X _ => hS X)
          (sum_nonneg fun X _ => sum_nonneg fun p _ => hpow p) (prod_nonneg fun i _ => hθ i)
    _ = ∑ KC ∈ 𝒦 J', (∏ i ∈ KC.2, θ i) * ∏ i ∈ KC.1, (1 + θ i) := by
        simp_rw [prod_one_add]

/-- **The step between levels**: if the parts of one level are bounded by `θ`, those of the next
split along clusters, and the sum over clusters is at most `∏ i ∈ J', θ' i`, the parts of the next
level are bounded by `θ'`. -/
theorem IsBounded.of_isCover {S : Finset ι → Finset (Finset Loc)} {ρ : ℝ} {θ : ι → ℝ}
    (hS : IsBounded S ρ θ) (hρ : 0 ≤ ρ) (hθ : ∀ i, 0 ≤ θ i)
    {S' : Finset κ → Finset (Finset Loc)} {𝒦 : Finset κ → Finset (Finset ι × Finset ι)}
    (hc : IsCover S S' 𝒦) {θ' : κ → ℝ}
    (hb : ∀ J', ∑ KC ∈ 𝒦 J', (∏ i ∈ KC.2, θ i) * ∏ i ∈ KC.1, (1 + θ i) ≤ ∏ i ∈ J', θ' i) :
    IsBounded S' ρ θ' := fun J' => (hS.sum_le_of_isCover hρ hθ hc J').trans (hb J')

end PostselectedClusters

namespace AdvNoise

variable {Loc Out κ : Type*} [Fintype Out] [Fintype Loc] [DecidableEq Loc]
  {N : NoisyCircuit Loc Out} {I : Type*} [Fintype I] {ε : ℝ}

/-- **AGP-PS Lemma 4, repaired**: at level one, where the parts of a set of bad locations are the
set itself, the probability that the exRecs of `J'` are bad together with acceptance is at most
`∑ (K, C), ρ ^ |C| · (1 + ρ) ^ |K|` times the probability of acceptance, with `ρ = ε / (1 - ε)` and
`1 + ρ = (1 - ε)⁻¹`: the sum over sealed clusters of AGP-PS eq. (14), with `ε ^ |C|` replaced by
`ρ ^ |C|`. The isolation inequality `hiso` and the decomposition `hc` are hypotheses (see the
module docstring). -/
theorem sum_accWeight_le_of_isCover {ν : AdvNoise N I}
    (hpath : ∀ Φ, ν.pathWeight Φ = faultWeight (fun _ => ε) Φ) (h0 : 0 < ε) (h1 : ε < 1)
    (acc : Finset Out)
    {S' : Finset κ → Finset (Finset Loc)}
    {𝒦 : Finset κ → Finset (Finset Loc × Finset Loc)}
    (hc : PostselectedClusters.IsCover (fun J : Finset Loc => {J}) S' 𝒦) (J' : Finset κ)
    (E : Finset (Finset Loc)) (part : Finset Loc → Finset Loc)
    (hpart : ∀ B ∈ E, part B ⊆ B ∧ part B ∈ S' J')
    (hiso : ∀ B ∈ E, ν.accWeight acc B / ν.pathWeight B ≤
      ν.accWeight acc (B \ part B) / ν.pathWeight (B \ part B)) :
    ∑ B ∈ E, ν.accWeight acc B ≤
      (∑ KC ∈ 𝒦 J', (ε / (1 - ε)) ^ KC.2.card * (1 + ε / (1 - ε)) ^ KC.1.card) *
        ∑ x ∈ acc, ν.out x := by
  have hρ : 0 ≤ ε / (1 - ε) := div_nonneg h0.le (sub_pos.mpr h1).le
  refine (sum_accWeight_le hpath h0 h1 acc E (S' J') part hpart hiso).trans
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => ν.isProbDist_out.nonneg x))
  refine ((PostselectedClusters.isBounded_singleton _).sum_le_of_isCover hρ (fun _ => hρ) hc
    J').trans (le_of_eq (sum_congr rfl fun KC _ => ?_))
  rw [prod_const, prod_const]

end AdvNoise

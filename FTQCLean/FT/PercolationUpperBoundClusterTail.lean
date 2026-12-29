/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PercolationUpperBoundPaths
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential cluster-size tail in subcritical percolated multigraphs

This file formalizes the percolation cluster-size Chernoff / binary-KL tail bound from
Theorem `thm:sim` of `docs/new-results/percolation-upper-bounds.tex`: in a finite multigraph
`G` of maximum degree `D ≥ 2` with independent edge open probabilities `0 ≤ p e ≤ a` satisfying
`(D - 1) * a < 1`, the open cluster `C_Φ(v)` of any vertex `v` satisfies
`Pr[|C_Φ(v)| ≥ s] ≤ C * exp (-θ * s)` for every `0 < θ < (D - 1) * KL(1 / (D - 1) ‖ a)`,
with `C = C(D, a, θ) > 0` independent of the graph size `|V|`.

For `D ≥ 3` and `0 < a`, the proof attains the exact optimal exponent
`θ* = (D - 1) * KL(1 / (D - 1) ‖ a)` via an adaptive breadth-first exploration tree
(`Explore`) of depth `m = D + (D - 1) * (s - 2) ≤ (D - 1) * s` and an exact exponential-moment
martingale bound for `faultWeight`. Taking a union bound over all `N = |V|` vertices yields
`Pr[∃ v, |C_Φ(v)| > s] ≤ ε` for `s = ⌈θ⁻¹ * log (C * N / ε)⌉₊`.

## Main definitions

* `PercolationUpperBound.Explore`: finite adaptive edge-query decision trees.
* `PercolationUpperBound.MultiGraph.openCluster`: the open cluster `C_Φ(v)` of a vertex `v`.
* `PercolationUpperBound.binKL`: binary Kullback–Leibler divergence `KL(q ‖ a)`.
* `PercolationUpperBound.clusterTailConst`: explicit graph-independent prefactor `C(D, a, θ)`.

## Main statements

* `PercolationUpperBound.Explore.sum_faultWeight_mul_pow_hits_le`: exponential-moment bound for
  adaptive edge exploration under independent Bernoulli weights `faultWeight p`.
* `PercolationUpperBound.MultiGraph.prob_card_openCluster_ge_le_sharp`: sharp cluster-size tail
  at exponent `(D - 1) * binKL (1 / (D - 1)) a` for `D ≥ 3`.
* `PercolationUpperBound.MultiGraph.prob_card_openCluster_ge_le`: cluster-size tail for all
  `D ≥ 2`, `0 < a`, `(D - 1) * a < 1`, and `0 < θ < (D - 1) * binKL (1 / (D - 1)) a`.
* `PercolationUpperBound.MultiGraph.prob_exists_openCluster_gt_le`: union bound over all `N`
  vertices giving `Pr[∃ v, |C_Φ(v)| > s] ≤ ε` for `s ≥ θ⁻¹ * log (C * N / ε)`.
-/

open Finset

namespace PercolationUpperBound

/-! ### Part 1: Adaptive edge exploration and exponential-moment bound -/

/-- A finite adaptive edge-query tree of depth budget `n` on edge set `Loc`. -/
inductive Explore (Loc : Type*) : ℕ → Type _
  /-- Stop exploring immediately. -/
  | stop {n : ℕ} : Explore Loc n
  /-- Consume one unit of budget without querying an edge. -/
  | skip {n : ℕ} (next : Explore Loc n) : Explore Loc (n + 1)
  /-- Query whether `e ∈ Φ`, branching to `yes` if `e ∈ Φ` and `no` if `e ∉ Φ`. -/
  | query {n : ℕ} (e : Loc) (yes no : Explore Loc n) : Explore Loc (n + 1)

namespace Explore

variable {Loc : Type*} [DecidableEq Loc]

/-- Number of open edges encountered by the adaptive exploration tree on configuration `Φ`. -/
def hits (Φ : Finset Loc) : {n : ℕ} → Explore Loc n → ℕ
  | _, .stop => 0
  | _, .skip next => hits Φ next
  | _, .query e yes no => if e ∈ Φ then 1 + hits Φ yes else hits Φ no

/-- Every edge queried by the tree is fresh relative to the already-queried set `seen`. -/
def Fresh : Finset Loc → {n : ℕ} → Explore Loc n → Prop
  | _, _, .stop => True
  | seen, _, .skip next => Fresh seen next
  | seen, _, .query e yes no =>
      e ∉ seen ∧ Fresh (insert e seen) yes ∧ Fresh (insert e seen) no

section Prob

variable [Fintype Loc]

/-- Factor of `faultWeight p Φ` excluding the single coordinate `e`. -/
private def baseWeight (p : Loc → ℝ) (e : Loc) (Φ : Finset Loc) : ℝ :=
  (∏ x ∈ Φ.erase e, p x) * (∏ x ∈ Φᶜ.erase e, (1 - p x))

private lemma faultWeight_eq_mul_baseWeight_of_mem (p : Loc → ℝ) {e : Loc} {Φ : Finset Loc}
    (he : e ∈ Φ) :
    faultWeight p Φ = p e * baseWeight p e Φ := by
  have hec : e ∉ Φᶜ := by simp [he]
  simp only [faultWeight, baseWeight]
  rw [← Finset.mul_prod_erase Φ p he, Finset.erase_eq_of_notMem hec]
  ring

private lemma faultWeight_eq_mul_baseWeight_of_notMem (p : Loc → ℝ) {e : Loc} {Φ : Finset Loc}
    (he : e ∉ Φ) :
    faultWeight p Φ = (1 - p e) * baseWeight p e Φ := by
  have hec : e ∈ Φᶜ := by simp [he]
  simp only [faultWeight, baseWeight]
  rw [Finset.erase_eq_of_notMem he, ← Finset.mul_prod_erase Φᶜ (fun x => 1 - p x) hec]
  ring

private lemma baseWeight_insert (p : Loc → ℝ) (e : Loc) (Φ : Finset Loc) :
    baseWeight p e (insert e Φ) = baseWeight p e Φ := by
  have h1 : (insert e Φ).erase e = Φ.erase e := by
    ext x; simp [Finset.mem_erase]
  have h2 : (insert e Φ)ᶜ.erase e = Φᶜ.erase e := by
    ext x; simp [Finset.mem_erase, Finset.mem_compl]
  simp only [baseWeight, h1, h2]

/-- Conditioning `faultWeight p` on one fresh edge `e ∉ seen` multiplies the cylinder sum by
`p e` (open branch) and `1 - p e` (closed branch). -/
private lemma sum_filter_faultWeight_insert (p : Loc → ℝ) {seen val : Finset Loc}
    (hval : val ⊆ seen) {e : Loc} (he : e ∉ seen) :
    (∑ Φ : Finset Loc with Φ ∩ insert e seen = insert e val, faultWeight p Φ =
      p e * ∑ Φ : Finset Loc with Φ ∩ seen = val, faultWeight p Φ) ∧
    (∑ Φ : Finset Loc with Φ ∩ insert e seen = val, faultWeight p Φ =
      (1 - p e) * ∑ Φ : Finset Loc with Φ ∩ seen = val, faultWeight p Φ) := by
  have he_val : e ∉ val := fun h => he (hval h)
  let A : Finset (Finset Loc) := univ.filter fun Φ => Φ ∩ insert e seen = insert e val
  let B : Finset (Finset Loc) := univ.filter fun Φ => Φ ∩ insert e seen = val
  let U : Finset (Finset Loc) := univ.filter fun Φ => Φ ∩ seen = val
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro Φ hA hB
    have h1 := (mem_filter.mp hA).2
    have h2 := (mem_filter.mp hB).2
    have : e ∈ val := by
      rw [← h2, h1]; exact mem_insert_self e val
    exact he_val this
  have hunion : A ∪ B = U := by
    ext Φ
    simp only [A, B, U, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | h)
      · ext x
        simp only [mem_inter]
        constructor
        · rintro ⟨hxΦ, hxseen⟩
          have hx : x ∈ Φ ∩ insert e seen := mem_inter.mpr ⟨hxΦ, mem_insert_of_mem hxseen⟩
          rw [h] at hx
          rcases mem_insert.mp hx with rfl | hxval
          · exact absurd hxseen he
          · exact hxval
        · intro hxval
          have hx : x ∈ insert e val := mem_insert_of_mem hxval
          rw [← h] at hx
          exact ⟨(mem_inter.mp hx).1, hval hxval⟩
      · ext x
        simp only [mem_inter]
        constructor
        · rintro ⟨hxΦ, hxseen⟩
          have hx : x ∈ Φ ∩ insert e seen := mem_inter.mpr ⟨hxΦ, mem_insert_of_mem hxseen⟩
          rwa [h] at hx
        · intro hxval
          have hx : x ∈ val := hxval
          rw [← h] at hx
          exact ⟨(mem_inter.mp hx).1, hval hxval⟩
    · intro h
      by_cases heΦ : e ∈ Φ
      · left
        ext x
        simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨hxΦ, rfl | hxseen⟩
          · exact Or.inl rfl
          · exact Or.inr (h ▸ mem_inter.mpr ⟨hxΦ, hxseen⟩)
        · rintro (rfl | hxval)
          · exact ⟨heΦ, Or.inl rfl⟩
          · rw [← h] at hxval
            exact ⟨(mem_inter.mp hxval).1, Or.inr (mem_inter.mp hxval).2⟩
      · right
        ext x
        simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨hxΦ, rfl | hxseen⟩
          · exact absurd hxΦ heΦ
          · exact h ▸ mem_inter.mpr ⟨hxΦ, hxseen⟩
        · intro hxval
          rw [← h] at hxval
          exact ⟨(mem_inter.mp hxval).1, Or.inr (mem_inter.mp hxval).2⟩
  have hA_mem : ∀ Φ ∈ A, e ∈ Φ := fun Φ hΦ => by
    have h := (mem_filter.mp hΦ).2
    have : e ∈ Φ ∩ insert e seen := by rw [h]; exact mem_insert_self e val
    exact (mem_inter.mp this).1
  have hB_notMem : ∀ Φ ∈ B, e ∉ Φ := fun Φ hΦ heΦ => by
    have h := (mem_filter.mp hΦ).2
    have : e ∈ Φ ∩ insert e seen := mem_inter.mpr ⟨heΦ, mem_insert_self e seen⟩
    rw [h] at this
    exact he_val this
  have hS1 : ∑ Φ ∈ A, faultWeight p Φ = p e * ∑ Φ ∈ A, baseWeight p e Φ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Φ hΦ => faultWeight_eq_mul_baseWeight_of_mem p (hA_mem Φ hΦ)
  have hS0 : ∑ Φ ∈ B, faultWeight p Φ = (1 - p e) * ∑ Φ ∈ B, baseWeight p e Φ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Φ hΦ =>
      faultWeight_eq_mul_baseWeight_of_notMem p (hB_notMem Φ hΦ)
  have hbase_eq : ∑ Φ ∈ A, baseWeight p e Φ = ∑ Φ ∈ B, baseWeight p e Φ := by
    refine (Finset.sum_nbij' (fun Φ => insert e Φ) (fun Φ => Φ.erase e) ?_ ?_ ?_ ?_ ?_).symm
    · intro Φ hΦ
      have hBΦ := (mem_filter.mp hΦ).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hxΦ, hx | hxseen⟩
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl hx
        · exact Or.inr (hBΦ ▸ mem_inter.mpr ⟨hxΦ, mem_insert_of_mem hxseen⟩)
      · rintro (rfl | hxval)
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · rw [← hBΦ] at hxval
          exact ⟨Or.inr (mem_inter.mp hxval).1, mem_insert.mp (mem_inter.mp hxval).2⟩
    · intro Φ hΦ
      have hAΦ := (mem_filter.mp hΦ).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x
      simp only [mem_inter, mem_erase, mem_insert]
      constructor
      · rintro ⟨⟨hne, hxΦ⟩, rfl | hxseen⟩
        · exact absurd rfl hne
        · have hx : x ∈ Φ ∩ insert e seen := mem_inter.mpr ⟨hxΦ, mem_insert_of_mem hxseen⟩
          rw [hAΦ] at hx
          exact (mem_insert.mp hx).resolve_left hne
      · intro hxval
        have hx : x ∈ insert e val := mem_insert_of_mem hxval
        rw [← hAΦ] at hx
        exact ⟨⟨fun h => he_val (h ▸ hxval), (mem_inter.mp hx).1⟩,
          mem_insert.mp (mem_inter.mp hx).2⟩
    · intro Φ hΦ; exact Finset.erase_insert (hB_notMem Φ hΦ)
    · intro Φ hΦ; exact Finset.insert_erase (hA_mem Φ hΦ)
    · intro Φ _; exact (baseWeight_insert p e Φ).symm
  have hU_eq : ∑ Φ ∈ U, faultWeight p Φ = ∑ Φ ∈ B, baseWeight p e Φ := by
    rw [← hunion, Finset.sum_union hdisj, hS1, hS0, hbase_eq]
    ring
  refine ⟨?_, ?_⟩
  · change ∑ Φ ∈ A, faultWeight p Φ = p e * ∑ Φ ∈ U, faultWeight p Φ
    rw [hS1, hbase_eq, hU_eq]
  · change ∑ Φ ∈ B, faultWeight p Φ = (1 - p e) * ∑ Φ ∈ U, faultWeight p Φ
    rw [hS0, hU_eq]

/-- **Exponential-moment bound for adaptive edge exploration**: on any cylinder `Φ ∩ seen = val`,
a fresh exploration tree `T` of depth budget `n` satisfies
`E[r ^ hits(T) · 1_{Φ ∩ seen = val}] ≤ (a r + (1 - a)) ^ n · Pr[Φ ∩ seen = val]`
for every `r ≥ 1` and independent edge probabilities `0 ≤ p e ≤ a ≤ 1`. -/
theorem sum_filter_faultWeight_mul_pow_hits_le
    {p : Loc → ℝ} {a r : ℝ} (hp0 : ∀ e, 0 ≤ p e) (hpa : ∀ e, p e ≤ a)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr : 1 ≤ r) :
    ∀ {n : ℕ} (T : Explore Loc n) {seen val : Finset Loc},
      T.Fresh seen → val ⊆ seen →
      ∑ Φ : Finset Loc with Φ ∩ seen = val, faultWeight p Φ * r ^ (T.hits Φ) ≤
        (a * r + (1 - a)) ^ n * ∑ Φ : Finset Loc with Φ ∩ seen = val, faultWeight p Φ
  | n, .stop, seen, val, _, _ => by
      have hm1 : 1 ≤ a * r + (1 - a) := by nlinarith
      have hpow : 1 ≤ (a * r + (1 - a)) ^ n := one_le_pow₀ hm1
      have hS : 0 ≤ ∑ Φ : Finset Loc with Φ ∩ seen = val, faultWeight p Φ :=
        Finset.sum_nonneg fun Φ _ =>
          faultWeight_nonneg hp0 (fun e => (hpa e).trans ha1) Φ
      simp only [hits, pow_zero, mul_one]
      nlinarith
  | n + 1, .skip next, seen, val, hF, hval => by
      have hm1 : 1 ≤ a * r + (1 - a) := by nlinarith
      have hS : 0 ≤ ∑ Φ : Finset Loc with Φ ∩ seen = val, faultWeight p Φ :=
        Finset.sum_nonneg fun Φ _ =>
          faultWeight_nonneg hp0 (fun e => (hpa e).trans ha1) Φ
      have ih := sum_filter_faultWeight_mul_pow_hits_le hp0 hpa ha0 ha1 hr next hF hval
      have hstep : (a * r + (1 - a)) ^ n ≤ (a * r + (1 - a)) ^ (n + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ a * r + (1 - a)) n]
      simpa only [hits] using ih.trans (mul_le_mul_of_nonneg_right hstep hS)
  | n + 1, .query e yes no, seen, val, ⟨he_not, hF_yes, hF_no⟩, hval => by
      have he_val : e ∉ val := fun h => he_not (hval h)
      let A : Finset (Finset Loc) := univ.filter fun Φ => Φ ∩ insert e seen = insert e val
      let B : Finset (Finset Loc) := univ.filter fun Φ => Φ ∩ insert e seen = val
      let U : Finset (Finset Loc) := univ.filter fun Φ => Φ ∩ seen = val
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro Φ hA hB
        have h1 := (mem_filter.mp hA).2
        have h2 := (mem_filter.mp hB).2
        exact he_val (h2 ▸ h1 ▸ mem_insert_self e val)
      have hunion : A ∪ B = U := by
        ext Φ
        simp only [A, B, U, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro (h | h)
          · ext x; simp only [mem_inter]
            constructor
            · rintro ⟨hxΦ, hxseen⟩
              have hx : x ∈ Φ ∩ insert e seen := mem_inter.mpr ⟨hxΦ, mem_insert_of_mem hxseen⟩
              rw [h] at hx
              rcases mem_insert.mp hx with rfl | hxval
              · exact absurd hxseen he_not
              · exact hxval
            · intro hxval
              have hx : x ∈ insert e val := mem_insert_of_mem hxval
              rw [← h] at hx
              exact ⟨(mem_inter.mp hx).1, hval hxval⟩
          · ext x; simp only [mem_inter]
            constructor
            · rintro ⟨hxΦ, hxseen⟩
              have hx : x ∈ Φ ∩ insert e seen := mem_inter.mpr ⟨hxΦ, mem_insert_of_mem hxseen⟩
              rwa [h] at hx
            · intro hxval
              have hx : x ∈ val := hxval
              rw [← h] at hx
              exact ⟨(mem_inter.mp hx).1, hval hxval⟩
        · intro h
          by_cases heΦ : e ∈ Φ
          · left
            ext x; simp only [mem_inter, mem_insert]
            constructor
            · rintro ⟨hxΦ, rfl | hxseen⟩
              · exact Or.inl rfl
              · exact Or.inr (h ▸ mem_inter.mpr ⟨hxΦ, hxseen⟩)
            · rintro (rfl | hxval)
              · exact ⟨heΦ, Or.inl rfl⟩
              · rw [← h] at hxval
                exact ⟨(mem_inter.mp hxval).1, Or.inr (mem_inter.mp hxval).2⟩
          · right
            ext x; simp only [mem_inter, mem_insert]
            constructor
            · rintro ⟨hxΦ, rfl | hxseen⟩
              · exact absurd hxΦ heΦ
              · exact h ▸ mem_inter.mpr ⟨hxΦ, hxseen⟩
            · intro hxval
              rw [← h] at hxval
              exact ⟨(mem_inter.mp hxval).1, Or.inr (mem_inter.mp hxval).2⟩
      have hA_eq : ∑ Φ ∈ A, faultWeight p Φ * r ^ ((Explore.query e yes no).hits Φ) =
          r * ∑ Φ ∈ A, faultWeight p Φ * r ^ (yes.hits Φ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Φ hΦ => ?_
        have h1 := (mem_filter.mp hΦ).2
        have heΦ : e ∈ Φ := (mem_inter.mp (h1 ▸ mem_insert_self e val)).1
        simp only [hits, heΦ, ↓reduceIte, pow_add, pow_one]
        ring
      have hB_eq : ∑ Φ ∈ B, faultWeight p Φ * r ^ ((Explore.query e yes no).hits Φ) =
          ∑ Φ ∈ B, faultWeight p Φ * r ^ (no.hits Φ) := by
        refine Finset.sum_congr rfl fun Φ hΦ => ?_
        have h1 := (mem_filter.mp hΦ).2
        have heΦ : e ∉ Φ := fun h =>
          he_val (h1 ▸ mem_inter.mpr ⟨h, mem_insert_self e seen⟩)
        simp only [hits, heΦ, ↓reduceIte]
      have ih_yes := sum_filter_faultWeight_mul_pow_hits_le hp0 hpa ha0 ha1 hr yes hF_yes
        (Finset.insert_subset_insert e hval)
      have ih_no := sum_filter_faultWeight_mul_pow_hits_le hp0 hpa ha0 ha1 hr no hF_no
        (hval.trans (Finset.subset_insert e seen))
      obtain ⟨hS1, hS0⟩ := sum_filter_faultWeight_insert p hval he_not
      have hS_nn : 0 ≤ ∑ Φ ∈ U, faultWeight p Φ :=
        Finset.sum_nonneg fun Φ _ =>
          faultWeight_nonneg hp0 (fun x => (hpa x).trans ha1) Φ
      have hM_nn : 0 ≤ (a * r + (1 - a)) ^ n := pow_nonneg (by nlinarith) n
      have hpe_le : p e * r + (1 - p e) ≤ a * r + (1 - a) := by
        have := hpa e; nlinarith
      calc ∑ Φ ∈ U, faultWeight p Φ * r ^ ((Explore.query e yes no).hits Φ)
          = (∑ Φ ∈ A, faultWeight p Φ * r ^ ((Explore.query e yes no).hits Φ)) +
              ∑ Φ ∈ B, faultWeight p Φ * r ^ ((Explore.query e yes no).hits Φ) := by
            rw [← hunion, Finset.sum_union hdisj]
        _ = r * (∑ Φ ∈ A, faultWeight p Φ * r ^ (yes.hits Φ)) +
              ∑ Φ ∈ B, faultWeight p Φ * r ^ (no.hits Φ) := by rw [hA_eq, hB_eq]
        _ ≤ r * ((a * r + (1 - a)) ^ n * ∑ Φ ∈ A, faultWeight p Φ) +
              (a * r + (1 - a)) ^ n * ∑ Φ ∈ B, faultWeight p Φ := by
            gcongr
        _ = (p e * r + (1 - p e)) * ((a * r + (1 - a)) ^ n * ∑ Φ ∈ U, faultWeight p Φ) := by
            change r * ((a * r + (1 - a)) ^ n * ∑ Φ : Finset Loc with
              Φ ∩ insert e seen = insert e val, faultWeight p Φ) +
              (a * r + (1 - a)) ^ n * ∑ Φ : Finset Loc with
              Φ ∩ insert e seen = val, faultWeight p Φ = _
            rw [hS1, hS0]; ring
        _ ≤ (a * r + (1 - a)) * ((a * r + (1 - a)) ^ n * ∑ Φ ∈ U, faultWeight p Φ) :=
            mul_le_mul_of_nonneg_right hpe_le (mul_nonneg hM_nn hS_nn)
        _ = (a * r + (1 - a)) ^ (n + 1) * ∑ Φ ∈ U, faultWeight p Φ := by
            rw [pow_succ]; ring

/-- Unconditional exponential-moment bound for any fresh adaptive exploration tree `T` starting
from `seen = ∅`. -/
theorem sum_faultWeight_mul_pow_hits_le {n : ℕ} (T : Explore Loc n) (hF : T.Fresh ∅)
    {p : Loc → ℝ} {a r : ℝ} (hp0 : ∀ e, 0 ≤ p e) (hpa : ∀ e, p e ≤ a)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr : 1 ≤ r) :
    ∑ Φ : Finset Loc, faultWeight p Φ * r ^ (T.hits Φ) ≤ (a * r + (1 - a)) ^ n := by
  have h := T.sum_filter_faultWeight_mul_pow_hits_le hp0 hpa ha0 ha1 hr hF (Finset.Subset.refl ∅)
  have hfilt : (univ.filter fun Φ : Finset Loc => Φ ∩ ∅ = ∅) = univ := by
    ext Φ; simp
  change (∑ Φ ∈ univ.filter fun Φ : Finset Loc => Φ ∩ ∅ = ∅,
      faultWeight p Φ * r ^ (T.hits Φ)) ≤
    (a * r + (1 - a)) ^ n * ∑ Φ ∈ univ.filter fun Φ : Finset Loc => Φ ∩ ∅ = ∅,
      faultWeight p Φ at h
  rw [hfilt, sum_faultWeight, mul_one] at h
  exact h

/-- Chernoff / Markov upper tail for the number of hits of any fresh adaptive exploration tree. -/
theorem prob_hits_ge_le {n : ℕ} (T : Explore Loc n) (hF : T.Fresh ∅) (k : ℕ)
    {p : Loc → ℝ} {a r : ℝ} (hp0 : ∀ e, 0 ≤ p e) (hpa : ∀ e, p e ≤ a)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr : 1 ≤ r) :
    ∑ Φ : Finset Loc with k ≤ T.hits Φ, faultWeight p Φ ≤
      (a * r + (1 - a)) ^ n / r ^ k := by
  have hrpos : 0 < r ^ k := pow_pos (by linarith) k
  rw [le_div_iff₀ hrpos]
  calc (∑ Φ : Finset Loc with k ≤ T.hits Φ, faultWeight p Φ) * r ^ k
      = ∑ Φ : Finset Loc with k ≤ T.hits Φ, faultWeight p Φ * r ^ k := Finset.sum_mul _ _ _
    _ ≤ ∑ Φ : Finset Loc with k ≤ T.hits Φ, faultWeight p Φ * r ^ (T.hits Φ) := by
        refine Finset.sum_le_sum fun Φ hΦ => ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr (mem_filter.mp hΦ).2)
          (faultWeight_nonneg hp0 (fun e => (hpa e).trans ha1) Φ)
    _ ≤ ∑ Φ : Finset Loc, faultWeight p Φ * r ^ (T.hits Φ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun Φ _ _ =>
          mul_nonneg (faultWeight_nonneg hp0 (fun e => (hpa e).trans ha1) Φ)
            (pow_nonneg (by linarith) _)
    _ ≤ (a * r + (1 - a)) ^ n := T.sum_faultWeight_mul_pow_hits_le hF hp0 hpa ha0 ha1 hr

end Prob

end Explore

/-! ### Part 2: Open clusters and deterministic BFS exploration tree -/

namespace MultiGraph

variable {V Loc : Type*} [DecidableEq V] (G : MultiGraph V Loc)

/-- Reachability from `u` to `w` along edges in `Φ`. -/
def OpenReachable (Φ : Finset Loc) (u w : V) : Prop :=
  ∃ l, G.Valid u l ∧ (∀ e ∈ l, e ∈ Φ) ∧ G.endpoint u l = w

/-- The open cluster `C_Φ(v)` of vertex `v` in `G` under open edge set `Φ`. -/
noncomputable def openCluster [Fintype V] (v : V) (Φ : Finset Loc) : Finset V := by
  classical
  exact univ.filter fun w => G.OpenReachable Φ v w

theorem mem_openCluster [Fintype V] {v w : V} {Φ : Finset Loc} :
    w ∈ G.openCluster v Φ ↔ G.OpenReachable Φ v w := by
  classical
  simp [openCluster]

theorem self_mem_openCluster [Fintype V] (v : V) (Φ : Finset Loc) : v ∈ G.openCluster v Φ :=
  G.mem_openCluster.mpr ⟨[], trivial, by simp, rfl⟩

/-- Any vertex set containing `v` and closed under open edges contains the whole open cluster
`C_Φ(v)`. -/
theorem openCluster_subset_of_closed [Fintype V] {v : V} {Φ : Finset Loc} {S : Finset V}
    (hv : v ∈ S) (hclosed : ∀ x ∈ S, ∀ e ∈ Φ, G.Inc e x → G.other x e ∈ S) :
    G.openCluster v Φ ⊆ S := by
  intro w hw
  obtain ⟨l, hval, hΦ, rfl⟩ := G.mem_openCluster.mp hw
  have aux : ∀ (u : V) (l : List Loc), u ∈ S → G.Valid u l → (∀ e ∈ l, e ∈ Φ) →
      G.endpoint u l ∈ S := by
    intro u l
    induction l generalizing u with
    | nil => intro hu _ _; exact hu
    | cons e rest ih =>
      intro hu ⟨heInc, hrest⟩ heΦ
      exact ih (G.other u e)
        (hclosed u hu e (heΦ e List.mem_cons_self) heInc)
        hrest (fun f hf => heΦ f (List.mem_cons_of_mem e hf))
  exact aux v l hv hval hΦ

section BFS

variable [DecidableEq Loc]

/-- Query a list of edges incident to `u`, spending `budget` units of exploration depth and
continuing with `cont` on the updated `(visited, seen)` sets. -/
def queryList (u : V) {rem : ℕ} :
    (budget : ℕ) → List Loc → (Finset V → Finset Loc → Explore Loc rem) →
    Finset V → Finset Loc → Explore Loc (rem + budget)
  | 0, _, cont, visited, seen => cont visited seen
  | b + 1, [], cont, visited, seen =>
      Explore.skip (queryList u b [] cont visited seen)
  | b + 1, e :: es, cont, visited, seen =>
      Explore.query e
        (queryList u b es cont (insert (G.other u e) visited) (insert e seen))
        (queryList u b es cont visited (insert e seen))

private lemma queryList_fresh (u : V) {rem : ℕ} :
    ∀ (budget : ℕ) (L : List Loc) (cont : Finset V → Finset Loc → Explore Loc rem)
      (visited : Finset V) (seen : Finset Loc),
      L.Nodup → (∀ e ∈ L, e ∉ seen) →
      (∀ vis' seen', (cont vis' seen').Fresh seen') →
      (G.queryList u budget L cont visited seen).Fresh seen
  | 0, _, _, _, _, _, _, hcont => hcont _ _
  | b + 1, [], cont, visited, seen, _, _, hcont =>
      queryList_fresh u b [] cont visited seen List.nodup_nil (by simp) hcont
  | b + 1, e :: es, cont, visited, seen, hnd, hdisj, hcont => by
      obtain ⟨he_es, hnd'⟩ := List.nodup_cons.mp hnd
      have he_seen : e ∉ seen := hdisj e List.mem_cons_self
      have hdisj' : ∀ f ∈ es, f ∉ insert e seen := fun f hf hf' => by
        rcases mem_insert.mp hf' with rfl | hfseen
        · exact he_es hf
        · exact hdisj f (List.mem_cons_of_mem e hf) hfseen
      exact ⟨he_seen,
        queryList_fresh u b es cont (insert (G.other u e) visited) (insert e seen)
          hnd' hdisj' hcont,
        queryList_fresh u b es cont visited (insert e seen)
          hnd' hdisj' hcont⟩

variable [Fintype Loc]

/-- Invariant maintained by deterministic cluster exploration from `v` on configuration `Φ`. -/
private structure ExploreInv (v : V) (Φ : Finset Loc)
    (visited done : Finset V) (seen : Finset Loc) (h : ℕ) : Prop where
  v_mem : v ∈ visited
  done_sub : done ⊆ visited
  parent_edge : ∀ u ∈ visited, u ≠ v → ∃ e ∈ seen, e ∈ Φ ∧ G.Inc e u
  open_seen_closed : ∀ e ∈ seen, e ∈ Φ → G.src e ∈ visited ∧ G.dst e ∈ visited
  done_explored : ∀ w ∈ done, G.incSet w ⊆ seen
  card_le : visited.card ≤ 1 + h

private lemma queryList_preserves_inv {v : V} {Φ : Finset Loc} {u : V} {rem : ℕ}
    {done : Finset V} :
    ∀ (budget : ℕ) (L : List Loc) (cont : Finset V → Finset Loc → Explore Loc rem)
      (visited : Finset V) (seen : Finset Loc) (h : ℕ),
      u ∈ visited →
      (∀ e ∈ L, G.Inc e u) →
      L.length ≤ budget →
      G.ExploreInv v Φ visited done seen h →
      ∃ visited' seen' h_add,
        visited ⊆ visited' ∧
        seen ⊆ seen' ∧
        (∀ e ∈ L, e ∈ seen') ∧
        G.ExploreInv v Φ visited' done seen' (h + h_add) ∧
        (G.queryList u budget L cont visited seen).hits Φ =
          h_add + (cont visited' seen').hits Φ
  | 0, [], cont, visited, seen, h, _, _, _, hinv =>
      ⟨visited, seen, 0, Finset.Subset.refl _, Finset.Subset.refl _, by simp, hinv, by
        simp [queryList]⟩
  | 0, _ :: _, _, _, _, _, _, _, hlen, _ => by simp at hlen
  | b + 1, [], cont, visited, seen, h, hu, _, _, hinv => by
      obtain ⟨vis', seen', h_add, hvis, hseen, _, hinv', hhits⟩ :=
        queryList_preserves_inv b [] cont visited seen h hu (by simp) (by simp) hinv
      exact ⟨vis', seen', h_add, hvis, hseen, by simp, hinv', by
        simpa [queryList, Explore.hits] using hhits⟩
  | b + 1, e :: es, cont, visited, seen, h, hu, hinc, hlen, hinv => by
      have heInc : G.Inc e u := hinc e List.mem_cons_self
      have hesInc : ∀ f ∈ es, G.Inc f u := fun f hf => hinc f (List.mem_cons_of_mem e hf)
      have hesLen : es.length ≤ b := by simp at hlen; omega
      by_cases heΦ : e ∈ Φ
      · have hinv1 : G.ExploreInv v Φ (insert (G.other u e) visited) done (insert e seen)
            (h + 1) :=
          { v_mem := mem_insert_of_mem hinv.v_mem
            done_sub := hinv.done_sub.trans (Finset.subset_insert _ _)
            parent_edge := fun w hw hwv => by
              rcases mem_insert.mp hw with rfl | hw'
              · exact ⟨e, mem_insert_self e seen, heΦ, G.inc_other u e⟩
              · obtain ⟨f, hfseen, hfΦ, hfInc⟩ := hinv.parent_edge w hw' hwv
                exact ⟨f, mem_insert_of_mem hfseen, hfΦ, hfInc⟩
            open_seen_closed := fun f hf hfΦ => by
              rcases mem_insert.mp hf with hfe | hf'
              · subst hfe
                unfold Inc at heInc
                unfold other
                rcases heInc with hs | hd
                · simp only [hs, ↓reduceIte]
                  exact ⟨mem_insert_of_mem hu, mem_insert_self _ _⟩
                · by_cases hs : G.src f = u
                  · simp only [hs, ↓reduceIte]
                    exact ⟨mem_insert_of_mem hu, mem_insert_self _ _⟩
                  · simp only [hs, ↓reduceIte, hd]
                    exact ⟨mem_insert_self _ _, mem_insert_of_mem hu⟩
              · obtain ⟨hs, hd⟩ := hinv.open_seen_closed f hf' hfΦ
                exact ⟨mem_insert_of_mem hs, mem_insert_of_mem hd⟩
            done_explored := fun w hw => (hinv.done_explored w hw).trans (Finset.subset_insert _ _)
            card_le := by
              have := Finset.card_insert_le (G.other u e) visited
              have := hinv.card_le
              omega }
        obtain ⟨vis', seen', h_add, hvis, hseen, hes_seen, hinv', hhits⟩ :=
          queryList_preserves_inv b es cont (insert (G.other u e) visited) (insert e seen)
            (h + 1) (mem_insert_of_mem hu) hesInc hesLen hinv1
        refine ⟨vis', seen', 1 + h_add,
          (Finset.subset_insert _ _).trans hvis,
          (Finset.subset_insert _ _).trans hseen, ?_, ?_, ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact hseen (mem_insert_self f seen)
          · exact hes_seen f hf'
        · simpa [Nat.add_assoc] using hinv'
        · simp only [queryList, Explore.hits, heΦ, ↓reduceIte, hhits]
          omega
      · have hinv1 : G.ExploreInv v Φ visited done (insert e seen) h :=
          { v_mem := hinv.v_mem
            done_sub := hinv.done_sub
            parent_edge := fun w hw hwv => by
              obtain ⟨f, hfseen, hfΦ, hfInc⟩ := hinv.parent_edge w hw hwv
              exact ⟨f, mem_insert_of_mem hfseen, hfΦ, hfInc⟩
            open_seen_closed := fun f hf hfΦ => by
              rcases mem_insert.mp hf with rfl | hf'
              · exact absurd hfΦ heΦ
              · exact hinv.open_seen_closed f hf' hfΦ
            done_explored := fun w hw => (hinv.done_explored w hw).trans (Finset.subset_insert _ _)
            card_le := hinv.card_le }
        obtain ⟨vis', seen', h_add, hvis, hseen, hes_seen, hinv', hhits⟩ :=
          queryList_preserves_inv b es cont visited (insert e seen) h hu hesInc hesLen hinv1
        refine ⟨vis', seen', h_add, hvis, (Finset.subset_insert _ _).trans hseen, ?_, hinv', ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact hseen (mem_insert_self f seen)
          · exact hes_seen f hf'
        · simp only [queryList, Explore.hits, heΦ, ↓reduceIte, hhits]

/-- Deterministic continuation exploring up to `remVerts` additional vertices (each with at most
`D - 1` fresh incident edges). -/
noncomputable def exploreRest (D : ℕ) :
    (remVerts : ℕ) → Finset V → Finset V → Finset Loc → Explore Loc ((D - 1) * remVerts)
  | 0, _, _, _ => Explore.stop
  | remVerts + 1, visited, done, seen =>
      if hne : (visited \ done).Nonempty then
        let u := hne.choose
        G.queryList u (D - 1) (G.incSet u \ seen).toList
          (fun vis' seen' => exploreRest D remVerts vis' (insert u done) seen')
          visited seen
      else
        Explore.stop

private lemma exploreRest_fresh (D : ℕ) :
    ∀ (remVerts : ℕ) (visited done : Finset V) (seen : Finset Loc),
      (G.exploreRest D remVerts visited done seen).Fresh seen
  | 0, _, _, _ => trivial
  | remVerts + 1, visited, done, seen => by
      simp only [exploreRest]
      split_ifs with hne
      · refine G.queryList_fresh _ (D - 1) _ _ _ _ (Finset.nodup_toList _) (fun e he => ?_)
          (fun vis' seen' => exploreRest_fresh D remVerts vis' _ seen')
        exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp he)).2
      · trivial

private lemma exploreRest_hits_ge [Fintype V] {D : ℕ} (hdeg : ∀ u, (G.incSet u).card ≤ D)
    {v : V} {Φ : Finset Loc} :
    ∀ (remVerts : ℕ) (visited done : Finset V) (seen : Finset Loc) (h : ℕ),
      v ∈ done →
      G.ExploreInv v Φ visited done seen h →
      done.card + remVerts < (G.openCluster v Φ).card →
      done.card + remVerts ≤ h + (G.exploreRest D remVerts visited done seen).hits Φ
  | 0, visited, done, seen, h, _, hinv, hlt => by
      have hne : (visited \ done).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hEq : visited = done := Finset.Subset.antisymm hemp hinv.done_sub
        have hsub : G.openCluster v Φ ⊆ done := by
          rw [← hEq]
          refine G.openCluster_subset_of_closed hinv.v_mem fun x hx e heΦ heInc => ?_
          have heseen : e ∈ seen := hinv.done_explored x (hEq ▸ hx) (G.mem_incSet.mpr heInc)
          obtain ⟨hs, hd⟩ := hinv.open_seen_closed e heseen heΦ
          unfold other
          split_ifs <;> assumption
        have := Finset.card_le_card hsub
        omega
      obtain ⟨w, hw⟩ := hne
      have hw_vis : w ∈ visited := (mem_sdiff.mp hw).1
      have hw_done : w ∉ done := (mem_sdiff.mp hw).2
      have hcard_gt : done.card + 1 ≤ visited.card := by
        have hsub : insert w done ⊆ visited := Finset.insert_subset hw_vis hinv.done_sub
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hw_done] at this
        exact this
      have := hinv.card_le
      simp only [exploreRest, Explore.hits, Nat.add_zero]
      omega
  | remVerts + 1, visited, done, seen, h, hv_done, hinv, hlt => by
      have hne : (visited \ done).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hEq : visited = done := Finset.Subset.antisymm hemp hinv.done_sub
        have hsub : G.openCluster v Φ ⊆ done := by
          rw [← hEq]
          refine G.openCluster_subset_of_closed hinv.v_mem fun x hx e heΦ heInc => ?_
          have heseen : e ∈ seen := hinv.done_explored x (hEq ▸ hx) (G.mem_incSet.mpr heInc)
          obtain ⟨hs, hd⟩ := hinv.open_seen_closed e heseen heΦ
          unfold other
          split_ifs <;> assumption
        have := Finset.card_le_card hsub
        omega
      set u := hne.choose
      have hu_sdiff : u ∈ visited \ done := hne.choose_spec
      have hu_vis : u ∈ visited := (mem_sdiff.mp hu_sdiff).1
      have hu_done : u ∉ done := (mem_sdiff.mp hu_sdiff).2
      have hu_nev : u ≠ v := fun hEq => hu_done (hEq ▸ hv_done)
      obtain ⟨e₀, he₀_seen, _, he₀_inc⟩ := hinv.parent_edge u hu_vis hu_nev
      have hL_len : (G.incSet u \ seen).toList.length ≤ D - 1 := by
        rw [Finset.length_toList]
        have hsub : G.incSet u \ seen ⊆ (G.incSet u).erase e₀ := by
          intro e he
          obtain ⟨he_inc, he_not⟩ := mem_sdiff.mp he
          exact mem_erase.mpr ⟨fun hEq => he_not (hEq ▸ he₀_seen), he_inc⟩
        have hcard1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (G.mem_incSet.mpr he₀_inc)] at hcard1
        exact hcard1.trans (Nat.sub_le_sub_right (hdeg u) 1)
      obtain ⟨vis', seen', h_add, hvis, hseen, hL_seen, hinv', hhits⟩ :=
        G.queryList_preserves_inv (D - 1) (G.incSet u \ seen).toList
          (fun vis' seen' => G.exploreRest D remVerts vis' (insert u done) seen')
          visited seen h hu_vis
          (fun e he => G.mem_incSet.mp (mem_sdiff.mp (Finset.mem_toList.mp he)).1)
          hL_len hinv
      have hinv'' : G.ExploreInv v Φ vis' (insert u done) seen' (h + h_add) :=
        { v_mem := hinv'.v_mem
          done_sub := Finset.insert_subset (hvis hu_vis) hinv'.done_sub
          parent_edge := hinv'.parent_edge
          open_seen_closed := hinv'.open_seen_closed
          done_explored := fun w hw => by
            rcases mem_insert.mp hw with rfl | hw'
            · intro e he
              by_cases heseen : e ∈ seen
              · exact hseen heseen
              · exact hL_seen e (Finset.mem_toList.mpr (mem_sdiff.mpr ⟨he, heseen⟩))
            · exact hinv'.done_explored w hw'
          card_le := hinv'.card_le }
      have hlt' : (insert u done).card + remVerts < (G.openCluster v Φ).card := by
        rw [Finset.card_insert_of_notMem hu_done]; omega
      have ih := exploreRest_hits_ge hdeg remVerts vis' (insert u done) seen' (h + h_add)
        (mem_insert_of_mem hv_done) hinv'' hlt'
      rw [Finset.card_insert_of_notMem hu_done] at ih
      simp only [exploreRest, hne, ↓reduceDIte]
      rw [hhits]
      omega

/-- Deterministic BFS/vertex-discovery exploration tree starting at `v` for cluster size threshold
`s` (`s ≥ 2`), with total query budget `(D - 1) * (s - 2) + D`. -/
noncomputable def bfsExplore (D s : ℕ) (v : V) : Explore Loc ((D - 1) * (s - 2) + D) :=
  G.queryList v D (G.incSet v).toList
    (fun vis' seen' => G.exploreRest D (s - 2) vis' {v} seen')
    {v} ∅

theorem bfsExplore_fresh (D s : ℕ) (v : V) : (G.bfsExplore D s v).Fresh ∅ :=
  G.queryList_fresh v D _ _ {v} ∅ (Finset.nodup_toList _) (by simp)
    (fun vis' seen' => G.exploreRest_fresh D (s - 2) vis' {v} seen')

/-- If the open cluster `C_Φ(v)` has at least `s ≥ 2` vertices, then `bfsExplore G D s v`
encounters at least `s - 1` open edges. -/
theorem sub_one_le_hits_bfsExplore [Fintype V] {D : ℕ} (hdeg : ∀ u, (G.incSet u).card ≤ D)
    {v : V} {Φ : Finset Loc} {s : ℕ} (hs : 2 ≤ s) (hcard : s ≤ (G.openCluster v Φ).card) :
    s - 1 ≤ (G.bfsExplore D s v).hits Φ := by
  have hinv0 : G.ExploreInv v Φ {v} ∅ ∅ 0 :=
    { v_mem := mem_singleton_self v
      done_sub := Finset.empty_subset _
      parent_edge := fun u hu huv => absurd (mem_singleton.mp hu) huv
      open_seen_closed := by simp
      done_explored := by simp
      card_le := by simp }
  obtain ⟨vis', seen', h₀, hvis, _, hL_seen, hinv1, hhits⟩ :=
    G.queryList_preserves_inv D (G.incSet v).toList
      (fun vis' seen' => G.exploreRest D (s - 2) vis' {v} seen')
      {v} ∅ 0 (mem_singleton_self v)
      (fun e he => G.mem_incSet.mp (Finset.mem_toList.mp he))
      (by rw [Finset.length_toList]; exact hdeg v) hinv0
  have hinv2 : G.ExploreInv v Φ vis' {v} seen' h₀ :=
    { v_mem := hinv1.v_mem
      done_sub := Finset.singleton_subset_iff.mpr hinv1.v_mem
      parent_edge := hinv1.parent_edge
      open_seen_closed := hinv1.open_seen_closed
      done_explored := fun w hw => by
        rw [mem_singleton.mp hw]
        exact fun e he => hL_seen e (Finset.mem_toList.mpr he)
      card_le := by simpa using hinv1.card_le }
  have hlt : ({v} : Finset V).card + (s - 2) < (G.openCluster v Φ).card := by
    simp only [card_singleton]; omega
  have hge := G.exploreRest_hits_ge hdeg (s - 2) vis' {v} seen' h₀
    (mem_singleton_self v) hinv2 hlt
  simp only [card_singleton] at hge
  rw [bfsExplore, hhits]
  omega

end BFS

end MultiGraph

/-! ### Part 3: Binary relative entropy and cluster-size exponential tail -/

/-- Binary Kullback–Leibler divergence `KL(q ‖ a) = q log(q/a) + (1 - q) log((1 - q)/(1 - a))`,
with Lean's convention `0 * Real.log 0 = 0` giving `binKL 1 a = Real.log (1 / a)`. -/
noncomputable def binKL (q a : ℝ) : ℝ :=
  q * Real.log (q / a) + (1 - q) * Real.log ((1 - q) / (1 - a))

theorem binKL_one (a : ℝ) : binKL 1 a = Real.log (1 / a) := by
  simp [binKL]

/-- For `0 < a < q ≤ 1`, the binary KL divergence `KL(q ‖ a)` is strictly positive. -/
theorem binKL_pos {q a : ℝ} (ha0 : 0 < a) (haq : a < q) (hq1 : q ≤ 1) :
    0 < binKL q a := by
  by_cases hq : q = 1
  · subst hq
    rw [binKL_one]
    exact Real.log_pos (by rw [one_lt_div ha0]; exact haq)
  · have hq_lt1 : q < 1 := lt_of_le_of_ne hq1 hq
    have h1q_pos : 0 < 1 - q := by linarith
    have h1a_pos : 0 < 1 - a := by linarith
    have hq_pos : 0 < q := ha0.trans haq
    have h1 : Real.log (a / q) < a / q - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos ha0 hq_pos) (by
        intro hEq; rw [div_eq_one_iff_eq hq_pos.ne'] at hEq; linarith)
    have h2 : Real.log ((1 - a) / (1 - q)) ≤ (1 - a) / (1 - q) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h1a_pos h1q_pos)
    have hneg : -binKL q a = q * Real.log (a / q) + (1 - q) * Real.log ((1 - a) / (1 - q)) := by
      simp only [binKL]
      rw [Real.log_div hq_pos.ne' ha0.ne', Real.log_div ha0.ne' hq_pos.ne',
        Real.log_div h1q_pos.ne' h1a_pos.ne', Real.log_div h1a_pos.ne' h1q_pos.ne']
      ring
    have hlt : q * Real.log (a / q) + (1 - q) * Real.log ((1 - a) / (1 - q)) <
        q * (a / q - 1) + (1 - q) * ((1 - a) / (1 - q) - 1) := by
      have hm1 : q * Real.log (a / q) < q * (a / q - 1) :=
        mul_lt_mul_of_pos_left h1 hq_pos
      have hm2 : (1 - q) * Real.log ((1 - a) / (1 - q)) ≤
          (1 - q) * ((1 - a) / (1 - q) - 1) :=
        mul_le_mul_of_nonneg_left h2 h1q_pos.le
      linarith
    have hzero : q * (a / q - 1) + (1 - q) * ((1 - a) / (1 - q) - 1) = 0 := by
      field_simp [hq_pos.ne', h1q_pos.ne']; ring
    linarith

/-- Explicit graph-independent prefactor `C(D, a, θ) > 0` for the subcritical cluster-size
exponential tail `Pr[|C_Φ(v)| ≥ s] ≤ C(D, a, θ) * exp (-θ * s)`. -/
noncomputable def clusterTailConst (D : ℕ) (a θ : ℝ) : ℝ :=
  if a = 0 then Real.exp θ
  else if 3 ≤ D then (1 - a) / (((D : ℝ) - 2) * a)
  else (1 - a) / (Real.exp (-θ) - a)

theorem clusterTailConst_pos {D : ℕ} (hD : 2 ≤ D) {a θ : ℝ}
    (ha0 : 0 ≤ a) (hsub : ((D : ℝ) - 1) * a < 1)
    (hθ : a = 0 ∨ θ < ((D : ℝ) - 1) * binKL (1 / ((D : ℝ) - 1)) a) :
    0 < clusterTailConst D a θ := by
  unfold clusterTailConst
  split_ifs with ha hD3
  · exact Real.exp_pos θ
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have hD2 : (0 : ℝ) < (D : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD3
      linarith
    have ha1 : a < 1 := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        linarith
      nlinarith
    exact div_pos (by linarith) (mul_pos hD2 ha_pos)
  · have hD2 : D = 2 := by omega
    subst hD2
    have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have ha1 : a < 1 := by norm_num at hsub; linarith
    have hθ' : θ < Real.log (1 / a) := by
      rcases hθ with h | h
      · exact absurd h ha
      · norm_num [binKL_one] at h ⊢
        exact h
    have hexp : a < Real.exp (-θ) := by
      have h1 : Real.exp θ < 1 / a := by
        rw [← Real.exp_log (div_pos one_pos ha_pos)]
        exact Real.exp_lt_exp.mpr hθ'
      rw [Real.exp_neg, lt_inv_comm₀ ha_pos (Real.exp_pos θ)]
      simpa [one_div] using h1
    exact div_pos (by linarith) (by linarith)

namespace MultiGraph

variable {V Loc : Type*} [Fintype V] [DecidableEq V] [Fintype Loc] [DecidableEq Loc]

/-- **Sharp cluster-size exponential tail for `D ≥ 3`**
(`docs/new-results/percolation-upper-bounds.tex`, proof of Theorem `thm:sim`): for maximum degree
`D ≥ 3` and independent edge open probabilities `0 ≤ p e ≤ a` with `0 < a` and `(D - 1) * a < 1`,
every vertex `v` and every `s : ℕ` satisfy
`Pr[|C_Φ(v)| ≥ s] ≤ ((1 - a) / ((D - 2) a)) * exp (-(D - 1) * KL(1/(D - 1) ‖ a) * s)`. -/
theorem prob_card_openCluster_ge_le_sharp (G : MultiGraph V Loc)
    {D : ℕ} (hD : 3 ≤ D) (hdeg : ∀ u, (G.incSet u).card ≤ D)
    {p : Loc → ℝ} {a : ℝ} (hp0 : ∀ e, 0 ≤ p e) (hpa : ∀ e, p e ≤ a)
    (ha0 : 0 < a) (hsub : ((D : ℝ) - 1) * a < 1) (v : V) (s : ℕ) :
    ∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ ≤
      ((1 - a) / (((D : ℝ) - 2) * a)) *
        Real.exp (-(((D : ℝ) - 1) * binKL (1 / ((D : ℝ) - 1)) a) * (s : ℝ)) := by
  have hD_cast : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD1_pos : (0 : ℝ) < (D : ℝ) - 1 := by linarith
  have hD2_pos : (0 : ℝ) < (D : ℝ) - 2 := by linarith
  have ha1 : a < 1 := by nlinarith
  set q : ℝ := 1 / ((D : ℝ) - 1)
  have hq_pos : 0 < q := div_pos one_pos hD1_pos
  have h1q_eq : 1 - q = ((D : ℝ) - 2) / ((D : ℝ) - 1) := by
    simp only [q]; field_simp [hD1_pos.ne']; ring
  have h1q_pos : 0 < 1 - q := by rw [h1q_eq]; exact div_pos hD2_pos hD1_pos
  have haq : a < q := by rw [lt_div_iff₀ hD1_pos]; linarith
  set r : ℝ := (1 - a) / (((D : ℝ) - 2) * a)
  have hr_eq : r = (q * (1 - a)) / (a * (1 - q)) := by
    simp only [r, h1q_eq, q]; field_simp [hD1_pos.ne', hD2_pos.ne', ha0.ne']
  have hr_gt1 : 1 < r := by
    rw [hr_eq, one_lt_div (mul_pos ha0 h1q_pos)]
    nlinarith
  have hM_eq : a * r + (1 - a) = (1 - a) / (1 - q) := by
    rw [hr_eq]; field_simp [ha0.ne', h1q_pos.ne']; ring
  have hM_gt1 : 1 < a * r + (1 - a) := by
    rw [hM_eq, one_lt_div h1q_pos]; linarith
  have hbase_eq :
      Real.exp (-(((D : ℝ) - 1) * binKL q a)) = (a * r + (1 - a)) ^ (D - 1) / r := by
    have hlog : Real.log ((a * r + (1 - a)) ^ (D - 1) / r) = -(((D : ℝ) - 1) * binKL q a) := by
      have hMpos : 0 < a * r + (1 - a) := by linarith
      have hrpos : 0 < r := by linarith
      rw [Real.log_div (pow_pos hMpos _).ne' hrpos.ne', Real.log_pow, hM_eq, hr_eq]
      have hD1_nat : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      rw [hD1_nat, Real.log_div (mul_pos hq_pos (by linarith)).ne'
        (mul_pos ha0 h1q_pos).ne', Real.log_mul hq_pos.ne' (by linarith : (1 - a) ≠ 0),
        Real.log_mul ha0.ne' h1q_pos.ne', Real.log_div (by linarith : (1 - a) ≠ 0) h1q_pos.ne']
      simp only [binKL]
      rw [Real.log_div hq_pos.ne' ha0.ne', Real.log_div h1q_pos.ne' (by linarith : (1 - a) ≠ 0)]
      have hqD : ((D : ℝ) - 1) * q = 1 := by simp only [q]; field_simp [hD1_pos.ne']
      have h1qD : ((D : ℝ) - 1) * (1 - q) = (D : ℝ) - 2 := by
        rw [h1q_eq]; field_simp [hD1_pos.ne']
      have hL1 : ((D : ℝ) - 1) * (q * (Real.log q - Real.log a)) = Real.log q - Real.log a := by
        rw [← mul_assoc, hqD, one_mul]
      have hL2 : ((D : ℝ) - 1) * ((1 - q) * (Real.log (1 - q) - Real.log (1 - a))) =
          ((D : ℝ) - 2) * (Real.log (1 - q) - Real.log (1 - a)) := by
        rw [← mul_assoc, h1qD]
      rw [mul_add, hL1, hL2]
      ring
    rw [← hlog, Real.exp_log (div_pos (pow_pos (by linarith) _) (by linarith))]
  have hexp_s :
      Real.exp (-(((D : ℝ) - 1) * binKL q a) * (s : ℝ)) =
        ((a * r + (1 - a)) ^ (D - 1) / r) ^ s := by
    rw [mul_comm, Real.exp_natCast_mul, hbase_eq]
  rw [hexp_s]
  by_cases hs : 2 ≤ s
  · let T := G.bfsExplore D s v
    have hsub_sum :
        (∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ) ≤
          ∑ Φ : Finset Loc with s - 1 ≤ T.hits Φ, faultWeight p Φ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _,
          G.sub_one_le_hits_bfsExplore hdeg hs (mem_filter.mp hΦ).2⟩)
        (fun Φ _ _ => faultWeight_nonneg hp0 (fun e => (hpa e).trans ha1.le) Φ)
    have hmarkov := T.prob_hits_ge_le (G.bfsExplore_fresh D s v) (s - 1)
      hp0 hpa ha0.le ha1.le hr_gt1.le
    have hbudget_le : (D - 1) * (s - 2) + D ≤ (D - 1) * s := by
      have : (D - 1) * (s - 2) + D + (D - 2) = (D - 1) * s := by
        zify [hs, (by omega : 1 ≤ D), (by omega : 2 ≤ D)]
        ring
      omega
    have hpow_le : (a * r + (1 - a)) ^ ((D - 1) * (s - 2) + D) ≤
        ((a * r + (1 - a)) ^ (D - 1)) ^ s := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hM_gt1.le hbudget_le
    have hr_s : r * ((a * r + (1 - a)) ^ (D - 1) / r) ^ s =
        ((a * r + (1 - a)) ^ (D - 1)) ^ s / r ^ (s - 1) := by
      rw [div_pow]
      have hs1 : r ^ s = r * r ^ (s - 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
      rw [hs1]
      have hrne : r ≠ 0 := by linarith
      have hrsne : r ^ (s - 1) ≠ 0 := (pow_pos (by linarith) _).ne'
      field_simp [hrne, hrsne]
    calc (∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ)
        ≤ (a * r + (1 - a)) ^ ((D - 1) * (s - 2) + D) / r ^ (s - 1) := hsub_sum.trans hmarkov
      _ ≤ ((a * r + (1 - a)) ^ (D - 1)) ^ s / r ^ (s - 1) :=
          div_le_div_of_nonneg_right hpow_le (pow_nonneg (by linarith) _)
      _ = r * ((a * r + (1 - a)) ^ (D - 1) / r) ^ s := hr_s.symm
  · have hle1 : (∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ) ≤ 1 := by
      calc (∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ)
          ≤ ∑ Φ : Finset Loc, faultWeight p Φ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun Φ _ _ => faultWeight_nonneg hp0 (fun e => (hpa e).trans ha1.le) Φ)
        _ = 1 := sum_faultWeight p
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with rfl | rfl
    · simp only [pow_zero, mul_one]; exact hle1.trans hr_gt1.le
    · rw [pow_one, mul_div_cancel₀ _ (by linarith : r ≠ 0)]
      exact hle1.trans (one_le_pow₀ hM_gt1.le)

/-- **Cluster-size exponential tail for every degree `D ≥ 2`**
(`docs/new-results/percolation-upper-bounds.tex`, Theorem `thm:sim`): under maximum degree
`D ≥ 2` and independent edge open probabilities `0 ≤ p e ≤ a` with `(D - 1) * a < 1`, for every
`θ > 0` strictly below `(D - 1) * binKL (1 / (D - 1)) a` (or arbitrary `θ > 0` when `a = 0`),
every vertex `v` and every `s : ℕ` satisfy
`Pr[|C_Φ(v)| ≥ s] ≤ clusterTailConst D a θ * exp (-θ * s)`. -/
theorem prob_card_openCluster_ge_le (G : MultiGraph V Loc)
    {D : ℕ} (hD : 2 ≤ D) (hdeg : ∀ u, (G.incSet u).card ≤ D)
    {p : Loc → ℝ} {a θ : ℝ} (hp0 : ∀ e, 0 ≤ p e) (hpa : ∀ e, p e ≤ a)
    (ha0 : 0 ≤ a) (hsub : ((D : ℝ) - 1) * a < 1)
    (hθ0 : 0 < θ) (hθ : a = 0 ∨ θ < ((D : ℝ) - 1) * binKL (1 / ((D : ℝ) - 1)) a)
    (v : V) (s : ℕ) :
    ∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ ≤
      clusterTailConst D a θ * Real.exp (-θ * (s : ℝ)) := by
  have ha1 : a < 1 := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    nlinarith
  by_cases ha : a = 0
  · subst ha
    have hpe0 : ∀ e, p e = 0 := fun e => le_antisymm (hpa e) (hp0 e)
    have hC : clusterTailConst D 0 θ = Real.exp θ := by simp [clusterTailConst]
    rw [hC]
    by_cases hs : 2 ≤ s
    · have hzero : ∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ = 0 := by
        refine Finset.sum_eq_zero fun Φ hΦ => ?_
        have hnonempty : Φ.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          subst hemp
          have hsub_sing : G.openCluster v ∅ ⊆ {v} :=
            G.openCluster_subset_of_closed (mem_singleton_self v) (by simp)
          have hle := (mem_filter.mp hΦ).2.trans (Finset.card_le_card hsub_sing)
          simp at hle; omega
        obtain ⟨e, he⟩ := hnonempty
        simp only [faultWeight]
        rw [Finset.prod_eq_zero he (hpe0 e), zero_mul]
      rw [hzero]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · have hle1 : (∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ) ≤ 1 := by
        calc (∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ)
            ≤ ∑ Φ : Finset Loc, faultWeight p Φ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun Φ _ _ => faultWeight_nonneg hp0 (fun e => (hpa e).trans ha1.le) Φ)
          _ = 1 := sum_faultWeight p
      have hs01 : s = 0 ∨ s = 1 := by omega
      rcases hs01 with rfl | rfl
      · simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        exact hle1.trans (Real.one_le_exp hθ0.le)
      · rw [Nat.cast_one, mul_one, ← Real.exp_add]
        simpa using hle1
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have hθ' : θ < ((D : ℝ) - 1) * binKL (1 / ((D : ℝ) - 1)) a := hθ.resolve_left ha
    by_cases hD3 : 3 ≤ D
    · have hC : clusterTailConst D a θ = (1 - a) / (((D : ℝ) - 2) * a) := by
        simp [clusterTailConst, ha, hD3]
      rw [hC]
      have hsharp := G.prob_card_openCluster_ge_le_sharp hD3 hdeg hp0 hpa ha_pos hsub v s
      have hC_nn : 0 ≤ (1 - a) / (((D : ℝ) - 2) * a) := by
        have hD2 : (0 : ℝ) < (D : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD3
          linarith
        exact div_nonneg (by linarith) (mul_nonneg hD2.le ha_pos.le)
      have hexp_le :
          Real.exp (-(((D : ℝ) - 1) * binKL (1 / ((D : ℝ) - 1)) a) * (s : ℝ)) ≤
            Real.exp (-θ * (s : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Nat.cast_nonneg (α := ℝ) s]
      exact hsharp.trans (mul_le_mul_of_nonneg_left hexp_le hC_nn)
    · have hD2 : D = 2 := by omega
      subst hD2
      have hC : clusterTailConst 2 a θ = (1 - a) / (Real.exp (-θ) - a) := by
        simp [clusterTailConst, ha]
      rw [hC]
      have hθlog : θ < Real.log (1 / a) := by
        norm_num [binKL_one] at hθ' ⊢
        exact hθ'
      have hexp_gt_a : a < Real.exp (-θ) := by
        have h1 : Real.exp θ < 1 / a := by
          rw [← Real.exp_log (div_pos one_pos ha_pos)]
          exact Real.exp_lt_exp.mpr hθlog
        rw [Real.exp_neg, lt_inv_comm₀ ha_pos (Real.exp_pos θ)]
        simpa [one_div] using h1
      have hexp_lt1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      set r : ℝ := (1 - a) / (Real.exp (-θ) - a)
      have hr_gt1 : 1 < r := by
        rw [one_lt_div (by linarith)]; linarith
      have hratio : (a * r + (1 - a)) / r = Real.exp (-θ) := by
        have hden : Real.exp (-θ) - a ≠ 0 := by linarith
        have hrne : r ≠ 0 := by linarith
        simp only [r] at hrne ⊢
        field_simp [hden]
        ring
      by_cases hs : 2 ≤ s
      · let T := G.bfsExplore 2 s v
        have hsub_sum :
            (∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ) ≤
              ∑ Φ : Finset Loc with s - 1 ≤ T.hits Φ, faultWeight p Φ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _,
              G.sub_one_le_hits_bfsExplore hdeg hs (mem_filter.mp hΦ).2⟩)
            (fun Φ _ _ => faultWeight_nonneg hp0 (fun e => (hpa e).trans ha1.le) Φ)
        have hmarkov := T.prob_hits_ge_le (G.bfsExplore_fresh 2 s v) (s - 1)
          hp0 hpa ha0 ha1.le hr_gt1.le
        have hbud : (2 - 1) * (s - 2) + 2 = s := by omega
        have hEq : (a * r + (1 - a)) ^ ((2 - 1) * (s - 2) + 2) / r ^ (s - 1) =
            r * Real.exp (-θ * (s : ℝ)) := by
          rw [hbud]
          have hs1 : r ^ s = r * r ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
          have hpow : Real.exp (-θ * (s : ℝ)) = ((a * r + (1 - a)) / r) ^ s := by
            rw [mul_comm, Real.exp_natCast_mul, hratio]
          rw [hpow, div_pow (a * r + (1 - a)) r s, hs1]
          have hrne : r ≠ 0 := by linarith
          have hrsne : r ^ (s - 1) ≠ 0 := (pow_pos (by linarith) _).ne'
          field_simp [hrne, hrsne]
        exact (hsub_sum.trans hmarkov).trans_eq hEq
      · have hle1 : (∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ) ≤ 1 := by
          calc (∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ)
              ≤ ∑ Φ : Finset Loc, faultWeight p Φ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun Φ _ _ => faultWeight_nonneg hp0 (fun e => (hpa e).trans ha1.le) Φ)
            _ = 1 := sum_faultWeight p
        have hs01 : s = 0 ∨ s = 1 := by omega
        rcases hs01 with rfl | rfl
        · simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
          exact hle1.trans hr_gt1.le
        · rw [Nat.cast_one, mul_one]
          have h1 : 1 ≤ r * Real.exp (-θ) := by
            simp only [r]
            rw [div_mul_eq_mul_div, one_le_div (by linarith)]
            nlinarith
          exact hle1.trans h1

/-- **Union bound over all `N = |V|` vertices** (`docs/new-results/percolation-upper-bounds.tex`,
Theorem `thm:sim`): for any target abort probability `ε > 0`, choosing
`s ≥ θ⁻¹ * log (clusterTailConst D a θ * |V| / ε)` guarantees that
`Pr[∃ v : V, s < |C_Φ(v)|] ≤ ε`. -/
theorem prob_exists_openCluster_gt_le (G : MultiGraph V Loc)
    {D : ℕ} (hD : 2 ≤ D) (hdeg : ∀ u, (G.incSet u).card ≤ D)
    {p : Loc → ℝ} {a θ ε : ℝ} (hp0 : ∀ e, 0 ≤ p e) (hpa : ∀ e, p e ≤ a)
    (ha0 : 0 ≤ a) (hsub : ((D : ℝ) - 1) * a < 1)
    (hθ0 : 0 < θ) (hθ : a = 0 ∨ θ < ((D : ℝ) - 1) * binKL (1 / ((D : ℝ) - 1)) a)
    (hε : 0 < ε) {s : ℕ}
    (hs : θ⁻¹ * Real.log (clusterTailConst D a θ * (Fintype.card V : ℝ) / ε) ≤ (s : ℝ)) :
    ∑ Φ : Finset Loc with ∃ v : V, s < (G.openCluster v Φ).card, faultWeight p Φ ≤ ε := by
  have ha1 : a < 1 := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    nlinarith
  have hC_pos : 0 < clusterTailConst D a θ := clusterTailConst_pos hD ha0 hsub hθ
  have hunion :
      (∑ Φ : Finset Loc with ∃ v : V, s < (G.openCluster v Φ).card, faultWeight p Φ) ≤
        ∑ v : V, ∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ := by
    have h1 : ∀ Φ : Finset Loc,
        (if ∃ v : V, s < (G.openCluster v Φ).card then faultWeight p Φ else 0) ≤
          ∑ v : V, if s ≤ (G.openCluster v Φ).card then faultWeight p Φ else 0 := fun Φ => by
      have hfw : 0 ≤ faultWeight p Φ := faultWeight_nonneg hp0 (fun e => (hpa e).trans ha1.le) Φ
      split_ifs with h
      · obtain ⟨v, hv⟩ := h
        calc faultWeight p Φ
            = if s ≤ (G.openCluster v Φ).card then faultWeight p Φ else 0 := by
              simp [hv.le]
          _ ≤ ∑ w : V, if s ≤ (G.openCluster w Φ).card then faultWeight p Φ else 0 :=
              Finset.single_le_sum
                (f := fun w : V => if s ≤ (G.openCluster w Φ).card then faultWeight p Φ else 0)
                (fun w _ => by split_ifs <;> linarith) (mem_univ v)
      · exact Finset.sum_nonneg fun w _ => by split_ifs <;> linarith
    calc (∑ Φ : Finset Loc with ∃ v : V, s < (G.openCluster v Φ).card, faultWeight p Φ)
        = ∑ Φ : Finset Loc, if ∃ v : V, s < (G.openCluster v Φ).card
            then faultWeight p Φ else 0 := by rw [Finset.sum_filter]
      _ ≤ ∑ Φ : Finset Loc, ∑ v : V,
            if s ≤ (G.openCluster v Φ).card then faultWeight p Φ else 0 :=
          Finset.sum_le_sum fun Φ _ => h1 Φ
      _ = ∑ v : V, ∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_filter]
  have hsum :
      (∑ v : V, ∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ) ≤
        (Fintype.card V : ℝ) * (clusterTailConst D a θ * Real.exp (-θ * (s : ℝ))) := by
    calc (∑ v : V, ∑ Φ : Finset Loc with s ≤ (G.openCluster v Φ).card, faultWeight p Φ)
        ≤ ∑ _v : V, clusterTailConst D a θ * Real.exp (-θ * (s : ℝ)) :=
          Finset.sum_le_sum fun v _ =>
            G.prob_card_openCluster_ge_le hD hdeg hp0 hpa ha0 hsub hθ0 hθ v s
      _ = (Fintype.card V : ℝ) * (clusterTailConst D a θ * Real.exp (-θ * (s : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  by_cases hV : Fintype.card V = 0
  · calc (∑ Φ : Finset Loc with ∃ v : V, s < (G.openCluster v Φ).card, faultWeight p Φ)
        ≤ (Fintype.card V : ℝ) * (clusterTailConst D a θ * Real.exp (-θ * (s : ℝ))) :=
          hunion.trans hsum
      _ = 0 := by simp [hV]
      _ ≤ ε := hε.le
  · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hV
    have hlog_le : Real.log (clusterTailConst D a θ * (Fintype.card V : ℝ) / ε) ≤
        θ * (s : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hs hθ0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hθ0.ne', one_mul] at hmul
    have hexp_le : Real.exp (-θ * (s : ℝ)) ≤
        ε / (clusterTailConst D a θ * (Fintype.card V : ℝ)) := by
      have hargpos : 0 < clusterTailConst D a θ * (Fintype.card V : ℝ) / ε :=
        div_pos (mul_pos hC_pos hVpos) hε
      have h1 : clusterTailConst D a θ * (Fintype.card V : ℝ) / ε ≤ Real.exp (θ * (s : ℝ)) := by
        rw [← Real.exp_log hargpos]
        exact Real.exp_le_exp.mpr hlog_le
      have h2 : Real.exp (-θ * (s : ℝ)) = (Real.exp (θ * (s : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [h2]
      calc (Real.exp (θ * (s : ℝ)))⁻¹
          ≤ (clusterTailConst D a θ * (Fintype.card V : ℝ) / ε)⁻¹ :=
            inv_anti₀ hargpos h1
        _ = ε / (clusterTailConst D a θ * (Fintype.card V : ℝ)) := by rw [inv_div]
    calc (∑ Φ : Finset Loc with ∃ v : V, s < (G.openCluster v Φ).card, faultWeight p Φ)
        ≤ (Fintype.card V : ℝ) * (clusterTailConst D a θ * Real.exp (-θ * (s : ℝ))) :=
          hunion.trans hsum
      _ = (clusterTailConst D a θ * (Fintype.card V : ℝ)) * Real.exp (-θ * (s : ℝ)) := by ring
      _ ≤ (clusterTailConst D a θ * (Fintype.card V : ℝ)) *
            (ε / (clusterTailConst D a θ * (Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC_pos.le hVpos.le)
      _ = ε := mul_div_cancel₀ ε (mul_pos hC_pos hVpos).ne'

end MultiGraph

end PercolationUpperBound

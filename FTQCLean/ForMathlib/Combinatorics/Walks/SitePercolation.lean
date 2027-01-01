/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Walks.ConnectedSetCount
import FTQCLean.ForMathlib.Probability.UnionBound

/-!
# Sharp site-percolation cluster tail in bounded-degree graphs

This file proves the **sharp site-percolation exponential cluster tail** on any finite graph `G`
of maximum degree at most `z` (`z ≥ 2`) under independent Bernoulli(`p`) site percolation for
every `0 ≤ p < 1 / (z - 1)` (improving on the local-stochastic Peierls threshold `1 / (e z)` by
the factor `e`).

## Proof outline

Fix a linear order on `V` and run a deterministic vertex-by-vertex exploration of the open cluster
containing `v`, maintaining disjoint sets `A` (active open frontier) and `B` (already expanded or
known closed vertices). Every vertex added to `A` after the initial step is adjacent to an already
expanded vertex in `B`, so it has at most `z - 1` unexplored neighbors in `U = (A ∪ B)ᶜ`. By
induction on the number of expansion steps `t`, for every `lam ≥ 1` the generating-function
potential `lam ^ |A| * φ ^ t` with `φ = (1 - p + p * lam) ^ (z - 1) / lam` upper-bounds the
probability that exploration runs for at least `t` steps (`SimpleGraph.sum_exploreSteps_le`).
Optimizing `lam = (1 - p) / ((z - 2) * p) > 1` for `z ≥ 3` yields the exact subcritical decay
rate
`sitePercRate z p = p * (1 - p) ^ (z - 2) * fglK z < 1`
for every `0 ≤ p < 1 / (z - 1)`.

Sources:
* A. A. Kovalev and L. P. Pryadko, *Fault-Tolerance of "Bad" Quantum Low-Density Parity Check
  Codes*, PRA 87, 020304 (2013), arXiv:1208.2317v2, Lemma 2 (site-percolation threshold
  `p₀ = (z - 1)⁻¹`).
* G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Chapter 1 (exploration/branching
  comparison).

## Main definitions

* `SimpleGraph.sitePercRate z p`: the optimal subcritical exponential decay rate
  `p * (1 - p) ^ (z - 2) * fglK z`.

## Main statements

* `SimpleGraph.sitePercRate_lt_one`: `sitePercRate z p < 1` for `3 ≤ z` and `0 ≤ p < (z - 1)⁻¹`.
* `SimpleGraph.prob_exists_connectedFinset_mem_subset_le_of_mul_ge_one`: general `lam ≥ 1`
  exploration bound.
* `SimpleGraph.prob_exists_connectedFinset_mem_subset_le_sitePercRate`: explicit exponential
  cluster tail at the sharp threshold `p < (z - 1)⁻¹` for `z ≥ 3`.
* `SimpleGraph.prob_exists_connectedFinset_subset_le_sitePercRate`: union bound over all
  connected open clusters of size `≥ d`.
* `SimpleGraph.prob_exists_connectedFinset_mem_subset_le_degTwo`: explicit exponential tail for
  `z = 2`, `p < 1`.
* `SimpleGraph.exists_sitePerc_lt_one_of_lt_inv_pred`: unified exponential tail for all `z ≥ 2`
  and `0 ≤ p < (z - 1)⁻¹`.
-/

open Finset

namespace SimpleGraph

section Rate

/-- Optimal subcritical site-percolation decay rate `p * (1 - p) ^ (z - 2) * fglK z` on graphs
of maximum degree at most `z` (`z ≥ 3`). -/
noncomputable def sitePercRate (z : ℕ) (p : ℝ) : ℝ :=
  p * (1 - p) ^ (z - 2) * fglK z

theorem sitePercRate_nonneg {z : ℕ} (hz : 3 ≤ z) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ sitePercRate z p := by
  unfold sitePercRate
  have hK := (fglK_pos hz).le
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp1
  positivity

@[simp]
theorem sitePercRate_zero (z : ℕ) : sitePercRate z 0 = 0 := by
  simp [sitePercRate]

/-- **Sharp subcriticality**: for every `z ≥ 3` and `0 ≤ p < (z - 1)⁻¹`,
`sitePercRate z p < 1`. -/
theorem sitePercRate_lt_one {z : ℕ} (hz : 3 ≤ z) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (((z - 1 : ℕ) : ℝ))⁻¹) : sitePercRate z p < 1 := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  have hz1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz2 : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz_sub : ((z - 1 : ℕ) : ℝ) - ((z - 2 : ℕ) : ℝ) = 1 := by
    have : (z - 1 : ℕ) = (z - 2 : ℕ) + 1 := by omega
    rw [this]; push_cast; ring
  have hinv_le : (((z - 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hz1]
    exact_mod_cast (show 1 ≤ z - 1 by omega)
  have hp1 : p < 1 := hp.trans_le hinv_le
  have h1p_pos : 0 < 1 - p := sub_pos.2 hp1
  let p₀ : ℝ := (((z - 1 : ℕ) : ℝ))⁻¹
  let q₀ : ℝ := ((z - 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ)
  have hp₀_pos : 0 < p₀ := inv_pos.2 hz1
  have hq₀_pos : 0 < q₀ := div_pos hz2 hz1
  have hratio_ne : p / p₀ - 1 ≠ 0 := by
    have hlt : p / p₀ < 1 := (div_lt_one hp₀_pos).2 hp
    linarith
  have h1 : p / p₀ < Real.exp (p / p₀ - 1) := by
    have h := Real.add_one_lt_exp hratio_ne
    linarith
  have h2 : (1 - p) / q₀ ≤ Real.exp ((1 - p) / q₀ - 1) := by
    have h := Real.add_one_le_exp ((1 - p) / q₀ - 1)
    linarith
  have hpow : ((1 - p) / q₀) ^ (z - 2) ≤ (Real.exp ((1 - p) / q₀ - 1)) ^ (z - 2) :=
    pow_le_pow_left₀ (div_nonneg h1p_pos.le hq₀_pos.le) h2 (z - 2)
  have hpow_pos : 0 < ((1 - p) / q₀) ^ (z - 2) := pow_pos (div_pos h1p_pos hq₀_pos) (z - 2)
  have hexp_zero : (p / p₀ - 1) + ((z - 2 : ℕ) : ℝ) * ((1 - p) / q₀ - 1) = 0 := by
    dsimp only [p₀, q₀]
    field_simp [hz1.ne', hz2.ne']
    nlinarith [hz_sub]
  have hprod_lt : (p / p₀) * ((1 - p) / q₀) ^ (z - 2) < 1 := by
    calc (p / p₀) * ((1 - p) / q₀) ^ (z - 2)
        < Real.exp (p / p₀ - 1) * ((1 - p) / q₀) ^ (z - 2) :=
          mul_lt_mul_of_pos_right h1 hpow_pos
      _ ≤ Real.exp (p / p₀ - 1) * (Real.exp ((1 - p) / q₀ - 1)) ^ (z - 2) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp ((p / p₀ - 1) + ((z - 2 : ℕ) : ℝ) * ((1 - p) / q₀ - 1)) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
      _ = 1 := by rw [hexp_zero, Real.exp_zero]
  have hfgl_eq : fglK z = (p₀ * q₀ ^ (z - 2))⁻¹ := by
    unfold fglK
    dsimp only [p₀, q₀]
    have h1eq : (1 : ℝ) + 1 / ((z - 2 : ℕ) : ℝ) = ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) := by
      field_simp [hz2.ne']
      linarith [hz_sub]
    rw [h1eq, div_pow, mul_inv, inv_inv, div_pow, inv_div]
  have hEq : sitePercRate z p = (p / p₀) * ((1 - p) / q₀) ^ (z - 2) := by
    unfold sitePercRate
    rw [hfgl_eq, mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_pow, inv_pow]
    ring
  rwa [hEq]

end Rate

section BernSub

/-- Bernoulli(`p`) weight of a subset `S ⊆ U`. -/
private def bernSub {V : Type*} (p : ℝ) (U S : Finset V) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

private theorem bernSub_nonneg {V : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U S : Finset V) : 0 ≤ bernSub p U S :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)

private theorem sum_powerset_bernSub_mul_pow {V : Type*} (p lam : ℝ) (U : Finset V) :
    ∑ S ∈ U.powerset, bernSub p U S * lam ^ S.card = (1 - p + p * lam) ^ U.card := by
  classical
  have hprod : (1 - p + p * lam) ^ U.card = ∏ _x ∈ U, (p * lam + (1 - p)) := by
    rw [prod_const]; congr 1; ring
  rw [hprod, Finset.prod_add]
  refine sum_congr rfl fun S hS => ?_
  have hSU : S ⊆ U := mem_powerset.mp hS
  rw [prod_const, prod_const, card_sdiff_of_subset hSU, mul_pow, bernSub]
  ring

private theorem sum_powerset_bernSub {V : Type*} (p : ℝ) (U : Finset V) :
    ∑ S ∈ U.powerset, bernSub p U S = 1 := by
  simpa using sum_powerset_bernSub_mul_pow p 1 U

private theorem sum_powerset_bernSub_split {V : Type*} [DecidableEq V] (p : ℝ)
    {U N : Finset V} (hNU : N ⊆ U) (f : Finset V → ℝ) :
    ∑ Φ ∈ U.powerset, bernSub p U Φ * f Φ =
      ∑ S ∈ N.powerset, bernSub p N S *
        ∑ R ∈ (U \ N).powerset, bernSub p (U \ N) R * f (S ∪ R) := by
  have hi_us : ∀ Φ : Finset V, (Φ ∩ N) ∪ (Φ \ N) = Φ := fun Φ => by
    ext x; simp
  have hbij : ∑ Φ ∈ U.powerset, bernSub p U Φ * f Φ =
      ∑ x ∈ N.powerset ×ˢ (U \ N).powerset,
        bernSub p U (x.1 ∪ x.2) * f (x.1 ∪ x.2) := by
    refine Finset.sum_bij (fun Φ _ => (Φ ∩ N, Φ \ N)) ?_ ?_ ?_ ?_
    · intro Φ hΦ
      have hΦU : Φ ⊆ U := mem_powerset.mp hΦ
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr (sdiff_subset_sdiff hΦU Subset.rfl)⟩
    · intro Φ₁ _ Φ₂ _ heq
      have h1 : Φ₁ ∩ N = Φ₂ ∩ N := congrArg Prod.fst heq
      have h2 : Φ₁ \ N = Φ₂ \ N := congrArg Prod.snd heq
      rw [← hi_us Φ₁, h1, h2, hi_us Φ₂]
    · rintro ⟨S, R⟩ hx
      obtain ⟨hS, hR⟩ := mem_product.mp hx
      have hSN : S ⊆ N := mem_powerset.mp hS
      have hRU : R ⊆ U \ N := mem_powerset.mp hR
      refine ⟨S ∪ R, mem_powerset.mpr (union_subset (hSN.trans hNU) (hRU.trans sdiff_subset)), ?_⟩
      ext v <;> simp only [mem_inter, mem_union, mem_sdiff]
      · constructor
        · rintro ⟨hS | hR', hvN⟩
          · exact hS
          · exact absurd hvN (mem_sdiff.mp (hRU hR')).2
        · intro hvS; exact ⟨Or.inl hvS, hSN hvS⟩
      · constructor
        · rintro ⟨hS | hR', hvN⟩
          · exact absurd (hSN hS) hvN
          · exact hR'
        · intro hvR; exact ⟨Or.inr hvR, (mem_sdiff.mp (hRU hvR)).2⟩
    · intro Φ _
      rw [hi_us Φ]
  rw [hbij, sum_product]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_sum]
  refine sum_congr rfl fun R hR => ?_
  have hSN : S ⊆ N := mem_powerset.mp hS
  have hRU : R ⊆ U \ N := mem_powerset.mp hR
  have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun x hxS hxR =>
    (mem_sdiff.mp (hRU hxR)).2 (hSN hxS)
  have hcardU : N.card + (U \ N).card = U.card := by
    rw [card_sdiff_of_subset hNU]
    have := card_le_card hNU
    omega
  have hcardSR : (S ∪ R).card = S.card + R.card := card_union_of_disjoint hdisj
  have hcardS : S.card ≤ N.card := card_le_card hSN
  have hcardR : R.card ≤ (U \ N).card := card_le_card hRU
  have hsub : U.card - (S.card + R.card) = (N.card - S.card) + ((U \ N).card - R.card) := by omega
  unfold bernSub
  dsimp only
  rw [hcardSR, hsub, pow_add, pow_add]
  ring

end BernSub

section OpenComp

variable {V : Type*}

/-- Open connected component of `v` inside `Φ` in `G`. -/
private noncomputable def openComp (G : SimpleGraph V) (Φ : Finset V) (v : V) : Finset V :=
  open Classical in
  Φ.filter fun u => ∃ (hv : v ∈ Φ) (hu : u ∈ Φ), (G.induce (Φ : Set V)).Reachable ⟨v, hv⟩ ⟨u, hu⟩

private theorem mem_openComp {G : SimpleGraph V} {Φ : Finset V} {v u : V} :
    u ∈ openComp G Φ v ↔
      ∃ (hv : v ∈ Φ) (hu : u ∈ Φ), (G.induce (Φ : Set V)).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
  classical
  simp only [openComp, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.choose_spec.choose, h⟩⟩

private theorem openComp_subset (G : SimpleGraph V) (Φ : Finset V) (v : V) :
    openComp G Φ v ⊆ Φ := by
  classical
  exact filter_subset _ _

private theorem self_mem_openComp {G : SimpleGraph V} {Φ : Finset V} {v : V} (hv : v ∈ Φ) :
    v ∈ openComp G Φ v :=
  mem_openComp.mpr ⟨hv, hv, Reachable.refl _⟩

private theorem subset_openComp_of_isConnected {G : SimpleGraph V} {Φ C : Finset V} {v : V}
    (hvC : v ∈ C) (hconn : G.IsConnectedFinset C) (hCΦ : C ⊆ Φ) :
    C ⊆ openComp G Φ v := by
  intro u huC
  have hreach := hconn.preconnected ⟨v, hvC⟩ ⟨u, huC⟩
  exact mem_openComp.mpr ⟨hCΦ hvC, hCΦ huC, hreach.map
    (⟨fun x => ⟨x.val, hCΦ x.property⟩, fun hadj => hadj⟩ :
      G.induce (C : Set V) →g G.induce (Φ : Set V))⟩

end OpenComp

section Exploration

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deterministic vertex-by-vertex exploration of the open cluster of `G` in `Φ`, maintaining
active open vertices `A` and already-processed/known-closed vertices `B`. Returns `true` iff
at least `t` vertices can be popped from `A`. -/
private def exploreSteps (G : SimpleGraph V) [DecidableRel G.Adj] [LinearOrder V]
    (Φ : Finset V) : ℕ → Finset V → Finset V → Bool
  | 0, _, _ => true
  | t + 1, A, B =>
      if hA : A.Nonempty then
        let a := A.min' hA
        let N := G.neighborFinset a \ (A ∪ B)
        exploreSteps G Φ t ((A.erase a) ∪ (N ∩ Φ)) ((insert a B) ∪ (N \ Φ))
      else
        false

private theorem exploreSteps_congr (G : SimpleGraph V) [DecidableRel G.Adj] [LinearOrder V] :
    ∀ (t : ℕ) {Φ₁ Φ₂ A B : Finset V},
      Φ₁ ∩ (A ∪ B)ᶜ = Φ₂ ∩ (A ∪ B)ᶜ →
      exploreSteps G Φ₁ t A B = exploreSteps G Φ₂ t A B
  | 0, _, _, _, _, _ => rfl
  | t + 1, Φ₁, Φ₂, A, B, hEq => by
      simp only [exploreSteps]
      split_ifs with hA
      · set a := A.min' hA
        set N := G.neighborFinset a \ (A ∪ B)
        have hNsub : N ⊆ (A ∪ B)ᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
        have hinter : N ∩ Φ₁ = N ∩ Φ₂ := by
          ext x
          constructor <;> intro hx
          · obtain ⟨hxN, hx1⟩ := mem_inter.mp hx
            have hmem : x ∈ Φ₁ ∩ (A ∪ B)ᶜ := mem_inter.mpr ⟨hx1, hNsub hxN⟩
            rw [hEq] at hmem
            exact mem_inter.mpr ⟨hxN, (mem_inter.mp hmem).1⟩
          · obtain ⟨hxN, hx2⟩ := mem_inter.mp hx
            have hmem : x ∈ Φ₂ ∩ (A ∪ B)ᶜ := mem_inter.mpr ⟨hx2, hNsub hxN⟩
            rw [← hEq] at hmem
            exact mem_inter.mpr ⟨hxN, (mem_inter.mp hmem).1⟩
        have hsdiff : N \ Φ₁ = N \ Φ₂ := by
          ext x
          simp only [mem_sdiff]
          constructor <;> rintro ⟨hxN, hnx⟩
          · refine ⟨hxN, fun hx2 => hnx ?_⟩
            have hmem : x ∈ N ∩ Φ₂ := mem_inter.mpr ⟨hxN, hx2⟩
            rw [← hinter] at hmem
            exact (mem_inter.mp hmem).2
          · refine ⟨hxN, fun hx1 => hnx ?_⟩
            have hmem : x ∈ N ∩ Φ₁ := mem_inter.mpr ⟨hxN, hx1⟩
            rw [hinter] at hmem
            exact (mem_inter.mp hmem).2
        rw [hinter, hsdiff]
        refine exploreSteps_congr G t ?_
        have hunion : ((A.erase a ∪ (N ∩ Φ₂)) ∪ (insert a B ∪ (N \ Φ₂))) = (A ∪ B) ∪ N := by
          ext x
          have haA : a ∈ A := min'_mem A hA
          by_cases hxa : x = a
          · subst hxa; simp [haA]
          · by_cases hxN : x ∈ N <;> by_cases hx2 : x ∈ Φ₂ <;> simp [hxa, hxN, hx2]
        rw [hunion]
        ext x
        simp only [mem_inter, mem_compl, mem_union, not_or]
        constructor
        · rintro ⟨hx1, ⟨hA', hB'⟩, hN⟩
          have hmem : x ∈ Φ₁ ∩ (A ∪ B)ᶜ := mem_inter.mpr ⟨hx1, by simp [hA', hB']⟩
          rw [hEq] at hmem
          exact ⟨(mem_inter.mp hmem).1, ⟨hA', hB'⟩, hN⟩
        · rintro ⟨hx2, ⟨hA', hB'⟩, hN⟩
          have hmem : x ∈ Φ₂ ∩ (A ∪ B)ᶜ := mem_inter.mpr ⟨hx2, by simp [hA', hB']⟩
          rw [← hEq] at hmem
          exact ⟨(mem_inter.mp hmem).1, ⟨hA', hB'⟩, hN⟩
      · rfl

/-- **Inductive exploration supermartingale bound**: if every active vertex `a ∈ A` has at most
`z - 1` unexplored neighbors in `(A ∪ B)ᶜ`, then for any `lam ≥ 1` and `0 ≤ p ≤ 1`,
the probability that exploration pops at least `t` vertices is at most
`lam ^ A.card * ((1 - p + p * lam) ^ (z - 1) / lam) ^ t`. -/
private theorem sum_exploreSteps_le (G : SimpleGraph V) [DecidableRel G.Adj] [LinearOrder V]
    {z : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ z) {p lam : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 1 ≤ lam) :
    ∀ (t : ℕ) (A B : Finset V), Disjoint A B →
      (∀ a ∈ A, (G.neighborFinset a \ (A ∪ B)).card ≤ z - 1) →
      ∑ Φ ∈ ((A ∪ B)ᶜ).powerset,
          bernSub p (A ∪ B)ᶜ Φ * (if exploreSteps G Φ t A B then (1 : ℝ) else 0) ≤
        lam ^ A.card * ((1 - p + p * lam) ^ (z - 1) / lam) ^ t
  | 0, A, B, _, _ => by
      simp only [exploreSteps, ↓reduceIte, mul_one, pow_zero, sum_powerset_bernSub]
      exact one_le_pow₀ hlam
  | t + 1, A, B, hdisj, hdeg => by
      have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
      have hbase_ge : 1 ≤ 1 - p + p * lam := by nlinarith
      have hφ0 : 0 ≤ (1 - p + p * lam) ^ (z - 1) / lam := by positivity
      by_cases hA : A.Nonempty
      · set a := A.min' hA
        have haA : a ∈ A := min'_mem A hA
        set N := G.neighborFinset a \ (A ∪ B)
        set U := (A ∪ B)ᶜ
        have hNU : N ⊆ U := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
        have hNcard : N.card ≤ z - 1 := hdeg a haA
        rw [sum_powerset_bernSub_split p hNU]
        have hstep : ∀ S ∈ N.powerset,
            ∑ R ∈ (U \ N).powerset,
                bernSub p (U \ N) R *
                  (if exploreSteps G (S ∪ R) (t + 1) A B then (1 : ℝ) else 0) ≤
              lam ^ (A.card - 1 + S.card) * ((1 - p + p * lam) ^ (z - 1) / lam) ^ t := by
          intro S hS
          have hSN : S ⊆ N := mem_powerset.mp hS
          set A' := A.erase a ∪ S
          set B' := insert a B ∪ (N \ S)
          have hdisj_A'B' : Disjoint A' B' := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases mem_union.mp hx1 with hxA | hxS
            · rcases mem_union.mp hx2 with hxB | hxNS
              · rcases mem_insert.mp hxB with rfl | hxB'
                · exact (mem_erase.mp hxA).1 rfl
                · exact Finset.disjoint_left.mp hdisj (mem_of_mem_erase hxA) hxB'
              · exact (mem_sdiff.mp (mem_sdiff.mp hxNS).1).2
                  (mem_union_left _ (mem_of_mem_erase hxA))
            · rcases mem_union.mp hx2 with hxB | hxNS
              · rcases mem_insert.mp hxB with rfl | hxB'
                · exact (mem_sdiff.mp (hSN hxS)).2 (mem_union_left _ haA)
                · exact (mem_sdiff.mp (hSN hxS)).2 (mem_union_right _ hxB')
              · exact (mem_sdiff.mp hxNS).2 hxS
          have hunion' : A' ∪ B' = (A ∪ B) ∪ N := by
            ext x
            by_cases hxa : x = a
            · subst hxa; simp [A', B', haA]
            · by_cases hxN : x ∈ N <;> by_cases hxS : x ∈ S
              · simp [A', B', hxa, hxN, hxS]
              · simp [A', B', hxa, hxN, hxS]
              · exact absurd (hSN hxS) hxN
              · simp [A', B', hxa, hxN, hxS]
          have hcompl' : (A' ∪ B')ᶜ = U \ N := by
            rw [hunion']
            ext x; simp [U, and_assoc]
          have hdeg' : ∀ x ∈ A', (G.neighborFinset x \ (A' ∪ B')).card ≤ z - 1 := by
            intro x hx
            rcases mem_union.mp hx with hxA | hxS
            · have hsub : G.neighborFinset x \ (A' ∪ B') ⊆ G.neighborFinset x \ (A ∪ B) := by
                rw [hunion']
                exact sdiff_subset_sdiff Subset.rfl subset_union_left
              exact (card_le_card hsub).trans (hdeg x (mem_of_mem_erase hxA))
            · have hxN : x ∈ N := hSN hxS
              have hadj : G.Adj a x := (mem_neighborFinset G a x).mp (mem_sdiff.mp hxN).1
              have ha_mem : a ∈ G.neighborFinset x := (mem_neighborFinset G x a).mpr hadj.symm
              have hsub : G.neighborFinset x \ (A' ∪ B') ⊆ (G.neighborFinset x).erase a := by
                intro y hy
                obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
                refine mem_erase.mpr ⟨fun hya => hy2 ?_, hy1⟩
                rw [hya, hunion']
                exact mem_union_left _ (mem_union_left _ haA)
              have h1 : ((G.neighborFinset x).erase a).card = (G.neighborFinset x).card - 1 :=
                card_erase_of_mem ha_mem
              have h2 := hΔ x
              exact (card_le_card hsub).trans (by omega)
          have hcardA' : A'.card = A.card - 1 + S.card := by
            have hdisjAS : Disjoint (A.erase a) S := by
              rw [Finset.disjoint_left]
              intro x hxA hxS
              exact (mem_sdiff.mp (hSN hxS)).2 (mem_union_left _ (mem_of_mem_erase hxA))
            rw [card_union_of_disjoint hdisjAS, card_erase_of_mem haA]
          have hEqSum :
              ∑ R ∈ (U \ N).powerset,
                  bernSub p (U \ N) R *
                    (if exploreSteps G (S ∪ R) (t + 1) A B then (1 : ℝ) else 0) =
                ∑ R ∈ ((A' ∪ B')ᶜ).powerset,
                  bernSub p (A' ∪ B')ᶜ R *
                    (if exploreSteps G R t A' B' then (1 : ℝ) else 0) := by
            rw [hcompl']
            refine sum_congr rfl fun R hR => ?_
            have hRU : R ⊆ U \ N := mem_powerset.mp hR
            have hdisjNR : Disjoint N R :=
              Finset.disjoint_left.mpr fun x hxN hxR => (mem_sdiff.mp (hRU hxR)).2 hxN
            have hNinter : N ∩ (S ∪ R) = S := by
              ext x
              simp only [mem_inter, mem_union]
              constructor
              · rintro ⟨hxN, hxS | hxR⟩
                · exact hxS
                · exact absurd hxR (Finset.disjoint_left.mp hdisjNR hxN)
              · intro hxS; exact ⟨hSN hxS, Or.inl hxS⟩
            have hNsdiff : N \ (S ∪ R) = N \ S := by
              ext x
              simp only [mem_sdiff, mem_union, not_or]
              constructor
              · rintro ⟨hxN, hnxS, _⟩; exact ⟨hxN, hnxS⟩
              · rintro ⟨hxN, hnxS⟩; exact ⟨hxN, hnxS, Finset.disjoint_left.mp hdisjNR hxN⟩
            have hexp : exploreSteps G (S ∪ R) (t + 1) A B = exploreSteps G R t A' B' := by
              simp only [exploreSteps, hA, ↓reduceDIte]
              change exploreSteps G (S ∪ R) t ((A.erase a) ∪ (N ∩ (S ∪ R)))
                ((insert a B) ∪ (N \ (S ∪ R))) = _
              rw [hNinter, hNsdiff]
              refine exploreSteps_congr G t ?_
              rw [hcompl']
              ext x
              simp only [mem_inter, mem_union]
              constructor
              · rintro ⟨hxS | hxR, hxUN⟩
                · exact absurd (hSN hxS) (mem_sdiff.mp hxUN).2
                · exact ⟨hxR, hxUN⟩
              · rintro ⟨hxR, hxUN⟩
                exact ⟨Or.inr hxR, hxUN⟩
            rw [hexp]
          rw [hEqSum, ← hcardA']
          exact sum_exploreSteps_le G hΔ hp0 hp1 hlam t A' B' hdisj_A'B' hdeg'
        calc ∑ S ∈ N.powerset, bernSub p N S *
                ∑ R ∈ (U \ N).powerset,
                  bernSub p (U \ N) R *
                    (if exploreSteps G (S ∪ R) (t + 1) A B then (1 : ℝ) else 0)
            ≤ ∑ S ∈ N.powerset, bernSub p N S *
                (lam ^ (A.card - 1 + S.card) * ((1 - p + p * lam) ^ (z - 1) / lam) ^ t) :=
              sum_le_sum fun S hS =>
                mul_le_mul_of_nonneg_left (hstep S hS) (bernSub_nonneg hp0 hp1 N S)
          _ = lam ^ (A.card - 1) * ((1 - p + p * lam) ^ (z - 1) / lam) ^ t *
                ∑ S ∈ N.powerset, bernSub p N S * lam ^ S.card := by
              rw [mul_sum]
              refine sum_congr rfl fun S _ => ?_
              rw [pow_add]; ring
          _ = lam ^ (A.card - 1) * ((1 - p + p * lam) ^ (z - 1) / lam) ^ t *
                (1 - p + p * lam) ^ N.card := by
              rw [sum_powerset_bernSub_mul_pow]
          _ ≤ lam ^ (A.card - 1) * ((1 - p + p * lam) ^ (z - 1) / lam) ^ t *
                (1 - p + p * lam) ^ (z - 1) := by
              refine mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hbase_ge hNcard) (by positivity)
          _ = lam ^ A.card * ((1 - p + p * lam) ^ (z - 1) / lam) ^ (t + 1) := by
              have hApos : 1 ≤ A.card := hA.card_pos
              have hpowA : lam ^ A.card = lam ^ (A.card - 1) * lam := by
                conv_lhs => rw [show A.card = (A.card - 1) + 1 by omega, pow_succ]
              rw [hpowA, pow_succ]
              field_simp [hlam_pos.ne']
      · have hzero : ∀ Φ, exploreSteps G Φ (t + 1) A B = false := fun Φ => by
          simp [exploreSteps, hA]
        simp only [hzero, Bool.false_eq_true, ↓reduceIte, mul_zero, sum_const_zero]
        positivity

/-- Soundness invariant: if `v ∈ B ∩ Φ`, `A ∪ (B ∩ Φ) ⊆ openComp G Φ v`, and every `Φ`-neighbor
of `B ∩ Φ` lies in `A ∪ B`, then exploration succeeds for any `t` with
`(B ∩ Φ).card + t ≤ (openComp G Φ v).card`. -/
private theorem exploreSteps_eq_true_of_inv (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder V] (Φ : Finset V) (v : V) (hv : v ∈ Φ) :
    ∀ (t : ℕ) (A B : Finset V),
      Disjoint A B →
      v ∈ B ∩ Φ →
      A ⊆ openComp G Φ v →
      B ∩ Φ ⊆ openComp G Φ v →
      (∀ x ∈ B ∩ Φ, ∀ y ∈ Φ, G.Adj x y → y ∈ A ∪ B) →
      (B ∩ Φ).card + t ≤ (openComp G Φ v).card →
      exploreSteps G Φ t A B = true
  | 0, _, _, _, _, _, _, _, _ => rfl
  | t + 1, A, B, hdisj, hvB, hAcomp, hBcomp, hfront, hcard => by
      have hA : A.Nonempty := by
        by_contra hAempty
        rw [not_nonempty_iff_eq_empty] at hAempty
        have hcomp_sub : openComp G Φ v ⊆ B ∩ Φ := by
          intro y hy
          obtain ⟨_, _, hreach⟩ := mem_openComp.mp hy
          obtain ⟨p⟩ := hreach
          have hwalk : ∀ {u w : (Φ : Set V)} (q : (G.induce (Φ : Set V)).Walk u w),
              u.val ∈ B ∩ Φ → w.val ∈ B ∩ Φ := by
            intro u w q
            induction q with
            | nil => exact id
            | @cons x y z hxy q ih =>
                intro hxB
                have hyAB : y.val ∈ A ∪ B := hfront x.val hxB y.val y.property hxy
                rw [hAempty, empty_union] at hyAB
                exact ih (mem_inter.mpr ⟨hyAB, y.property⟩)
          exact hwalk p hvB
        have hle := card_le_card hcomp_sub
        omega
      simp only [exploreSteps, hA, ↓reduceDIte]
      set a := A.min' hA
      have haA : a ∈ A := min'_mem A hA
      have haΦ : a ∈ Φ := openComp_subset G Φ v (hAcomp haA)
      have haB : a ∉ B := Finset.disjoint_left.mp hdisj haA
      set N := G.neighborFinset a \ (A ∪ B)
      set A' := A.erase a ∪ (N ∩ Φ)
      set B' := insert a B ∪ (N \ Φ)
      have hdisj' : Disjoint A' B' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases mem_union.mp hx1 with hxA | hxN
        · rcases mem_union.mp hx2 with hxB | hxNF
          · rcases mem_insert.mp hxB with rfl | hxB'
            · exact (mem_erase.mp hxA).1 rfl
            · exact Finset.disjoint_left.mp hdisj (mem_of_mem_erase hxA) hxB'
          · exact (mem_sdiff.mp (mem_sdiff.mp hxNF).1).2
              (mem_union_left _ (mem_of_mem_erase hxA))
        · rcases mem_union.mp hx2 with hxB | hxNF
          · rcases mem_insert.mp hxB with rfl | hxB'
            · exact (mem_sdiff.mp (mem_inter.mp hxN).1).2 (mem_union_left _ haA)
            · exact (mem_sdiff.mp (mem_inter.mp hxN).1).2 (mem_union_right _ hxB')
          · exact (mem_sdiff.mp hxNF).2 (mem_inter.mp hxN).2
      have hB'inter : B' ∩ Φ = insert a (B ∩ Φ) := by
        ext x
        simp only [B', mem_inter, mem_union, mem_insert, mem_sdiff]
        constructor
        · rintro ⟨(rfl | hxB) | ⟨_, hnxΦ⟩, hxΦ⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxB, hxΦ⟩
          · exact absurd hxΦ hnxΦ
        · rintro (rfl | ⟨hxB, hxΦ⟩)
          · exact ⟨Or.inl (Or.inl rfl), haΦ⟩
          · exact ⟨Or.inl (Or.inr hxB), hxΦ⟩
      have hA'comp : A' ⊆ openComp G Φ v := by
        intro x hx
        rcases mem_union.mp hx with hxA | hxN
        · exact hAcomp (mem_of_mem_erase hxA)
        · obtain ⟨hxN', hxΦ⟩ := mem_inter.mp hxN
          have hadj : G.Adj a x := (mem_neighborFinset G a x).mp (mem_sdiff.mp hxN').1
          obtain ⟨hvΦ, haΦ', hva⟩ := mem_openComp.mp (hAcomp haA)
          have hstep : (G.induce (Φ : Set V)).Adj ⟨a, haΦ'⟩ ⟨x, hxΦ⟩ := hadj
          exact mem_openComp.mpr ⟨hvΦ, hxΦ, hva.trans hstep.reachable⟩
      have hB'comp : B' ∩ Φ ⊆ openComp G Φ v := by
        rw [hB'inter]
        exact insert_subset (hAcomp haA) hBcomp
      have hfront' : ∀ x ∈ B' ∩ Φ, ∀ y ∈ Φ, G.Adj x y → y ∈ A' ∪ B' := by
        have hunion' : A' ∪ B' = (A ∪ B) ∪ N := by
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [A', B', haA]
          · by_cases hxN : x ∈ N <;> by_cases hxΦ : x ∈ Φ <;> simp [A', B', hxa, hxN, hxΦ]
        rw [hB'inter, hunion']
        intro x hx y hyΦ hxy
        rcases mem_insert.mp hx with rfl | hxB
        · by_cases hyAB : y ∈ A ∪ B
          · exact mem_union_left _ hyAB
          · exact mem_union_right _
              (mem_sdiff.mpr ⟨(mem_neighborFinset G a y).mpr hxy, hyAB⟩)
        · exact mem_union_left _ (hfront x hxB y hyΦ hxy)
      have hcard' : (B' ∩ Φ).card + t ≤ (openComp G Φ v).card := by
        rw [hB'inter, card_insert_of_notMem (fun h => haB (mem_inter.mp h).1)]
        omega
      exact exploreSteps_eq_true_of_inv G Φ v hv t A' B' hdisj'
        (hB'inter ▸ mem_insert_of_mem hvB) hA'comp hB'comp hfront' hcard'

private theorem sum_powerset_insert_ite {V : Type*} [DecidableEq V]
    (p lam c : ℝ) {v : V} {N₀ : Finset V} (hvN₀ : v ∉ N₀) :
    ∑ S₀ ∈ (insert v N₀).powerset, bernSub p (insert v N₀) S₀ *
        (if v ∈ S₀ then lam ^ (S₀.erase v).card * c else 0) =
      p * c * ∑ T ∈ N₀.powerset, bernSub p N₀ T * lam ^ T.card := by
  let M₀ := insert v N₀
  rw [mul_sum]
  have hsum_img : ∑ S₀ ∈ M₀.powerset, bernSub p M₀ S₀ *
        (if v ∈ S₀ then lam ^ (S₀.erase v).card * c else 0) =
      ∑ S₀ ∈ M₀.powerset.filter (fun S₀ => v ∈ S₀),
        bernSub p M₀ S₀ * (lam ^ (S₀.erase v).card * c) := by
    rw [sum_filter]
    refine sum_congr rfl fun S₀ _ => ?_
    split_ifs <;> simp
  rw [hsum_img]
  refine Finset.sum_bij (fun S₀ _ => S₀.erase v) ?_ ?_ ?_ ?_
  · intro S₀ hS₀
    obtain ⟨hS₀M, _⟩ := mem_filter.mp hS₀
    refine mem_powerset.mpr fun x hx => ?_
    obtain ⟨hxv, hxS⟩ := mem_erase.mp hx
    exact (mem_insert.mp (mem_powerset.mp hS₀M hxS)).resolve_left hxv
  · intro S₁ hS₁ S₂ hS₂ heq
    have hv1 := (mem_filter.mp hS₁).2
    have hv2 := (mem_filter.mp hS₂).2
    rw [← insert_erase hv1, ← insert_erase hv2, heq]
  · intro T hT
    have hTN : T ⊆ N₀ := mem_powerset.mp hT
    have hvT : v ∉ T := fun h => hvN₀ (hTN h)
    refine ⟨insert v T, mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_insert v hTN),
      mem_insert_self v T⟩, erase_insert hvT⟩
  · intro S₀ hS₀
    obtain ⟨_, hvS₀⟩ := mem_filter.mp hS₀
    have hcardM : M₀.card = N₀.card + 1 := card_insert_of_notMem hvN₀
    have hcardS : S₀.card = (S₀.erase v).card + 1 := (card_erase_add_one hvS₀).symm
    have hsub : M₀.card - S₀.card = N₀.card - (S₀.erase v).card := by omega
    unfold bernSub
    rw [hsub, hcardS, pow_succ]
    ring

open scoped Classical in
/-- **General exploration tail bound** for any finite graph `G` of maximum degree at most `z`
and any parameter `lam ≥ 1`: under i.i.d. Bernoulli(`p`) site percolation, the probability that
`Φ` contains a connected open subset `C` of size `≥ s` containing `v` is at most
`p * (1 - p + p * lam) ^ z * ((1 - p + p * lam) ^ (z - 1) / lam) ^ (s - 1)`. -/
theorem prob_exists_connectedFinset_mem_subset_le_of_mul_ge_one (G : SimpleGraph V)
    [DecidableRel G.Adj] {z : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ z)
    {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 1 ≤ lam)
    (v : V) {s : ℕ} (hs : 1 ≤ s) :
    ∑ Φ with ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ,
        p ^ Φ.card * (1 - p) ^ (Fintype.card V - Φ.card) ≤
      p * (1 - p + p * lam) ^ z * ((1 - p + p * lam) ^ (z - 1) / lam) ^ (s - 1) := by
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let N₀ := G.neighborFinset v
  let M₀ := insert v N₀
  have hvN₀ : v ∉ N₀ := by simp [N₀]
  have hM₀sub : M₀ ⊆ (univ : Finset V) := subset_univ _
  have hsum_univ :
      ∑ Φ with ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ,
          p ^ Φ.card * (1 - p) ^ (Fintype.card V - Φ.card) =
        ∑ Φ ∈ (univ : Finset V).powerset,
          bernSub p univ Φ *
            (if ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ
              then (1 : ℝ) else 0) := by
    rw [powerset_univ, sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    simp [bernSub]
  rw [hsum_univ, sum_powerset_bernSub_split p hM₀sub]
  have hbase_ge : 1 ≤ 1 - p + p * lam := by nlinarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hφ0 : 0 ≤ (1 - p + p * lam) ^ (z - 1) / lam := by positivity
  have hstep : ∀ S₀ ∈ M₀.powerset,
      ∑ R ∈ ((univ : Finset V) \ M₀).powerset,
          bernSub p (univ \ M₀) R *
            (if ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ S₀ ∪ R
              then (1 : ℝ) else 0) ≤
        if v ∈ S₀ then
          lam ^ (S₀.erase v).card * ((1 - p + p * lam) ^ (z - 1) / lam) ^ (s - 1)
        else 0 := by
    intro S₀ hS₀
    have hS₀M : S₀ ⊆ M₀ := mem_powerset.mp hS₀
    by_cases hvS : v ∈ S₀
    · simp only [hvS, ↓reduceIte]
      set A₀ := S₀.erase v
      set B₀ := insert v (N₀ \ A₀)
      have hA₀N₀ : A₀ ⊆ N₀ := fun x hx => by
        obtain ⟨hxv, hxS⟩ := mem_erase.mp hx
        exact (mem_insert.mp (hS₀M hxS)).resolve_left hxv
      have hdisj₀ : Disjoint A₀ B₀ := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        rcases mem_insert.mp hxB with rfl | hxNA
        · exact (mem_erase.mp hxA).1 rfl
        · exact (mem_sdiff.mp hxNA).2 hxA
      have hunion₀ : A₀ ∪ B₀ = M₀ := by
        ext x
        by_cases hxv : x = v
        · subst hxv; simp [A₀, B₀, M₀]
        · by_cases hxA : x ∈ A₀
          · simp [A₀, B₀, M₀, hxv, hxA, hA₀N₀ hxA]
          · simp [A₀, B₀, M₀, hxv, hxA]
      have hcompl₀ : (A₀ ∪ B₀)ᶜ = univ \ M₀ := by
        rw [hunion₀]; ext x; simp
      have hdeg₀ : ∀ a ∈ A₀, (G.neighborFinset a \ (A₀ ∪ B₀)).card ≤ z - 1 := by
        intro a ha
        have haN₀ : a ∈ N₀ := hA₀N₀ ha
        have hadj : G.Adj v a := (mem_neighborFinset G v a).mp haN₀
        have hv_mem : v ∈ G.neighborFinset a := (mem_neighborFinset G a v).mpr hadj.symm
        have hsub : G.neighborFinset a \ (A₀ ∪ B₀) ⊆ (G.neighborFinset a).erase v := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
          refine mem_erase.mpr ⟨fun hyv => hy2 ?_, hy1⟩
          rw [hyv, hunion₀]; exact mem_insert_self v N₀
        have h1 := card_erase_of_mem hv_mem
        have h2 := hΔ a
        exact (card_le_card hsub).trans (by omega)
      have hle_exp :
          ∑ R ∈ ((univ : Finset V) \ M₀).powerset,
              bernSub p (univ \ M₀) R *
                (if ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ S₀ ∪ R
                  then (1 : ℝ) else 0) ≤
            ∑ R ∈ ((A₀ ∪ B₀)ᶜ).powerset,
              bernSub p (A₀ ∪ B₀)ᶜ R *
                (if exploreSteps G R (s - 1) A₀ B₀ then (1 : ℝ) else 0) := by
        rw [hcompl₀]
        refine sum_le_sum fun R hR => ?_
        refine mul_le_mul_of_nonneg_left ?_ (bernSub_nonneg hp0 hp1 _ R)
        split_ifs with hcond hexp
        · exact le_rfl
        · exfalso
          obtain ⟨C, hCs, hvC, hCconn, hCsub⟩ := hcond
          have hRU : R ⊆ univ \ M₀ := mem_powerset.mp hR
          have hdisjMR : Disjoint M₀ R :=
            Finset.disjoint_left.mpr fun x hxM hxR => (mem_sdiff.mp (hRU hxR)).2 hxM
          have hB₀inter : B₀ ∩ (S₀ ∪ R) = {v} := by
            ext x
            simp only [B₀, mem_inter, mem_union, mem_insert, mem_sdiff, mem_singleton]
            constructor
            · rintro ⟨rfl | ⟨hxN, hnxA⟩, hxS | hxR⟩
              · rfl
              · rfl
              · exfalso
                by_cases hxv : x = v
                · exact hvN₀ (hxv ▸ hxN)
                · exact hnxA (mem_erase.mpr ⟨hxv, hxS⟩)
              · exact absurd hxR (Finset.disjoint_left.mp hdisjMR (mem_insert_of_mem hxN))
            · rintro rfl; exact ⟨Or.inl rfl, Or.inl hvS⟩
          have hA₀comp : A₀ ⊆ openComp G (S₀ ∪ R) v := by
            intro x hx
            have hadj : G.Adj v x := (mem_neighborFinset G v x).mp (hA₀N₀ hx)
            have hvmem : v ∈ S₀ ∪ R := mem_union_left _ hvS
            have hxmem : x ∈ S₀ ∪ R := mem_union_left _ (mem_of_mem_erase hx)
            have hstep' : (G.induce ((S₀ ∪ R : Finset V) : Set V)).Adj ⟨v, hvmem⟩ ⟨x, hxmem⟩ :=
              hadj
            exact mem_openComp.mpr ⟨hvmem, hxmem, hstep'.reachable⟩
          have hB₀comp : B₀ ∩ (S₀ ∪ R) ⊆ openComp G (S₀ ∪ R) v := by
            rw [hB₀inter]
            exact singleton_subset_iff.mpr (self_mem_openComp (mem_union_left _ hvS))
          have hfront₀ : ∀ x ∈ B₀ ∩ (S₀ ∪ R), ∀ y ∈ S₀ ∪ R, G.Adj x y → y ∈ A₀ ∪ B₀ := by
            rw [hB₀inter, hunion₀]
            intro x hx y _ hxy
            rw [mem_singleton.mp hx] at hxy
            exact mem_insert_of_mem ((mem_neighborFinset G v y).mpr hxy)
          have hcomp_ge : s ≤ (openComp G (S₀ ∪ R) v).card :=
            hCs.trans (card_le_card (subset_openComp_of_isConnected hvC hCconn hCsub))
          have hcard₀ : (B₀ ∩ (S₀ ∪ R)).card + (s - 1) ≤ (openComp G (S₀ ∪ R) v).card := by
            rw [hB₀inter, card_singleton]
            omega
          have htrue := exploreSteps_eq_true_of_inv G (S₀ ∪ R) v (mem_union_left _ hvS)
            (s - 1) A₀ B₀ hdisj₀ (hB₀inter ▸ mem_singleton_self v) hA₀comp hB₀comp hfront₀ hcard₀
          have hcongr : exploreSteps G (S₀ ∪ R) (s - 1) A₀ B₀ =
              exploreSteps G R (s - 1) A₀ B₀ := by
            refine exploreSteps_congr G (s - 1) ?_
            rw [hcompl₀]
            ext x
            simp only [mem_inter, mem_union]
            constructor
            · rintro ⟨hxS | hxR, hxU⟩
              · exact absurd (hS₀M hxS) (mem_sdiff.mp hxU).2
              · exact ⟨hxR, hxU⟩
            · rintro ⟨hxR, hxU⟩
              exact ⟨Or.inr hxR, hxU⟩
          rw [hcongr] at htrue
          exact hexp htrue
        · exact zero_le_one
        · exact le_rfl
      exact hle_exp.trans (sum_exploreSteps_le G hΔ hp0 hp1 hlam (s - 1) A₀ B₀ hdisj₀ hdeg₀)
    · simp only [hvS, ↓reduceIte]
      have hzero : ∀ R ∈ ((univ : Finset V) \ M₀).powerset, v ∉ S₀ ∪ R := fun R hR hvSR => by
        rcases mem_union.mp hvSR with h1 | h2
        · exact hvS h1
        · exact (mem_sdiff.mp (mem_powerset.mp hR h2)).2 (mem_insert_self v N₀)
      have hsum0 : ∑ R ∈ ((univ : Finset V) \ M₀).powerset,
          bernSub p (univ \ M₀) R *
            (if ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ S₀ ∪ R
              then (1 : ℝ) else 0) = 0 := by
        refine sum_eq_zero fun R hR => ?_
        have hno : ¬ ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ S₀ ∪ R := by
          rintro ⟨C, _, hvC, _, hCsub⟩
          exact hzero R hR (hCsub hvC)
        simp [hno]
      rw [hsum0]
  have hbound := sum_le_sum fun S₀ hS₀ =>
    mul_le_mul_of_nonneg_left (hstep S₀ hS₀) (bernSub_nonneg hp0 hp1 M₀ S₀)
  refine hbound.trans ?_
  rw [sum_powerset_insert_ite p lam (((1 - p + p * lam) ^ (z - 1) / lam) ^ (s - 1)) hvN₀,
    sum_powerset_bernSub_mul_pow]
  have hN₀le : N₀.card ≤ z := hΔ v
  calc p * ((1 - p + p * lam) ^ (z - 1) / lam) ^ (s - 1) * (1 - p + p * lam) ^ N₀.card
      ≤ p * ((1 - p + p * lam) ^ (z - 1) / lam) ^ (s - 1) * (1 - p + p * lam) ^ z :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase_ge hN₀le) (by positivity)
    _ = p * (1 - p + p * lam) ^ z * ((1 - p + p * lam) ^ (z - 1) / lam) ^ (s - 1) := by ring

open scoped Classical in
/-- **Sharp site-percolation cluster tail** (Kovalev–Pryadko, arXiv:1208.2317v2, Lemma 2):
for every finite graph `G` of maximum degree at most `z ≥ 3`, every `0 ≤ p < (z - 1)⁻¹`,
every vertex `v`, and every `s ≥ 1`, the probability that `Φ` contains an open connected cluster
of size `≥ s` containing `v` is at most
`((1 - p)² (z - 1) / (z - 2)²) * sitePercRate z p ^ s` where `sitePercRate z p < 1`. -/
theorem prob_exists_connectedFinset_mem_subset_le_sitePercRate (G : SimpleGraph V)
    [DecidableRel G.Adj] {z : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (G.neighborFinset v).card ≤ z)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < (((z - 1 : ℕ) : ℝ))⁻¹) (v : V) {s : ℕ} (hs : 1 ≤ s) :
    ∑ Φ with ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ,
        p ^ Φ.card * (1 - p) ^ (Fintype.card V - Φ.card) ≤
      (1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2 * sitePercRate z p ^ s := by
  have hz1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz2 : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz_sub : ((z - 1 : ℕ) : ℝ) - ((z - 2 : ℕ) : ℝ) = 1 := by
    have : (z - 1 : ℕ) = (z - 2 : ℕ) + 1 := by omega
    rw [this]; push_cast; ring
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have hzero : ∑ Φ with ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ,
        (0 : ℝ) ^ Φ.card * (1 - 0) ^ (Fintype.card V - Φ.card) = 0 := by
      refine sum_eq_zero fun Φ hΦ => ?_
      obtain ⟨C, _, hvC, _, hCΦ⟩ := (mem_filter.mp hΦ).2
      have hne : Φ.card ≠ 0 := (card_pos.mpr ⟨v, hCΦ hvC⟩).ne'
      simp [zero_pow hne]
    rw [hzero, sitePercRate_zero, zero_pow (by omega), mul_zero]
  · have hinv_le : (((z - 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hz1]
      exact_mod_cast (show 1 ≤ z - 1 by omega)
    have hp1 : p ≤ 1 := (hp.trans_le hinv_le).le
    have h1p_pos : 0 < 1 - p := sub_pos.2 (hp.trans_le hinv_le)
    let lam : ℝ := (1 - p) / (((z - 2 : ℕ) : ℝ) * p)
    have hlam_gt : 1 < lam := by
      dsimp only [lam]
      rw [one_lt_div (mul_pos hz2 hp_pos)]
      have hlt : p * ((z - 1 : ℕ) : ℝ) < 1 := by
        rwa [← lt_div_iff₀ hz1, one_div]
      nlinarith [hz_sub]
    have hstep :=
      G.prob_exists_connectedFinset_mem_subset_le_of_mul_ge_one hΔ hp0 hp1 hlam_gt.le v hs
    have hbase : 1 - p + p * lam = (1 - p) * (((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ)) := by
      dsimp only [lam]
      field_simp [hp_pos.ne', hz2.ne']
      nlinarith [hz_sub]
    have hφ_eq : (1 - p + p * lam) ^ (z - 1) / lam = sitePercRate z p := by
      rw [hbase]
      dsimp only [lam]
      unfold sitePercRate fglK
      have h1eq : (1 : ℝ) + 1 / ((z - 2 : ℕ) : ℝ) = ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) := by
        field_simp [hz2.ne']
        linarith [hz_sub]
      rw [h1eq, mul_pow, div_pow, div_pow]
      have hzpow : z - 1 = (z - 2) + 1 := by omega
      rw [hzpow, pow_succ, pow_succ, pow_succ]
      field_simp [hp_pos.ne', h1p_pos.ne', hz2.ne', hz1.ne']
    have hpref_eq : p * (1 - p + p * lam) ^ z =
        (1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2 * sitePercRate z p := by
      rw [hbase]
      unfold sitePercRate fglK
      have h1eq : (1 : ℝ) + 1 / ((z - 2 : ℕ) : ℝ) = ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) := by
        field_simp [hz2.ne']
        linarith [hz_sub]
      rw [h1eq, mul_pow, div_pow, div_pow]
      have hzpow : (z - 2) + 2 = z := by omega
      have hp1z : (1 - p) ^ z = (1 - p) ^ (z - 2) * (1 - p) ^ 2 := by rw [← pow_add, hzpow]
      have hp2z : ((z - 1 : ℕ) : ℝ) ^ z = ((z - 1 : ℕ) : ℝ) ^ (z - 2) * ((z - 1 : ℕ) : ℝ) ^ 2 := by
        rw [← pow_add, hzpow]
      have hp3z : ((z - 2 : ℕ) : ℝ) ^ z = ((z - 2 : ℕ) : ℝ) ^ (z - 2) * ((z - 2 : ℕ) : ℝ) ^ 2 := by
        rw [← pow_add, hzpow]
      rw [hp1z, hp2z, hp3z]
      field_simp [hp_pos.ne', h1p_pos.ne', hz2.ne', hz1.ne']
    refine hstep.trans_eq ?_
    rw [hφ_eq, hpref_eq, mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]

open scoped Classical in
/-- **Union bound over all open connected clusters of size at least `d`** at the sharp
site-percolation threshold `p < (z - 1)⁻¹` (`z ≥ 3`, `d ≥ 1`). -/
theorem prob_exists_connectedFinset_subset_le_sitePercRate (G : SimpleGraph V) [DecidableRel G.Adj]
    {z d : ℕ} (hz : 3 ≤ z) (hd1 : 1 ≤ d) (hΔ : ∀ v, (G.neighborFinset v).card ≤ z)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < (((z - 1 : ℕ) : ℝ))⁻¹) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C ⊆ Φ,
        p ^ Φ.card * (1 - p) ^ (Fintype.card V - Φ.card) ≤
      (Fintype.card V : ℝ) *
        ((1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2) * sitePercRate z p ^ d := by
  have hz1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hp1 : p ≤ 1 := (hp.trans_le (by
    rw [inv_le_one₀ hz1]; exact_mod_cast (show 1 ≤ z - 1 by omega))).le
  have hsub : (univ.filter fun Φ : Finset V =>
        ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C ⊆ Φ) ⊆
      univ.biUnion fun v : V =>
        univ.filter fun Φ : Finset V =>
          ∃ C : Finset V, d ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ := by
    intro Φ hΦ
    obtain ⟨C, hCd, hCconn, hCΦ⟩ := (mem_filter.mp hΦ).2
    have hCne : C.Nonempty := card_pos.mp (by omega)
    obtain ⟨v, hvC⟩ := hCne
    exact mem_biUnion.mpr ⟨v, mem_univ v, mem_filter.mpr ⟨mem_univ Φ, C, hCd, hvC, hCconn, hCΦ⟩⟩
  have hw0 : ∀ Φ : Finset V, 0 ≤ p ^ Φ.card * (1 - p) ^ (Fintype.card V - Φ.card) := fun Φ =>
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)
  calc ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C ⊆ Φ,
          p ^ Φ.card * (1 - p) ^ (Fintype.card V - Φ.card)
      ≤ ∑ Φ ∈ univ.biUnion (fun v : V =>
            univ.filter fun Φ : Finset V =>
              ∃ C : Finset V, d ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ),
          p ^ Φ.card * (1 - p) ^ (Fintype.card V - Φ.card) :=
        sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => hw0 Φ
    _ ≤ ∑ v : V,
          ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ,
            p ^ Φ.card * (1 - p) ^ (Fintype.card V - Φ.card) :=
        sum_biUnion_le_sum_of_nonneg univ _ _ hw0
    _ ≤ ∑ _v : V,
          ((1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2 * sitePercRate z p ^ d) :=
        sum_le_sum fun v _ =>
          G.prob_exists_connectedFinset_mem_subset_le_sitePercRate hz hΔ hp0 hp v hd1
    _ = (Fintype.card V : ℝ) *
          ((1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2) * sitePercRate z p ^ d := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

open scoped Classical in
/-- **Degree-2 site-percolation cluster tail**: for maximum degree at most `2` and `0 ≤ p < 1`,
taking `lam = 2` yields exponential decay at rate `(1 + p) / 2 < 1`. -/
theorem prob_exists_connectedFinset_mem_subset_le_degTwo (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ 2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (v : V) {s : ℕ} (hs : 1 ≤ s) :
    ∑ Φ with ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ,
        p ^ Φ.card * (1 - p) ^ (Fintype.card V - Φ.card) ≤
      p * (1 + p) ^ 2 * ((1 + p) / 2) ^ (s - 1) := by
  have h := G.prob_exists_connectedFinset_mem_subset_le_of_mul_ge_one hΔ hp0 hp1.le
    (by norm_num : (1 : ℝ) ≤ 2) v hs
  have h1 : 1 - p + p * (2 : ℝ) = 1 + p := by ring
  simpa [h1] using h

open scoped Classical in
/-- **Unified sharp site-percolation threshold** for every `z ≥ 2` and `0 ≤ p < (z - 1)⁻¹`:
there exist constants `C ≥ 0` and `0 ≤ ρ < 1` (depending only on `z` and `p`, independent of `G`
and `|V|`) such that for every finite graph `G` of max degree `≤ z`, every vertex `v`, and every
`s ≥ 1`, the probability that `Φ` contains an open connected cluster of size `≥ s` containing `v`
is at most `C * ρ ^ s`. -/
theorem exists_sitePerc_lt_one_of_lt_inv_pred {z : ℕ} (hz : 2 ≤ z) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < (((z - 1 : ℕ) : ℝ))⁻¹) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, (G.neighborFinset v).card ≤ z) → ∀ (v : V) {s : ℕ}, 1 ≤ s →
          ∑ Φ with ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ,
            p ^ Φ.card * (1 - p) ^ (Fintype.card V - Φ.card) ≤ C * ρ ^ s := by
  rcases eq_or_lt_of_le hz with rfl | hz3
  · have hp1 : p < 1 := by simpa using hp
    refine ⟨2 * p * (1 + p), (1 + p) / 2, by positivity, by positivity, by linarith, ?_⟩
    intro V _ _ G _ hΔ v s hs
    refine (G.prob_exists_connectedFinset_mem_subset_le_degTwo hΔ hp0 hp1 v hs).trans_eq ?_
    have hpow : ((1 + p) / 2) ^ s = ((1 + p) / 2) * ((1 + p) / 2) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    rw [hpow]; ring
  · have hz3' : 3 ≤ z := hz3
    have hz1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hp1 : p ≤ 1 := (hp.trans_le (by
      rw [inv_le_one₀ hz1]; exact_mod_cast (show 1 ≤ z - 1 by omega))).le
    refine ⟨(1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2,
      sitePercRate z p, by positivity, sitePercRate_nonneg hz3' hp0 hp1,
      sitePercRate_lt_one hz3' hp0 hp, ?_⟩
    intro V _ _ G _ hΔ v s hs
    exact G.prob_exists_connectedFinset_mem_subset_le_sitePercRate hz3' hΔ hp0 hp v hs

end Exploration

end SimpleGraph

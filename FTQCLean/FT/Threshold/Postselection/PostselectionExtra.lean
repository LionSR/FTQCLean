/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Postselection.PostselectionLimits
import FTQCLean.FT.Threshold.Postselection.PostselectionGap
import FTQCLean.FT.Counting.Peierls

/-!
# Postselection under local stochastic noise: independent-background amplification, conditional
gap threshold, and Knill's full-postselection separation

This module completes the formalization of all remaining analytic results from
`docs/new-results/postselection-local-stochastic.tex` (on Aliferis–Gottesman–Preskill,
quant-ph/0703264; Knill, quant-ph/0410199):

* **Remark after Theorem `thm:amp`** (`sum_filter_faultWeight_no_singleton_in_disjoint`,
  `postselection_amplification_independent_background`): for `K` pairwise disjoint `N`-location
  gadgets under independent noise of rate `q = p / 2`, the probability that no gadget suffers
  exactly one fault equals `(1 - N q (1 - q)^{N - 1})^K ≤ exp(-K N q (1 - q)^{N - 1})`, yielding
  the explicit conditional failure bound
  `Pr_w(bad | accept) ≥ 1 / (1 + 2 exp(-K N (p/2) (1 - p/2)^{N - 1}) / p^{|B|})`.
* **Theorem `thm:gap`, item 3** (`Decoder.prob_fail_cond_gapAccepts_le`): conditional logical
  failure probability `Pr(fail | accept) ≤ p^{g/2} B / (1 - R)` whenever `R = p^{-(g-1)/2} B < 1`.
* **Corollary of Theorem `thm:gap`** (`Decoder.prob_gapAccepts_proportional_bounds`): for a
  proportional gap `g = ⌊α d⌋` (`0 ≤ α < 1`) and `p < p_α := (2 e Δ)^{-2 / (1 - α)}`, explicit
  exponential bounds for both `Pr(reject)` (base `2 e Δ p^{(1 - α) / 2} < 1`) and
  `Pr(fail | accept)` (base `2 e Δ p^{(1 + α) / 2}`, effective distance `(1 + α) d`).
* **R4 Proposition** (`fullPostselection_threshold_zero_vs_standard_positive`): on any
  bounded-degree code family of distance `d_n ≥ 2` detecting single faults with growing block
  length and `|ι_n| r^{d_n} → 0` for all `r < 1`, full (zero-syndrome) postselection has
  conditional error `1` at every `0 < p < 1` under some local stochastic law (threshold `0`),
  whereas standard minimum-weight decoding achieves arbitrarily small logical failure at every
  `0 ≤ p < (2 e Δ)^{-2}` under every local stochastic law (positive threshold `≥ (2 e Δ)^{-2}`).
-/

open Finset Filter
open scoped Topology Matrix

/-! ### Independent-background amplification (Remark after Theorem `thm:amp`) -/

namespace FTQCLean.Postselection

section IndependentBackground

/-- On a single region `R`, the restricted independent-noise sum over all subsets `A ⊆ R` equals
`1`. -/
private lemma sum_powerset_subWeight {Loc : Type*} (R : Finset Loc) (q : ℝ) :
    ∑ A ∈ R.powerset, q ^ A.card * (1 - q) ^ (R.card - A.card) = 1 := by
  classical
  have h2 : ∑ A ∈ R.powerset, (∏ _ ∈ A, q) * (∏ _ ∈ R \ A, (1 - q)) =
      ∏ _ ∈ R, (q + (1 - q)) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun A hA B hB h => by
          have haA : a ∉ A := fun h' => ha (Finset.mem_powerset.mp hA h')
          have haB : a ∉ B := fun h' => ha (Finset.mem_powerset.mp hB h')
          exact Finset.erase_insert haA ▸ Finset.erase_insert haB ▸ congrArg (·.erase a) h)]
        have hleft : ∑ A ∈ s.powerset, (∏ _ ∈ A, q) * (∏ _ ∈ insert a s \ A, (1 - q)) =
            (1 - q) * ∑ A ∈ s.powerset, (∏ _ ∈ A, q) * (∏ _ ∈ s \ A, (1 - q)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA => ?_
          have haA : a ∉ A := fun h' => ha (Finset.mem_powerset.mp hA h')
          have hsdiff : insert a s \ A = insert a (s \ A) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxs, hna⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxs, hna⟩
            · rintro (rfl | ⟨hxs, hna⟩)
              · exact ⟨Or.inl rfl, haA⟩
              · exact ⟨Or.inr hxs, hna⟩
          rw [hsdiff, Finset.prod_insert (by simp [ha]), mul_left_comm]
        have hright : ∑ A ∈ s.powerset,
              (∏ _ ∈ insert a A, q) * (∏ _ ∈ insert a s \ insert a A, (1 - q)) =
            q * ∑ A ∈ s.powerset, (∏ _ ∈ A, q) * (∏ _ ∈ s \ A, (1 - q)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA => ?_
          have haA : a ∉ A := fun h' => ha (Finset.mem_powerset.mp hA h')
          have hsdiff : insert a s \ insert a A = s \ A := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxs, hna⟩
              · exact absurd (Or.inl rfl) hna
              · exact ⟨hxs, fun h => hna (Or.inr h)⟩
            · rintro ⟨hxs, hna⟩
              refine ⟨Or.inr hxs, ?_⟩
              rintro (rfl | h)
              · exact ha hxs
              · exact hna h
          rw [hsdiff, Finset.prod_insert haA, mul_assoc]
        rw [hleft, hright, ← add_mul, add_comm (1 - q) q]
      · rw [Finset.disjoint_left]
        intro A hA hA'
        rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
  have h1 : ∀ A ∈ R.powerset,
      q ^ A.card * (1 - q) ^ (R.card - A.card) =
        (∏ _ ∈ A, q) * (∏ _ ∈ R \ A, (1 - q)) := fun A hA => by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hA)]
  rw [Finset.sum_congr rfl h1, h2]
  simp

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-- Factorization of `faultWeight (fun _ => q)` over a disjoint subset `R` and its complement:
for any predicate `P` depending only on `Φ \ R` and any predicate `Q` depending only on `Φ ∩ R`,
the filtered sum factorizes cleanly. -/
private lemma sum_filter_faultWeight_split (R : Finset Loc) (q : ℝ)
    (P Q : Finset Loc → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ Φ : Finset Loc with P (Φ \ R) ∧ Q (Φ ∩ R), faultWeight (fun _ => q) Φ) =
      (∑ B ∈ Rᶜ.powerset with P B, q ^ B.card * (1 - q) ^ (Rᶜ.card - B.card)) *
        (∑ A ∈ R.powerset with Q A, q ^ A.card * (1 - q) ^ (R.card - A.card)) := by
  let split : Finset Loc → Finset Loc × Finset Loc := fun Φ => (Φ \ R, Φ ∩ R)
  let unsplit : Finset Loc × Finset Loc → Finset Loc := fun p => p.fst ∪ p.snd
  have hbij :
      ∑ Φ ∈ Finset.univ.filter (fun Φ => P (Φ \ R) ∧ Q (Φ ∩ R)), faultWeight (fun _ => q) Φ =
        ∑ p ∈ (Rᶜ.powerset.filter P) ×ˢ (R.powerset.filter Q),
          (q ^ p.fst.card * (1 - q) ^ (Rᶜ.card - p.fst.card)) *
            (q ^ p.snd.card * (1 - q) ^ (R.card - p.snd.card)) := by
    refine Finset.sum_nbij' split unsplit ?_ ?_ ?_ ?_ ?_
    · intro Φ hΦ
      obtain ⟨hP, hQ⟩ := (Finset.mem_filter.mp hΦ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hP⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hQ⟩⟩
      intro x hx
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hsub1 : p.fst ⊆ Rᶜ := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
      have hsub2 : p.snd ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
      have hdisj : Disjoint p.fst R := Finset.disjoint_right.mpr fun x hxR hx1 =>
        (Finset.mem_compl.mp (hsub1 hx1)) hxR
      have hsdiff : (p.fst ∪ p.snd) \ R = p.fst := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hxR⟩
          · exact h1
          · exact absurd (hsub2 h2) hxR
        · intro h1; exact ⟨Or.inl h1, Finset.disjoint_left.mp hdisj h1⟩
      have hinter : (p.fst ∪ p.snd) ∩ R = p.snd := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hxR⟩
          · exact absurd hxR (Finset.disjoint_left.mp hdisj h1)
          · exact h2
        · intro h2; exact ⟨Or.inr h2, hsub2 h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp only [unsplit, hsdiff, hinter]; exact ⟨(Finset.mem_filter.mp hp1).2,
          (Finset.mem_filter.mp hp2).2⟩⟩
    · intro Φ _
      simp only [split, unsplit]
      exact Finset.sdiff_union_inter Φ R
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hsub1 : p.fst ⊆ Rᶜ := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
      have hsub2 : p.snd ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
      have hdisj : Disjoint p.fst R := Finset.disjoint_right.mpr fun x hxR hx1 =>
        (Finset.mem_compl.mp (hsub1 hx1)) hxR
      apply Prod.ext
      · ext x; simp only [split, unsplit, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hxR⟩
          · exact h1
          · exact absurd (hsub2 h2) hxR
        · intro h1; exact ⟨Or.inl h1, Finset.disjoint_left.mp hdisj h1⟩
      · ext x; simp only [split, unsplit, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hxR⟩
          · exact absurd hxR (Finset.disjoint_left.mp hdisj h1)
          · exact h2
        · intro h2; exact ⟨Or.inr h2, hsub2 h2⟩
    · intro Φ _
      rw [faultWeight_eq_pow]
      have hpart : Φ.card = (Φ \ R).card + (Φ ∩ R).card :=
        (Finset.card_sdiff_add_card_inter Φ R).symm
      have htot : Fintype.card Loc = Rᶜ.card + R.card := by
        rw [Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ R)]
      have hle1 : (Φ \ R).card ≤ Rᶜ.card := by
        refine Finset.card_le_card fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      have hle2 : (Φ ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
      have hcpart : Fintype.card Loc - Φ.card =
          (Rᶜ.card - (Φ \ R).card) + (R.card - (Φ ∩ R).card) := by omega
      rw [hcpart, hpart, pow_add, pow_add]
      simp only [split]
      ring
  rw [hbij, Finset.sum_product]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- For pairwise disjoint gadgets `G : ι → Finset Loc`, under independent noise of rate `q`, the
probability that no gadget in `I : Finset ι` has fault weight `1` equals
`∏ i ∈ I, (1 - #(G i) * q * (1 - q) ^ (#(G i) - 1))`. -/
theorem sum_filter_faultWeight_no_singleton_in_disjoint {ι : Type*}
    (I : Finset ι) (G : ι → Finset Loc)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (G i) (G j)) (q : ℝ) :
    (∑ Φ : Finset Loc with ∀ i ∈ I, (Φ ∩ G i).card ≠ 1, faultWeight (fun _ => q) Φ) =
      ∏ i ∈ I, (1 - ((G i).card : ℝ) * q * (1 - q) ^ ((G i).card - 1)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [sum_faultWeight]
  | @insert k s hk ih =>
    have hdisj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (G i) (G j) := fun i hi j hj hij =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hdisj_k : ∀ i ∈ s, Disjoint (G k) (G i) := fun i hi =>
      hdisj k (Finset.mem_insert_self k s) i (Finset.mem_insert_of_mem hi) (fun h => hk (h ▸ hi))
    have hiff : ∀ Φ : Finset Loc,
        (∀ i ∈ insert k s, (Φ ∩ G i).card ≠ 1) ↔
          (∀ i ∈ s, ((Φ \ G k) ∩ G i).card ≠ 1) ∧ (Φ ∩ G k).card ≠ 1 := fun Φ => by
      constructor
      · intro h
        refine ⟨fun i hi => ?_, h k (Finset.mem_insert_self k s)⟩
        have hEq : (Φ \ G k) ∩ G i = Φ ∩ G i := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨hxΦ, _⟩, hxi⟩ => ⟨hxΦ, hxi⟩,
            fun ⟨hxΦ, hxi⟩ => ⟨⟨hxΦ, Finset.disjoint_right.mp (hdisj_k i hi) hxi⟩, hxi⟩⟩
        rw [hEq]; exact h i (Finset.mem_insert_of_mem hi)
      · rintro ⟨hs, hk'⟩ i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hk'
        · have hEq : (Φ \ G k) ∩ G i = Φ ∩ G i := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
            exact ⟨fun ⟨⟨hxΦ, _⟩, hxi⟩ => ⟨hxΦ, hxi⟩,
              fun ⟨hxΦ, hxi⟩ => ⟨⟨hxΦ, Finset.disjoint_right.mp (hdisj_k i his) hxi⟩, hxi⟩⟩
          rw [← hEq]; exact hs i his
    have hfilt : (Finset.univ.filter fun Φ : Finset Loc => ∀ i ∈ insert k s, (Φ ∩ G i).card ≠ 1) =
        Finset.univ.filter fun Φ : Finset Loc =>
          (∀ i ∈ s, ((Φ \ G k) ∩ G i).card ≠ 1) ∧ (Φ ∩ G k).card ≠ 1 := by
      ext Φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
    rw [hfilt, sum_filter_faultWeight_split (G k) q
      (fun B => ∀ i ∈ s, (B ∩ G i).card ≠ 1) (fun A => A.card ≠ 1)]
    have hsingle : (∑ A ∈ (G k).powerset with A.card ≠ 1,
        q ^ A.card * (1 - q) ^ ((G k).card - A.card)) =
        1 - ((G k).card : ℝ) * q * (1 - q) ^ ((G k).card - 1) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (G k).powerset
        (fun A : Finset Loc => A.card = 1)
        (fun A => q ^ A.card * (1 - q) ^ ((G k).card - A.card))
      rw [sum_powerset_subWeight] at hsplit
      have hcard1 : (∑ A ∈ (G k).powerset with A.card = 1,
          q ^ A.card * (1 - q) ^ ((G k).card - A.card)) =
          ((G k).card : ℝ) * q * (1 - q) ^ ((G k).card - 1) := by
        have hEq : (G k).powerset.filter (fun A => A.card = 1) = (G k).powersetCard 1 := by
          ext A; simp [Finset.mem_powersetCard]
        rw [hEq]
        have hconst : ∀ A ∈ (G k).powersetCard 1,
            q ^ A.card * (1 - q) ^ ((G k).card - A.card) =
              q * (1 - q) ^ ((G k).card - 1) := fun A hA => by
          rw [(Finset.mem_powersetCard.mp hA).2, pow_one]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          Nat.choose_one_right, nsmul_eq_mul]
        ring
      linarith
    have hrest : (∑ B ∈ (G k)ᶜ.powerset with ∀ i ∈ s, (B ∩ G i).card ≠ 1,
        q ^ B.card * (1 - q) ^ ((G k)ᶜ.card - B.card)) =
        ∑ Φ : Finset Loc with ∀ i ∈ s, (Φ ∩ G i).card ≠ 1, faultWeight (fun _ => q) Φ := by
      have h1 := sum_filter_faultWeight_split (G k) q
        (fun B => ∀ i ∈ s, (B ∩ G i).card ≠ 1) (fun _ => True)
      have htr : (∑ A ∈ (G k).powerset with True,
          q ^ A.card * (1 - q) ^ ((G k).card - A.card)) = 1 := by
        simp [sum_powerset_subWeight]
      rw [htr, mul_one] at h1
      rw [← h1]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      refine forall₂_congr fun i hi => ?_
      have hEq : (Φ \ G k) ∩ G i = Φ ∩ G i := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨hxΦ, _⟩, hxi⟩ => ⟨hxΦ, hxi⟩,
          fun ⟨hxΦ, hxi⟩ => ⟨⟨hxΦ, Finset.disjoint_right.mp (hdisj_k i hi) hxi⟩, hxi⟩⟩
      rw [hEq]
    rw [hsingle, hrest, ih hdisj_s, Finset.prod_insert hk, mul_comm]

/-- **Remark after Theorem `thm:amp` (Independent background with `K` gadgets)**
(`docs/new-results/postselection-local-stochastic.tex`): let `B` be an accepted bad fault path
and `G : Fin K → Finset Loc` be `K` pairwise disjoint gadgets of `N` locations each, such that
every accepted run has no gadget with exact fault weight `1`. Then for `0 < p ≤ 1`, the burst
law `w := burstLaw B (p ^ #B / 2) (faultWeight (fun _ => p / 2))` is local stochastic of rate
`p`, has strictly positive acceptance probability, and satisfies
`1 / (1 + 2 * exp (-K N (p / 2) (1 - p / 2) ^ (N - 1)) / p ^ #B) ≤ Pr_w(bad | accept)`. -/
theorem postselection_amplification_independent_background
    (accept bad : Finset Loc → Prop) [DecidablePred accept] [DecidablePred bad]
    {B : Finset Loc} (hB : accept B ∧ bad B)
    {K N : ℕ} (G : Fin K → Finset Loc)
    (hdisj : ∀ i j : Fin K, i ≠ j → Disjoint (G i) (G j))
    (hcard : ∀ i : Fin K, (G i).card = N)
    (hacc : ∀ Φ, accept Φ → ∀ i : Fin K, (Φ ∩ G i).card ≠ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let q := p / 2
    let lam := p ^ #B / 2
    let w := burstLaw B lam (faultWeight (fun _ => q))
    let aBound := Real.exp (-((K : ℝ) * (N : ℝ) * q * (1 - q) ^ (N - 1)))
    IsLocalStochastic w (fun _ => p) ∧
      0 < ∑ Φ with accept Φ, w Φ ∧
      (1 : ℝ) / (1 + 2 * aBound / p ^ #B) ≤
        (∑ Φ with accept Φ ∧ bad Φ, w Φ) / (∑ Φ with accept Φ, w Φ) := by
  intro q lam w aBound
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by simp only [q]; linarith
  have hw₂ : IsLocalStochastic (faultWeight (fun _ : Loc => q)) (fun _ : Loc => p / 2) :=
    isLocalStochastic_faultWeight (fun _ => hq0) (fun _ => hq1)
  obtain ⟨hls, hX, -, hamp⟩ := postselection_amplification accept bad hB hp0.le hp1 hw₂
  set a := ∑ Φ with accept Φ, faultWeight (fun _ => q) Φ
  have ha_le : a ≤ aBound := by
    have hsub : a ≤ ∑ Φ : Finset Loc with ∀ i ∈ (Finset.univ : Finset (Fin K)), (Φ ∩ G i).card ≠ 1,
        faultWeight (fun _ => q) Φ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun Φ hΦ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i _ => hacc Φ (Finset.mem_filter.mp hΦ).2 i⟩)
        (fun Φ _ _ => faultWeight_nonneg (fun _ => hq0) (fun _ => hq1) Φ)
    have heval := sum_filter_faultWeight_no_singleton_in_disjoint Finset.univ G
      (fun i _ j _ hij => hdisj i j hij) q
    have hsub : a ≤ ∏ i : Fin K, (1 - ((G i).card : ℝ) * q * (1 - q) ^ ((G i).card - 1)) := by
      refine hsub.trans_eq ?_
      rw [← heval]
      exact Finset.sum_congr (by ext Φ; simp) (fun _ _ => rfl)
    have hprod : (∏ i : Fin K, (1 - ((G i).card : ℝ) * q * (1 - q) ^ ((G i).card - 1))) =
        (1 - (N : ℝ) * q * (1 - q) ^ (N - 1)) ^ K := by
      simp [hcard]
    rw [hprod] at hsub
    have hbase_nn : 0 ≤ 1 - (N : ℝ) * q * (1 - q) ^ (N - 1) := by
      by_cases hN : N = 0
      · simp [hN]
      · have h1 := sum_powerset_subWeight (Loc := Fin N) (Finset.univ : Finset (Fin N)) q
        have hpart : (N : ℝ) * q * (1 - q) ^ (N - 1) ≤ 1 := by
          have hsub1 : (Finset.univ : Finset (Fin N)).powersetCard 1 ⊆
              (Finset.univ : Finset (Fin N)).powerset := by
            intro A hA; exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub1
            (f := fun A => q ^ A.card * (1 - q) ^ (N - A.card))
            (fun A _ _ => mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _))
          have hcard1 : ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard 1,
              q ^ A.card * (1 - q) ^ (N - A.card) = (N : ℝ) * q * (1 - q) ^ (N - 1) := by
            have hc : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard 1,
                q ^ A.card * (1 - q) ^ (N - A.card) = q * (1 - q) ^ (N - 1) := fun A hA => by
              rw [(Finset.mem_powersetCard.mp hA).2, pow_one]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, Nat.choose_one_right, nsmul_eq_mul]
            ring
          have htot : ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset,
              q ^ A.card * (1 - q) ^ (N - A.card) = 1 := by
            simpa [Finset.card_univ, Fintype.card_fin] using h1
          linarith
        linarith
    have hexp : (1 - (N : ℝ) * q * (1 - q) ^ (N - 1)) ^ K ≤ aBound := by
      have h1 : 1 - (N : ℝ) * q * (1 - q) ^ (N - 1) ≤
          Real.exp (-((N : ℝ) * q * (1 - q) ^ (N - 1))) := by
        have := Real.add_one_le_exp (-((N : ℝ) * q * (1 - q) ^ (N - 1)))
        linarith
      calc (1 - (N : ℝ) * q * (1 - q) ^ (N - 1)) ^ K
          ≤ (Real.exp (-((N : ℝ) * q * (1 - q) ^ (N - 1)))) ^ K :=
            pow_le_pow_left₀ hbase_nn h1 K
        _ = Real.exp ((K : ℝ) * (-((N : ℝ) * q * (1 - q) ^ (N - 1)))) :=
            (Real.exp_natCast_mul K _).symm
        _ = aBound := by simp only [aBound]; congr 1; ring
    exact hsub.trans hexp
  have hlam_pos : 0 < lam := by positivity
  have hAcc_ge : lam ≤ ∑ Φ with accept Φ, w Φ :=
    hX.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun Φ hΦ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hΦ).2.1⟩)
      (fun Φ _ _ => hls.nonneg Φ))
  have hAcc_pos : 0 < ∑ Φ with accept Φ, w Φ := lt_of_lt_of_le hlam_pos hAcc_ge
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun Φ _ =>
    faultWeight_nonneg (fun _ => hq0) (fun _ => hq1) Φ
  have hAB_pos : 0 < aBound := Real.exp_pos _
  refine ⟨hls, hAcc_pos, ?_⟩
  have h1 : lam / (lam + a) ≤ (∑ Φ with accept Φ ∧ bad Φ, w Φ) / (∑ Φ with accept Φ, w Φ) := by
    rw [div_le_div_iff₀ (by linarith) hAcc_pos, mul_comm _ (lam + a)]
    exact hamp
  have h2 : (1 : ℝ) / (1 + 2 * aBound / p ^ #B) = lam / (lam + aBound) := by
    have hpB : p ^ #B ≠ 0 := (pow_pos hp0 #B).ne'
    simp only [lam]
    field_simp [hpB]
  have h3 : lam / (lam + aBound) ≤ lam / (lam + a) :=
    div_le_div_of_nonneg_left hlam_pos.le (by linarith) (by linarith)
  exact h2.symm ▸ h3.trans h1

end IndependentBackground

end FTQCLean.Postselection

/-! ### Conditional and proportional-gap threshold (Theorem `thm:gap` item 3 & Corollary) -/

namespace Decoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

open scoped Classical in
/-- **Theorem `thm:gap`, item 3 (conditional failure probability of gap postselection)**
(`docs/new-results/postselection-local-stochastic.tex`): for a minimum-weight decoder on a
distance problem of distance `d ≥ 1` and adjacency degree `≤ Δ` (`Δ ≥ 1`), under local
stochastic noise of rate `p > 0` with `x = 2 e Δ √p < 1`, setting
`B = (|Λ| / (e Δ)) x^d / (1 - x)` and `R = p^{-(g - 1) / 2} B`: whenever `R < 1`,
`1 - R ≤ Pr(accept)` and `Pr(fail | accept) ≤ p^{g / 2} B / (1 - R)`. -/
theorem prob_fail_cond_gapAccepts_le {dec : Decoder P} (hmin : dec.IsMinWeight) {Δ d g : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 < p)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1)
    (hR : p ^ (-(((g : ℝ) - 1) / 2)) *
      ((#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) < 1) :
    let B := (#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
      (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
      (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)
    let R := p ^ (-(((g : ℝ) - 1) / 2)) * B
    1 - R ≤ ∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ ∧
      (∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)) ∧
          P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ) /
        (∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ) ≤
      p ^ ((g : ℝ) / 2) * B / (1 - R) := by
  intro B R
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hpow_eq : Real.sqrt p ^ g = p ^ ((g : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    congr 1; ring
  have hratio_eq : Real.sqrt p / Real.sqrt p ^ g = p ^ (-(((g : ℝ) - 1) / 2)) := by
    rw [hpow_eq, Real.sqrt_eq_rpow, ← Real.rpow_sub hp0]
    congr 1; ring
  have hfail := prob_gapAccepted_fail_le (g := g) hmin.1 hΔ hΔ1 hd hd1 h hp0.le hr
  have hrej0 := prob_not_gapAccepts_le (g := g) hmin hΔ hΔ1 hd hd1 h hp0.le hr
  have hrej : (∑ Φ with ¬ P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ) ≤ R := by
    have hdiv := (le_div_iff₀' (pow_pos hsqrt_pos g)).mpr hrej0
    have hR' : Real.sqrt p * B / Real.sqrt p ^ g = R := by
      rw [mul_div_right_comm, hratio_eq]
    exact hdiv.trans_eq hR'
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun Φ : Finset ι => P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ))) w
  rw [h.sum_eq_one] at hsplit
  have hacc : 1 - R ≤ ∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ := by
    linarith
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR
  have hacc_pos : 0 < ∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ :=
    lt_of_lt_of_le h1R_pos hacc
  have hnum_nn : 0 ≤ ∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)) ∧
      P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ :=
    Finset.sum_nonneg fun Φ _ => h.nonneg Φ
  refine ⟨hacc, ?_⟩
  rw [hpow_eq] at hfail
  calc (∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)) ∧
          P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ) /
        (∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ)
      ≤ (p ^ ((g : ℝ) / 2) * B) /
          (∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ) :=
        div_le_div_of_nonneg_right hfail hacc_pos.le
    _ ≤ p ^ ((g : ℝ) / 2) * B / (1 - R) :=
        div_le_div_of_nonneg_left (hnum_nn.trans hfail) h1R_pos hacc

open scoped Classical in
/-- **Corollary of Theorem `thm:gap` (proportional gap `g = ⌊α d⌋`)**
(`docs/new-results/postselection-local-stochastic.tex`): for `0 ≤ α < 1`, `g = ⌊α d⌋`,
`0 < p < (2 e Δ)^{-2 / (1 - α)}`, setting `x = 2 e Δ √p`, we have `x < 1`,
`2 e Δ p^{(1 - α) / 2} < 1`,
`Pr(reject) ≤ R_α := (|Λ| √p / (e Δ (1 - x))) (2 e Δ p^{(1 - α) / 2})^d`, and whenever
`R_α < 1`,
`Pr(fail | accept) ≤ (|Λ| / (e Δ (1 - x) (1 - R_α) √p)) (2 e Δ p^{(1 + α) / 2})^d`
(effective distance `(1 + α) d`). -/
theorem prob_gapAccepts_proportional_bounds {dec : Decoder P} (hmin : dec.IsMinWeight)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p α : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 < p) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hpα : p < (2 * Real.exp 1 * (Δ : ℝ)) ^ (-(2 : ℝ) / (1 - α))) :
    let g := Nat.floor (α * (d : ℝ))
    let x := 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p
    let Rα := (#P.anchor : ℝ) * Real.sqrt p / (Real.exp 1 * (Δ : ℝ) * (1 - x)) *
      (2 * Real.exp 1 * (Δ : ℝ) * p ^ ((1 - α) / 2)) ^ d
    x < 1 ∧
      2 * Real.exp 1 * (Δ : ℝ) * p ^ ((1 - α) / 2) < 1 ∧
      (∑ Φ with ¬ P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ) ≤ Rα ∧
      (Rα < 1 →
        (∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)) ∧
            P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ) /
          (∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ) ≤
        (#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ) * (1 - x) * (1 - Rα) * Real.sqrt p) *
          (2 * Real.exp 1 * (Δ : ℝ) * p ^ ((1 + α) / 2)) ^ d) := by
  intro g x Rα
  set C : ℝ := 2 * Real.exp 1 * (Δ : ℝ)
  have hC_gt1 : 1 < C := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    nlinarith
  have hC_pos : 0 < C := by linarith
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hbase_lt1 : C * p ^ ((1 - α) / 2) < 1 := by
    have hpow := Real.rpow_lt_rpow hp0.le hpα (by positivity : 0 < (1 - α) / 2)
    rw [← Real.rpow_mul hC_pos.le] at hpow
    have hexp : -(2 : ℝ) / (1 - α) * ((1 - α) / 2) = -1 := by field_simp [h1α_pos.ne']
    rw [hexp, Real.rpow_neg_one] at hpow
    have hmul := mul_lt_mul_of_pos_left hpow hC_pos
    rwa [mul_inv_cancel₀ hC_pos.ne'] at hmul
  have hp_lt1 : p < 1 := by
    have h1 : C ^ (-(2 : ℝ) / (1 - α)) < 1 := by
      have : -(2 : ℝ) / (1 - α) < 0 := div_neg_of_neg_of_pos (by norm_num) h1α_pos
      exact Real.rpow_lt_one_of_one_lt_of_neg hC_gt1 this
    exact hpα.trans h1
  have hx_lt1 : x < 1 := by
    have hsqrt_le : Real.sqrt p ≤ p ^ ((1 - α) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hp0 hp_lt1.le (by linarith)
    calc x = C * Real.sqrt p := rfl
      _ ≤ C * p ^ ((1 - α) / 2) := mul_le_mul_of_nonneg_left hsqrt_le hC_pos.le
      _ < 1 := hbase_lt1
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hg_le : (g : ℝ) ≤ α * (d : ℝ) := Nat.floor_le (by positivity)
  have hg_gt : α * (d : ℝ) - 1 < (g : ℝ) := Nat.sub_one_lt_floor (α * (d : ℝ))
  set B := (#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ)) * x ^ d / (1 - x)
  have hB_nn : 0 ≤ B := by positivity
  have hR_le_Rα : p ^ (-(((g : ℝ) - 1) / 2)) * B ≤ Rα := by
    have hpow_g : p ^ (-(((g : ℝ) - 1) / 2)) ≤ Real.sqrt p * p ^ (-(α * (d : ℝ)) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp0]
      exact Real.rpow_le_rpow_of_exponent_ge hp0 hp_lt1.le (by linarith)
    have hmul_B : p ^ (-(((g : ℝ) - 1) / 2)) * B ≤
        Real.sqrt p * p ^ (-(α * (d : ℝ)) / 2) * B :=
      mul_le_mul_of_nonneg_right hpow_g hB_nn
    have hEq : Real.sqrt p * p ^ (-(α * (d : ℝ)) / 2) * B = Rα := by
      have hxpow : p ^ (-(α * (d : ℝ)) / 2) * x ^ d = (C * p ^ ((1 - α) / 2)) ^ d := by
        have h1 : p ^ (-(α * (d : ℝ)) / 2) = (p ^ (-α / 2)) ^ d := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; ring
        rw [h1, ← mul_pow]
        congr 1
        simp only [x, C, Real.sqrt_eq_rpow]
        rw [mul_left_comm, ← Real.rpow_add hp0]
        congr 2; ring
      have hΔpos : (0 : ℝ) < Real.exp 1 * (Δ : ℝ) := by positivity
      calc Real.sqrt p * p ^ (-(α * (d : ℝ)) / 2) * B
          = (#P.anchor : ℝ) * Real.sqrt p / (Real.exp 1 * (Δ : ℝ) * (1 - x)) *
              (p ^ (-(α * (d : ℝ)) / 2) * x ^ d) := by
            simp only [B]; field_simp [hΔpos.ne', h1x_pos.ne']
        _ = Rα := by rw [hxpow]
    exact hmul_B.trans_eq hEq
  have hrej0 := prob_not_gapAccepts_le (g := g) hmin hΔ hΔ1 hd hd1 h hp0.le hx_lt1
  have hrej : (∑ Φ with ¬ P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ) ≤ Rα := by
    have hpow_eq : Real.sqrt p ^ g = p ^ ((g : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; ring
    have hratio : Real.sqrt p / Real.sqrt p ^ g = p ^ (-(((g : ℝ) - 1) / 2)) := by
      rw [hpow_eq, Real.sqrt_eq_rpow, ← Real.rpow_sub hp0]; congr 1; ring
    have hdiv := (le_div_iff₀' (pow_pos hsqrt_pos g)).mpr hrej0
    have hR' : Real.sqrt p * B / Real.sqrt p ^ g = p ^ (-(((g : ℝ) - 1) / 2)) * B := by
      rw [mul_div_right_comm, hratio]
    exact (hdiv.trans_eq hR').trans hR_le_Rα
  refine ⟨hx_lt1, hbase_lt1, hrej, fun hRα => ?_⟩
  have hR_lt1 : p ^ (-(((g : ℝ) - 1) / 2)) * B < 1 := lt_of_le_of_lt hR_le_Rα hRα
  have hcond := (prob_fail_cond_gapAccepts_le hmin hΔ hΔ1 hd hd1 h hp0 hx_lt1 hR_lt1).2
  have hpow_fail : p ^ ((g : ℝ) / 2) ≤ (Real.sqrt p)⁻¹ * p ^ (α * (d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]
    exact Real.rpow_le_rpow_of_exponent_ge hp0 hp_lt1.le (by linarith)
  have hnum_le : p ^ ((g : ℝ) / 2) * B ≤ (Real.sqrt p)⁻¹ * p ^ (α * (d : ℝ) / 2) * B :=
    mul_le_mul_of_nonneg_right hpow_fail hB_nn
  have hden_le : 1 - Rα ≤ 1 - p ^ (-(((g : ℝ) - 1) / 2)) * B := by linarith
  have h1Rα_pos : 0 < 1 - Rα := sub_pos.mpr hRα
  have hstep1 : p ^ ((g : ℝ) / 2) * B / (1 - p ^ (-(((g : ℝ) - 1) / 2)) * B) ≤
      (Real.sqrt p)⁻¹ * p ^ (α * (d : ℝ) / 2) * B / (1 - Rα) :=
    calc p ^ ((g : ℝ) / 2) * B / (1 - p ^ (-(((g : ℝ) - 1) / 2)) * B)
        ≤ p ^ ((g : ℝ) / 2) * B / (1 - Rα) :=
          div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hp0.le _) hB_nn) h1Rα_pos hden_le
      _ ≤ (Real.sqrt p)⁻¹ * p ^ (α * (d : ℝ) / 2) * B / (1 - Rα) :=
          div_le_div_of_nonneg_right hnum_le h1Rα_pos.le
  have hEq2 : (Real.sqrt p)⁻¹ * p ^ (α * (d : ℝ) / 2) * B / (1 - Rα) =
      (#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ) * (1 - x) * (1 - Rα) * Real.sqrt p) *
        (C * p ^ ((1 + α) / 2)) ^ d := by
    have hxpow2 : p ^ (α * (d : ℝ) / 2) * x ^ d = (C * p ^ ((1 + α) / 2)) ^ d := by
      have h1 : p ^ (α * (d : ℝ) / 2) = (p ^ (α / 2)) ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; ring
      rw [h1, ← mul_pow]
      congr 1
      simp only [x, C, Real.sqrt_eq_rpow]
      rw [mul_left_comm, ← Real.rpow_add hp0]
      congr 2; ring
    have hΔpos : (0 : ℝ) < Real.exp 1 * (Δ : ℝ) := by positivity
    calc (Real.sqrt p)⁻¹ * p ^ (α * (d : ℝ) / 2) * B / (1 - Rα)
        = (#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ) * (1 - x) * (1 - Rα) * Real.sqrt p) *
            (p ^ (α * (d : ℝ) / 2) * x ^ d) := by
          simp only [B]; field_simp [hΔpos.ne', h1x_pos.ne', h1Rα_pos.ne', hsqrt_pos.ne']
      _ = (#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ) * (1 - x) * (1 - Rα) * Real.sqrt p) *
            (C * p ^ ((1 + α) / 2)) ^ d := by rw [hxpow2]
  exact hcond.trans (hstep1.trans_eq hEq2)

end Decoder

/-! ### R4 Proposition: Full postselection has threshold 0 vs positive standard threshold -/

namespace FTQCLean.Postselection

/-- **R4 Proposition (Full postselection has threshold `0` under local stochastic noise, strictly
below the positive standard decoding threshold)**
(`docs/new-results/postselection-local-stochastic.tex`, Section `sec:knill`): for any family of
binary distance problems `P n` of uniform adjacency degree at most `Δ ≥ 1`, distance `d n ≥ 2`,
detecting every single-coordinate error, admitting a nontrivial logical operator, with unbounded
size `|ι n| → ∞` and `|ι n| * r ^ (d n) → 0` for every `0 ≤ r < 1`:
1. **Full (zero-syndrome) postselection has threshold `0`**: for every `0 < p < 1`, there exists
   `N₀` such that whenever `N₀ ≤ |ι n|`, some local stochastic law `w` of rate `p` accepts with
   strictly positive probability `> 0` and has conditional logical error probability `1`
   (`Pr_w(accept ∧ ¬ bad) = 0`).
2. **Standard minimum-weight decoding has threshold at least `(2 e Δ)⁻² > 0`**: for every
   `0 ≤ p < (2 e Δ)⁻²` and every `ε > 0`, eventually in `n`, under every local stochastic law `w`
   of rate `p`, every minimum-weight decoder has logical failure probability `< ε`. -/
theorem fullPostselection_threshold_zero_vs_standard_positive
    {Con Obs ι : ℕ → Type*}
    [∀ n, Fintype (Con n)] [∀ n, Fintype (Obs n)] [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (P : ∀ n, DistProblem (Con n) (Obs n) (ι n))
    {Δ : ℕ} (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ n v, ((P n).adjGraph.neighborFinset v).card ≤ Δ)
    (d : ℕ → ℕ) (hd : ∀ n, (P n).DistGE (d n)) (hd2 : ∀ n, 2 ≤ d n)
    (hsingle : ∀ n (l : ι n), (P n).H *ᵥ F2.indicator {l} ≠ 0)
    (hlog : ∀ n, ∃ e : ι n → F2, (P n).H *ᵥ e = 0 ∧ (P n).L *ᵥ e ≠ 0)
    (hgrow : ∀ N : ℕ, ∃ n, N ≤ Fintype.card (ι n))
    (hdecay : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Tendsto (fun n => (Fintype.card (ι n) : ℝ) * r ^ d n) atTop (nhds 0)) :
    (∀ {p : ℝ}, 0 < p → p < 1 →
      ∃ N₀ : ℕ, (∃ n, N₀ ≤ Fintype.card (ι n)) ∧
        ∀ n, N₀ ≤ Fintype.card (ι n) →
          ∃ w : Finset (ι n) → ℝ,
            IsLocalStochastic w (fun _ => p) ∧
            0 < ∑ Φ with (P n).H *ᵥ F2.indicator Φ = 0, w Φ ∧
            (∑ Φ with (P n).H *ᵥ F2.indicator Φ = 0 ∧ (P n).L *ᵥ F2.indicator Φ ≠ 0, w Φ) /
              (∑ Φ with (P n).H *ᵥ F2.indicator Φ = 0, w Φ) = 1) ∧
    (0 < (2 * Real.exp 1 * (Δ : ℝ))⁻¹ ^ 2 ∧
      ∀ {p : ℝ}, 0 ≤ p → p < (2 * Real.exp 1 * (Δ : ℝ))⁻¹ ^ 2 →
        ∀ {ε : ℝ}, 0 < ε →
          ∀ᶠ n in atTop, ∀ (w : Finset (ι n) → ℝ), IsLocalStochastic w (fun _ => p) →
            ∀ (dec : Decoder (P n)), dec.IsMinWeight →
              (∑ Φ with (P n).L *ᵥ
                  (F2.indicator Φ + dec.decode ((P n).H *ᵥ F2.indicator Φ)) ≠ 0, w Φ) < ε) := by
  classical
  refine ⟨?_, by positivity, ?_⟩
  · intro p hp0 hp1
    let N₀ : ℕ := Nat.ceil (1 / (p * (1 - p)))
    refine ⟨N₀, hgrow N₀, fun n hn => ?_⟩
    obtain ⟨e, heH, heL⟩ := hlog n
    set B : Finset (ι n) := F2.support e
    have hBe : F2.indicator B = e := F2.indicator_support e
    have hB_acc : (P n).H *ᵥ F2.indicator B = 0 := hBe.symm ▸ heH
    have hB_bad : (P n).L *ᵥ F2.indicator B ≠ 0 := hBe.symm ▸ heL
    have hB_ge2 : 2 ≤ B.card := (hd2 n).trans (hd n e ⟨heH, heL⟩)
    have hcard_R : 1 ≤ p * (1 - p) * ((Finset.univ : Finset (ι n)).card : ℝ) := by
      have hceil : 1 / (p * (1 - p)) ≤ (N₀ : ℝ) := Nat.le_ceil _
      have hNR : (N₀ : ℝ) ≤ (Fintype.card (ι n) : ℝ) := by exact_mod_cast hn
      have hpp : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
      have h1 := mul_le_mul_of_nonneg_left (hceil.trans hNR) hpp.le
      rw [mul_one_div_cancel hpp.ne'] at h1
      simpa only [Finset.card_univ] using h1
    obtain ⟨w, hls, hacc_eq, hgood_eq⟩ :=
      globalPostselection_nogo_of_card
        (accept := fun Φ : Finset (ι n) => (P n).H *ᵥ F2.indicator Φ = 0)
        (bad := fun Φ : Finset (ι n) => (P n).L *ᵥ F2.indicator Φ ≠ 0)
        (R := Finset.univ) ⟨hB_acc, hB_bad⟩ hB_ge2 (fun l _ => hsingle n l) hp0 hp1 hcard_R
    have hacc_pos : 0 < ∑ Φ with (P n).H *ᵥ F2.indicator Φ = 0, w Φ := by
      rw [hacc_eq]; positivity
    have hsplit : (∑ Φ with (P n).H *ᵥ F2.indicator Φ = 0, w Φ) =
        (∑ Φ with (P n).H *ᵥ F2.indicator Φ = 0 ∧ (P n).L *ᵥ F2.indicator Φ ≠ 0, w Φ) +
        (∑ Φ with (P n).H *ᵥ F2.indicator Φ = 0 ∧ ¬ (P n).L *ᵥ F2.indicator Φ ≠ 0, w Φ) := by
      rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.sum_filter_add_sum_filter_not]
    have hbad_eq : (∑ Φ with (P n).H *ᵥ F2.indicator Φ = 0 ∧ (P n).L *ᵥ F2.indicator Φ ≠ 0, w Φ) =
        ∑ Φ with (P n).H *ᵥ F2.indicator Φ = 0, w Φ := by linarith
    refine ⟨w, hls, hacc_pos, ?_⟩
    rw [hbad_eq, div_self hacc_pos.ne']
  · intro p hp0 hp_lt ε hε
    set x : ℝ := 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p
    have hC_pos : 0 < 2 * Real.exp 1 * (Δ : ℝ) := by positivity
    have hx0 : 0 ≤ x := by positivity
    have hx_lt1 : x < 1 := by
      have hsqrt_lt : Real.sqrt p < (2 * Real.exp 1 * (Δ : ℝ))⁻¹ := by
        rw [Real.sqrt_lt' (by positivity)]
        exact hp_lt
      calc x = (2 * Real.exp 1 * (Δ : ℝ)) * Real.sqrt p := rfl
        _ < (2 * Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ))⁻¹ :=
            mul_lt_mul_of_pos_left hsqrt_lt hC_pos
        _ = 1 := mul_inv_cancel₀ hC_pos.ne'
    set K : ℝ := 1 / (Real.exp 1 * (Δ : ℝ) * (1 - x))
    have hK_pos : 0 < K := by
      have : 0 < 1 - x := sub_pos.mpr hx_lt1
      positivity
    have htend := (hdecay x hx0 hx_lt1).const_mul K
    rw [mul_zero] at htend
    have hev := (Metric.tendsto_atTop.mp htend) ε hε
    refine Filter.eventually_atTop.mpr ?_
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn w hw dec hmin => ?_⟩
    have hd1 : 1 ≤ d n := by have := hd2 n; omega
    have hbound := hmin.prob_logicalFail_le (hΔ n) hΔ1 (hd n) hd1 hw hx_lt1
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hΔpos : (0 : ℝ) < Real.exp 1 * (Δ : ℝ) := by positivity
    have h1x : 0 < 1 - x := sub_pos.mpr hx_lt1
    have hEq : (Fintype.card (ι n) : ℝ) / (Real.exp 1 * (Δ : ℝ)) * x ^ d n / (1 - x) =
        K * ((Fintype.card (ι n) : ℝ) * x ^ d n) := by
      simp only [K]; field_simp [hΔpos.ne', h1x.ne']
    exact lt_of_le_of_lt (hbound.trans_eq hEq) hdist

end FTQCLean.Postselection

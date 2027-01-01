/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.ProtectedSites
import FTQCLean.FT.Erasure.Hazard.Overlapping
import FTQCLean.FT.Noise.TailBounds.HarrisMoment
import FTQCLean.Stabilizer.Generators

/-!
# Loss patterns forcing a site to survive both copies

A set G of guard triggers at a site i misses i and intersects every
trigger hitting i. Force G to fire and all triggers incident to i to
stay silent. Every compatible second loss must now miss i. Harris's
inequality bounds the chance that all remaining sites of a short check
are erased, giving a simultaneous rank penalty via protected sites.
-/

open Finset PatternLoss

namespace HazardLoss

variable {ι β : Type*} [DecidableEq ι] [Fintype β] [DecidableEq β]
  (H : β → Finset ι) {p : ℝ}

/-- A whole region is erased with at least the product of the individual
probabilities, despite overlap. -/
theorem prob_subset_ge {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (T : Finset ι) :
    ∏ i ∈ T, rate H r i ≤ ∑ A with T ⊆ lost H A, faultWeight r A := by
  induction T using Finset.induction_on with
  | empty => simp [sum_faultWeight]
  | @insert i T hi ih =>
    rw [prod_insert hi, ← loss_prob]
    have hf := BernoulliLaplace.prob_inter_ge hr hr' (fun A => i ∈ lost H A)
      (fun A => T ⊆ lost H A)
      (fun _ _ h => fun hi => lost_mono H h hi) (fun _ _ h => fun ht => ht.trans (lost_mono H h))
    simp only [insert_subset_iff]
    exact (mul_le_mul_of_nonneg_left ih
      (sum_nonneg fun A _ => faultWeight_nonneg hr hr' A)).trans hf

/-- Guards leave each other site outside B either lost or still
exposed to d or more independent triggers. -/
structure Guards (B : Finset ι) (i : ι) (G : Finset β) (d : ℕ) : Prop where
  safe : Disjoint G (incident H i)
  blocks : incident H i ⊆ touching H (lost H G)
  covers : ∀ j ∉ B, j ≠ i → j ∈ lost H G ∨ d ≤ ((incident H j) \ incident H i).card

variable {H} {i : ι} {B : Finset ι} {G : Finset β} {d : ℕ} (g : Guards H B i G d)

include g in
private theorem Guards.rate_le (hp : 0 ≤ p) (hp' : p ≤ 1) {j : ι}
    (hj : j ∉ B) (hne : j ≠ i) :
    1 - (1 - p) ^ d ≤ rate H (force (fun _ => p) G (incident H i)) j := by
  rw [rate, sub_le_sub_iff_left]
  by_cases h : j ∈ lost H G
  · obtain ⟨a, ha, hj⟩ := (mem_lost H).1 h
    rw [prod_eq_zero ((mem_incident H).2 hj) (by simp [force, ha])]
    exact pow_nonneg (sub_nonneg.2 hp') _
  have he (a : β) (ha : a ∈ incident H j) :
      1 - force (fun _ => p) G (incident H i) a =
        if a ∉ incident H i then 1 - p else 1 := by
    have hg : a ∉ G := fun hg => h ((mem_lost _).2 ⟨a, hg, (mem_incident _).1 ha⟩)
    by_cases ha' : a ∈ incident H i <;> simp [force, ha', hg]
  rw [prod_congr rfl he, ← prod_filter, filter_notMem_eq_sdiff, prod_const]
  exact pow_le_pow_of_le_one (sub_nonneg.2 hp') (sub_le_self _ hp)
    ((g.covers j hj hne).resolve_left h)

variable [Fintype ι] {S : StabCode ι}

include g in
private theorem Guards.protected {A : Finset β} (hG : G ⊆ A) (hA : Disjoint (incident H i) A)
    (hi : i ∉ B) {v : Symp ι F2} (hv : v ∈ S.hat) (hvi : i ∈ Symp.support v)
    (ht : (Symp.support v \ B).erase i ⊆ lost H A) :
    i ∈ protectedSites (lost H) S B A := by
  refine (mem_protectedSites _ _ _).2 ⟨?_, ?_, v, hv, hvi, ?_⟩
  · rw [mem_union, not_or]
    refine ⟨fun h => ?_, hi⟩
    obtain ⟨a, ha, hj⟩ := (mem_lost H).1 h
    exact disjoint_left.1 hA ((mem_incident H).2 hj) ha
  · intro C hd hc
    obtain ⟨a, ha, hj⟩ := (mem_lost H).1 hc
    obtain ⟨j, hj', he⟩ := (mem_touching H).1 (g.blocks ((mem_incident H).2 hj))
    exact disjoint_left.1 hd (lost_mono H hG hj') ((mem_lost H).2 ⟨a, ha, he⟩)
  · intro j hj
    by_cases h : j = i
    · exact mem_insert.2 (.inl h)
    by_cases hb : j ∈ B
    · exact mem_insert_of_mem (mem_union_right _ hb)
    exact mem_insert_of_mem (mem_union_left _ (ht (mem_erase.2 ⟨h, mem_sdiff.2 ⟨hj, hb⟩⟩)))

include g in
/-- At a guarded site, even one short stabilizer suffices. Its weight
counts only sites outside B. -/
theorem Guards.siteRate_ge (hp : 0 ≤ p) (hp' : p ≤ 1) (hi : i ∉ B)
    {v : Symp ι F2} (hv : v ∈ S.hat) (hvi : i ∈ Symp.support v)
    {s b : ℕ} (hs : (Symp.support v \ B).card ≤ s) (hb : G.card ≤ b) :
    p ^ b * (1 - p) ^ (incident H i).card * (1 - (1 - p) ^ d) ^ (s - 1) ≤
      siteRate (protectedSites (lost H) S B) (faultWeight (fun _ => p)) i := by
  let T := (Symp.support v \ B).erase i
  let r := force (fun _ => p) G (incident H i)
  have hr (a) : 0 ≤ r a := by unfold r force; split_ifs <;> first | assumption | norm_num
  have hr' (a) : r a ≤ 1 := by unfold r force; split_ifs <;> first | assumption | norm_num
  have hq := sub_nonneg.2 hp'
  have h₁ := sub_nonneg.2 (pow_le_one₀ hq (sub_le_self _ hp) (n := d))
  have hT : T.card ≤ s - 1 := by
    unfold T
    rw [card_erase_of_mem (mem_sdiff.2 ⟨hvi, hi⟩)]
    exact Nat.sub_le_sub_right hs _
  have ht : (1 - (1 - p) ^ d) ^ (s - 1) ≤ ∑ A with T ⊆ lost H A, faultWeight r A := by
    refine (pow_le_pow_of_le_one h₁ (sub_le_self _ (pow_nonneg hq d)) hT).trans ?_
    refine le_trans ?_ (prob_subset_ge H hr hr' T)
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => h₁) fun j hj =>
      g.rate_le hp hp' (mem_sdiff.1 (mem_erase.1 hj).2).2 (mem_erase.1 hj).1
  have hf := sum_faultWeight_forced_and (fun _ => p) g.safe (fun A => T ⊆ lost H A)
  rw [prod_const, prod_const] at hf
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hp' hb) (pow_nonneg hq _)) ht
    (pow_nonneg h₁ _) (by positivity)) ?_
  rw [← hf]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun A _ _ =>
    faultWeight_nonneg (fun _ => hp) (fun _ => hp') A)
  intro A hA
  obtain ⟨⟨hG, ha⟩, ht'⟩ := (mem_filter.1 hA).2
  exact mem_filter.2 ⟨mem_univ _, g.protected hG ha hi hv hvi ht'⟩

/-- The per-site penalty from b guards, d incident triggers, and at
least r available triggers per remaining atom of a check of weight s. -/
noncomputable def guardGain (p : ℝ) (b d r s : ℕ) : ℝ :=
  p ^ b * (1 - p) ^ d * (1 - (1 - p) ^ r) ^ (s - 1)

/-- **Sparse checks with exceptional sites.** Each generator may act
arbitrarily on B and on at most s additional sites. There is no qubit
degree hypothesis. W can be any collection of sites outside B admitting
guards. No uniform conditional margin for the pairing is required. -/
theorem meanLogical_ge_guards {κ : Type*} {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {s b r : ℕ} (hs : ∀ j, (Symp.support (M j).toSymp \ B).card ≤ s)
    (hp : 0 < p) (hp' : p < 1) (hd : 0 < d)
    (Q : ErasurePairing (lost H) (faultWeight (fun _ => p)))
    (W : Finset ι) (hW : ∀ i ∈ W, i ∉ B ∧ (incident H i).card = d ∧
      ∃ G, G.card ≤ b ∧ Guards H B i G r) :
    S.numLogical - (Fintype.card ι : ℝ) + 2 * (∑ i, rate H (fun _ => p) i) +
      W.card * guardGain p b d r s - 2 * B.card ≤
        (1 + guardGain p b d r s / (2 * (1 - (1 - p) ^ d))) *
          meanLogical (lost H) S (faultWeight (fun _ => p)) := by
  let δ := guardGain p b d r s
  have hq := sub_pos.2 hp'
  have hρ : 0 < 1 - (1 - p) ^ d :=
    sub_pos.2 (pow_lt_one₀ hq.le (sub_lt_self _ hp) hd.ne')
  have hδ : 0 ≤ δ := mul_nonneg (by positivity)
    (pow_nonneg (sub_nonneg.2 (pow_le_one₀ hq.le (sub_le_self _ hp.le))) _)
  have h := meanLogical_ge_protected (lost H) S B Q (sum_faultWeight _)
    (div_nonneg hδ (show 0 ≤ 2 * (1 - (1 - p) ^ d) by positivity)) W (fun _ => δ)
  rw [expected_card, sum_const, nsmul_eq_mul] at h
  apply h
  intro i hi
  obtain ⟨hi', he, G, hb, g⟩ := hW i hi
  by_cases ht : ∃ j, i ∈ Symp.support (M j).toSymp
  · obtain ⟨j, hj⟩ := ht
    have hm : (M j).toSymp ∈ S.hat := by
      rw [hM.hat_eq]
      exact Submodule.subset_span (Set.mem_range_self (f := fun t => (M t).toSymp) j)
    have hv := g.siteRate_ge hp.le hp'.le hi' hm hj (hs j) hb
    rw [he] at hv
    exact Or.inl hv
  refine Or.inr ⟨?_, ?_⟩
  · have hl : S.hat ≤ Symp.supported ({i}ᶜ : Set ι) := by
      rw [hM.hat_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Symp.mem_supported_iff.2 fun k hk (hki : k = i) => ?_
      exact ht ⟨j, hki ▸ hk⟩
    exact fun v hv hi => Symp.mem_supported_iff.1 (hl hv) hi rfl
  · rw [siteRate, loss_prob, rate_uniform _ p he, mul_comm 2, mul_assoc,
      div_mul_cancel₀ _ (by positivity)]

end HazardLoss

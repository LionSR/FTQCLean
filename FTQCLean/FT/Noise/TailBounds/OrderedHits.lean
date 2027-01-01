/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.ForcedFaults
import Mathlib.Tactic.Linarith

/-!
# Hitting a sequence of intervals with independent flags

For intervals whose left and right ends are both nondecreasing, the
whole past of hits is no more favorable for another hit than the most
recent hit alone. In particular if each interval has the same miss
probability of at least one half, hitting *all* intervals is no more
likely than missing them all. The flags can have different rates.

The two order properties below avoid any assumption on the underlying
time grid. They suffice for the argument by conditioning outside two
consecutive intervals.
-/

open Finset

namespace OrderedHits

variable {ι β : Type*} [LinearOrder ι] [Fintype β] [DecidableEq β]
  {p : β → ℝ} {U V H C N O : Finset β} {D : ι → Finset β}

/-- Interval incidence with both endpoints ordered. If two intervals
meet, they cover every intermediate interval between them. -/
structure Ordered (D : ι → Finset β) : Prop where
  nested : ∀ {i j k}, i ≤ j → j ≤ k → D i ∩ D k ⊆ D j
  covered : ∀ {i j k}, i ≤ j → j ≤ k → ¬Disjoint (D i) (D k) → D j ⊆ D i ∪ D k

/-- Probability that a region sees no flag. -/
noncomputable def miss (p : β → ℝ) (U : Finset β) : ℝ := ∏ j ∈ U, (1 - p j)

omit [Fintype β] [DecidableEq β] in
theorem miss_anti (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) (h : U ⊆ V) :
    miss p V ≤ miss p U :=
  prod_le_prod_of_subset_of_le_one₀ h (fun j _ => sub_nonneg.mpr (hp' j))
    (fun j _ _ => sub_le_self _ (hp j))

omit [Fintype β] [DecidableEq β] in
theorem miss_nonneg (hp' : ∀ j, p j ≤ 1) (U : Finset β) : 0 ≤ miss p U :=
  prod_nonneg fun j _ => sub_nonneg.mpr (hp' j)

theorem miss_eq (p : β → ℝ) (U : Finset β) :
    ∑ A with Disjoint U A, faultWeight p A = miss p U := by
  simpa only [empty_subset, true_and, prod_empty, one_mul, miss] using
    sum_faultWeight_forced p (show Disjoint (∅ : Finset β) U by simp)

private def fibre (U O : Finset β) := univ.filter fun A => A ∩ U = O

private theorem fibre_miss (p : β → ℝ) (ho : O ⊆ U) (hd : Disjoint U H) :
    ∑ A ∈ fibre U O with Disjoint H A, faultWeight p A =
      miss p H * ∑ A ∈ fibre U O, faultWeight p A := by
  have hF (A : Finset β) : A ∩ U = O ↔ O ⊆ A ∧ Disjoint (U \ O) A := by
    simp only [Finset.ext_iff, subset_iff, mem_inter, disjoint_left, mem_sdiff] at ho ⊢
    grind
  have h₁ : fibre U O = univ.filter fun A => O ⊆ A ∧ Disjoint (U \ O) A := by
    ext
    simp only [fibre, mem_filter, hF]
  have h₂ : (fibre U O).filter (Disjoint H) =
      univ.filter fun A => O ⊆ A ∧ Disjoint ((U \ O) ∪ H) A := by
    ext
    simp only [h₁, mem_filter, disjoint_union_left, and_assoc]
  rw [h₂, h₁, sum_faultWeight_forced p (disjoint_union_right.mpr
      ⟨disjoint_sdiff, hd.mono_left ho⟩), sum_faultWeight_forced p disjoint_sdiff,
    prod_union (hd.mono_left sdiff_subset), miss]
  ring

/-- Only the ratio of a two-window probability to a one-window
probability is needed. A lower bound c on the chance to miss the next
window given a hit in the current window also works on the shortened
window H left by the whole past. -/
private theorem fibre_step (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (ho : O ⊆ U) (hd : Disjoint U (C ∪ N)) (hh : H ⊆ C)
    (hshape : Disjoint H N ∨ H ∪ N = C ∪ N)
    {c : ℝ} (hc : 0 ≤ c) (hn : c ≤ miss p N)
    (hpair : c * (1 - miss p C) ≤ miss p N - miss p (C ∪ N)) :
    c * (∑ A ∈ fibre U O with ¬Disjoint H A, faultWeight p A) ≤
      ∑ A ∈ fibre U O with ¬Disjoint H A ∧ Disjoint N A, faultWeight p A := by
  have hnf := (disjoint_union_right.mp hd).2
  have hhf := (disjoint_union_right.mp hd).1.mono_right hh
  have he : c * (1 - miss p H) ≤ miss p N - miss p (H ∪ N) := by
    rcases hshape with h | h
    · have hm : miss p (H ∪ N) = miss p H * miss p N := prod_union h
      have hle : miss p H ≤ 1 := by simpa [miss] using miss_anti hp hp' (empty_subset H)
      rw [hm]
      linarith only [mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hle)]
    rw [h]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (miss_anti hp hp' hh) 1) hc).trans hpair
  let F := fibre U O
  have h₁ := sum_filter_add_sum_filter_not F (Disjoint H) (faultWeight p)
  have h₂ := sum_filter_add_sum_filter_not (F.filter (Disjoint N)) (Disjoint H) (faultWeight p)
  have hN : (F.filter (Disjoint N)).filter (Disjoint H) = F.filter (Disjoint (H ∪ N)) := by
    ext
    simp only [mem_filter, disjoint_union_left]
    tauto
  have hHN : (F.filter (Disjoint N)).filter (fun A => ¬Disjoint H A) =
      F.filter (fun A => ¬Disjoint H A ∧ Disjoint N A) := by
    ext
    simp only [mem_filter]
    tauto
  rw [hN, hHN] at h₂
  dsimp only [F] at h₁ h₂
  rw [fibre_miss p ho hhf] at h₁
  rw [fibre_miss p ho hnf, fibre_miss p ho (disjoint_union_right.mpr ⟨hhf, hnf⟩)] at h₂
  have h₀ : 0 ≤ ∑ A ∈ fibre U O, faultWeight p A :=
    sum_nonneg fun A _ => faultWeight_nonneg hp hp' A
  linarith only [mul_le_mul_of_nonneg_right he h₀, congrArg (c * ·) h₁, h₂]


variable {S : Finset ι} {j k : ι}

private theorem reduce_hits (hD : Ordered D) (hj : j ∈ S) (hs : ∀ i ∈ S, i ≤ j)
    (hk : j ≤ k) (ho : O ⊆ (D j ∪ D k)ᶜ) :
    ∃ H ⊆ D j, (Disjoint H (D k) ∨ H ∪ D k = D j ∪ D k) ∧
      ∀ A ∈ fibre (D j ∪ D k)ᶜ O,
        (∀ i ∈ S, ¬Disjoint (D i) A) ↔ ¬Disjoint H A := by
  let M := S.filter fun i => Disjoint (D i) O
  have hm : M.Nonempty := ⟨j, mem_filter.mpr ⟨hj, disjoint_left.mpr fun x hx h =>
    mem_compl.mp (ho h) (mem_union.mpr (Or.inl hx))⟩⟩
  let r := M.min' hm
  obtain ⟨hr, hro⟩ := mem_filter.mp (M.min'_mem hm)
  have hrj := hs r hr
  refine ⟨D r ∩ D j, inter_subset_right, ?_, ?_⟩
  · refine or_iff_not_imp_left.mpr fun hn => ?_
    have hsub := hD.covered hrj hk (fun h => hn (h.mono_left inter_subset_left))
    ext x
    simp only [mem_union, mem_inter, subset_iff] at hsub ⊢
    grind
  intro A hA
  have ha := (mem_filter.mp hA).2
  constructor
  · intro hh
    obtain ⟨x, hx, hxa⟩ := not_disjoint_iff.mp (hh r hr)
    refine not_disjoint_iff.mpr ⟨x, mem_inter.mpr ⟨hx, ?_⟩, hxa⟩
    by_contra hn
    have hnk : x ∉ D k := fun h => hn (hD.nested hrj hk (mem_inter.mpr ⟨hx, h⟩))
    exact disjoint_left.mp hro hx (ha ▸ mem_inter.mpr ⟨hxa,
      mem_compl.mpr (by simp [hn, hnk])⟩)
  intro hh i hi he
  have hA' : O ⊆ A := ha ▸ inter_subset_left
  have hir : r ≤ i := M.min'_le i (mem_filter.mpr ⟨hi, he.mono_right hA'⟩)
  exact hh (he.mono_left (hD.nested hir (hs i hi)))

/-- Probability of a hit on each of the selected intervals. -/
noncomputable def hits (p : β → ℝ) (D : ι → Finset β) (S : Finset ι) : ℝ :=
  ∑ A with ∀ i ∈ S, ¬Disjoint (D i) A, faultWeight p A

/-- A lower bound on the miss probability at k, both unconditionally
and given a hit at j, survives conditioning on hits throughout S up to j.
There is no positivity requirement on the conditioning events. -/
theorem Ordered.step (hD : Ordered D) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (hj : j ∈ S) (hs : ∀ i ∈ S, i ≤ j) (hk : j ≤ k) {c : ℝ}
    (hc : 0 ≤ c) (hn : c ≤ miss p (D k))
    (hpair : c * (1 - miss p (D j)) ≤ miss p (D k) - miss p (D j ∪ D k)) :
    hits p D (insert k S) ≤ (1 - c) * hits p D S := by
  let U := (D j ∪ D k)ᶜ
  have hf (T : Finset ι) : hits p D T =
      ∑ O ∈ U.powerset, ∑ A ∈ fibre U O with ∀ i ∈ T, ¬Disjoint (D i) A, faultWeight p A := by
    unfold hits
    rw [sum_filter, ← sum_fiberwise_of_maps_to (t := U.powerset) (g := fun A => A ∩ U)
      (fun _ _ => mem_powerset.mpr inter_subset_right)]
    exact sum_congr rfl fun _ _ => (sum_filter _ _).symm
  rw [hf, hf, mul_sum]
  refine sum_le_sum fun O hO => ?_
  have ho := mem_powerset.mp hO
  obtain ⟨H, hh, hshape, he⟩ := reduce_hits hD hj hs hk ho
  have hv := fibre_step hp hp' ho (disjoint_left.mpr fun _ ha => mem_compl.mp ha)
    hh hshape hc hn hpair
  have h₁ : (fibre U O).filter (fun A => ∀ i ∈ S, ¬Disjoint (D i) A) =
      (fibre U O).filter (fun A => ¬Disjoint H A) := filter_congr he
  have h₂ : (fibre U O).filter (fun A => ∀ i ∈ insert k S, ¬Disjoint (D i) A) =
      ((fibre U O).filter (fun A => ¬Disjoint H A)).filter (fun A => ¬Disjoint (D k) A) := by
    rw [filter_filter]
    refine filter_congr fun A hA => ?_
    simp only [forall_mem_insert, he A hA, and_comm]
  have h₃ := sum_filter_add_sum_filter_not ((fibre U O).filter fun A => ¬Disjoint H A)
    (Disjoint (D k)) (faultWeight p)
  rw [filter_filter] at h₃
  rw [h₁, h₂]
  linarith only [h₃, hv]


omit [Fintype β] in
theorem miss_union (p : β → ℝ) (U V : Finset β) :
    miss p (U ∪ V) = miss p (V \ U) * miss p U := by
  rw [show U ∪ V = V \ U ∪ U by ext; simp; tauto, miss, prod_union disjoint_sdiff.symm]
  rfl

/-- Given hits throughout S, another hit is at most as likely as given
only a hit at the last interval j. This holds at all trigger rates. -/
theorem Ordered.last_hit (hD : Ordered D) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (hj : j ∈ S) (hs : ∀ i ∈ S, i ≤ j) (hk : j ≤ k) :
    (1 - miss p (D j)) * hits p D (insert k S) ≤
      (1 - miss p (D j) - miss p (D k) + miss p (D j ∪ D k)) * hits p D S := by
  have h₀ := miss_anti hp hp' (subset_union_right (s₁ := D j) (s₂ := D k))
  have h₁ : miss p (D k) - miss p (D j ∪ D k) ≤ miss p (D k) * (1 - miss p (D j)) := by
    rw [union_comm, miss_union]
    linarith only [mul_le_mul_of_nonneg_right (miss_anti hp hp'
      (sdiff_subset : D j \ D k ⊆ D j)) (miss_nonneg hp' (D k))]
  have hq : miss p (D j) ≤ 1 := by simpa [miss] using miss_anti hp hp' (empty_subset (D j))
  rcases hq.eq_or_lt with he | h
  · rw [he, sub_self, mul_zero] at h₁
    rw [he, sub_self, le_antisymm h₀ (sub_nonpos.mp h₁)]
    simp
  have hpos := sub_pos.mpr h
  have hstep := hD.step hp hp' hj hs hk (div_nonneg (sub_nonneg.mpr h₀) hpos.le)
    ((div_le_iff₀ hpos).mpr h₁) (div_mul_cancel₀ _ hpos.ne').le
  have ht := mul_le_mul_of_nonneg_left hstep hpos.le
  refine ht.trans (le_of_eq ?_)
  rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ hpos.ne']
  ring

/-- A sharp comparison with the all-miss probability. When the miss
probability Q is at least one half and constant across intervals,
the ratio of the two probabilities is bounded by the one-site odds.
Equality holds on every singleton. -/
theorem Ordered.odds (hD : Ordered D) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    {Q : ℝ} (hq : 1 / 2 ≤ Q) (hm : ∀ i, miss p (D i) = Q) (hS : S.Nonempty) :
    Q * hits p D S ≤ (1 - Q) * miss p (S.biUnion D) := by
  induction S using Finset.induction_on_max with
  | empty => simp at hS
  | insert k S hlt ih =>
    rcases S.eq_empty_or_nonempty with rfl | he
    · have hh := sum_filter_add_sum_filter_not univ (Disjoint (D k)) (faultWeight p)
      rw [miss_eq, hm, sum_faultWeight] at hh
      simp [hits, hm]
      linarith only [congrArg (Q * ·) hh]
    let j := S.max' he
    have hj := S.max'_mem he
    have hs (i) (hi : i ∈ S) : i ≤ j := S.le_max' i hi
    have hk : j ≤ k := (hlt _ hj).le
    let d := miss p (D k \ D j)
    have hd : Q ≤ d := (hm k).symm.le.trans (miss_anti hp hp' sdiff_subset)
    have hd' : d ≤ 1 := by simpa [miss, d] using miss_anti hp hp' (empty_subset (D k \ D j))
    have hpair : (1 - d) * (1 - miss p (D j)) ≤ miss p (D k) - miss p (D j ∪ D k) := by
      rw [miss_union, hm, hm]
      change (1 - d) * (1 - Q) ≤ Q - d * Q
      linarith only [mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ 2 * Q - 1 by linarith only [hq])]
    have hstep := hD.step hp hp' hj hs hk (sub_nonneg.mpr hd')
      (by rw [hm]; linarith only [hd, hq]) hpair
    rw [sub_sub_cancel] at hstep
    have hdif : D k \ S.biUnion D = D k \ D j := by
      ext x
      simp only [mem_sdiff, mem_biUnion]
      exact ⟨fun h => ⟨h.1, fun hx => h.2 ⟨j, hj, hx⟩⟩, fun h => ⟨h.1, by
        rintro ⟨i, hi, hx⟩
        exact h.2 (hD.nested (hs i hi) hk (mem_inter.mpr ⟨hx, h.1⟩))⟩⟩
    rw [biUnion_insert, union_comm, miss_union, hdif]
    have hQ : 0 ≤ Q := by linarith only [hq]
    exact (mul_le_mul_of_nonneg_left hstep hQ).trans (by
      rw [mul_left_comm, mul_left_comm (1 - Q)]
      exact mul_le_mul_of_nonneg_left (ih he) (miss_nonneg hp' _))

end OrderedHits

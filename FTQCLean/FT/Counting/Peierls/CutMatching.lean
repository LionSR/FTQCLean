/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.DecoderReduction
import FTQCLean.Binary.LabelledCycleWalks
import FTQCLean.FT.Decoding.DecoderFailure
import FTQCLean.FT.Counting.Peierls.RelativeCyclePeierls

/-!
# Counting logical cycles from a cut

A strengthening of the polygon argument in Dennis–Kitaev–Landahl–Preskill
(quant-ph/0110143, §5.2–5.3) for a finite, closed labelled graph. Run the
verified Edmonds decoder. If an additive observable changes, extract a
half-faulty cycle **starting at a label where that observable has support**.
For toric winding this costs a line of roots per slice, saving a factor of
the side length. Parallel edges are allowed. The noise is local stochastic.
-/

open Finset Edmonds Peeling LabelledCycles
open scoped symmDiff

namespace MatchingDecoder

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem marks_eq_relBd (ends : E → V × V) (C : Finset E) :
    marks ends C = relBd ends (fun _ => False) (F2.indicator C) := by
  funext v
  simp only [marks, Finset.sum_apply, edgeMark, relBd_apply, ite_false,
    F2.indicator_apply, ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

open Classical in
private noncomputable def closedWeight (ends : E → V × V) (d : V → F2) :
    Sym2 (Defect d ⊕ Defect d) → ℚ :=
  let c := Fintype.card (Defect d) * ((Fintype.card E : ℚ) + 1) + 1
  fun e => c - boundaryCost (defectDist ends d) (defectBdist ends (fun _ => False) d) e

open Classical in
/-- Edmonds' algorithm on the corrected boundary graph, followed by shortest
path routing (Gottesman, §17.2, Algorithm 17.6). -/
noncomputable def closedDecode (ends : E → V × V) (d : V → F2) : Finset E :=
  if h : Nonempty (Defect d) then
    let r : Defect d ⊕ Defect d := Sum.inl h.some
    let τ := (Blossom.algorithm_correct (w := closedWeight ends d)
      boundaryGraph_loopless r).2.1.choose
    F2.support (chainOf ends (fun _ => False) (pullPairing τ.M))
  else ∅

omit [DecidableEq E] in
/-- On attainable syndromes, the returned set is a minimum-cardinality fit. -/
theorem closedDecode_spec (ends : E → V × V) (F : Finset E) :
    let C := closedDecode ends (marks ends F)
    marks ends C = marks ends F ∧ ∀ B, marks ends B = marks ends F → C.card ≤ B.card := by
  classical
  set d := marks ends F
  dsimp only
  unfold closedDecode
  by_cases hd : Nonempty (Defect d)
  · rw [dite_eq_left hd]
    let r : Defect d ⊕ Defect d := Sum.inl hd.some
    let c := Fintype.card (Defect d) * ((Fintype.card E : ℚ) + 1) + 1
    have hc : Fintype.card (Defect d) * ((Fintype.card E : ℚ) + 1) < c := by
      unfold c
      linarith
    have hs := (Blossom.algorithm_correct (w := closedWeight ends d)
      boundaryGraph_loopless r).2.1.choose_spec
    have hmin := chainOf_blossom_minimum (marks_eq_relBd ends F).symm hc r hs.1 hs.2
    rw [marks_eq_relBd, F2.indicator_support]
    refine ⟨hmin.1, fun B hB => ?_⟩
    rw [F2.card_support, ← F2.hammingNorm_indicator B]
    exact hmin.2 _ ((marks_eq_relBd ends B).symm.trans hB)
  · rw [dite_eq_right hd]
    refine ⟨?_, fun _ _ => Nat.zero_le _⟩
    have he : d = 0 := by
      funext v
      by_contra ne
      exact hd ⟨⟨v, ne⟩⟩
    simp [he, marks]

/-- A cycle of the residual can be toggled in the correction. -/
private theorem half (ends : E → V × V) (F C : Finset E)
    (sub : C ⊆ F ∆ closedDecode ends (marks ends F)) (closed : marks ends C = 0) :
    C.card ≤ 2 * (C ∩ F).card := by
  let B := closedDecode ends (marks ends F)
  obtain ⟨hB, hm⟩ := closedDecode_spec ends F
  have h := hm (B ∆ C) (by rw [marks_symmDiff, closed, add_zero]; exact hB)
  have ht : (B ∆ C).card ≤ (B \ C).card + (C \ B).card := card_union_le _ _
  have h1 : C \ B = C ∩ F := by
    ext e
    have he : e ∈ C → e ∈ F ∆ B := @sub e
    simp only [mem_symmDiff, mem_sdiff, mem_inter] at he ⊢
    tauto
  have h2 : C \ F = B ∩ C := by
    ext e
    have he : e ∈ C → e ∈ F ∆ B := @sub e
    simp only [mem_symmDiff, mem_sdiff, mem_inter] at he ⊢
    tauto
  change B.card ≤ _ at h
  have eq := card_sdiff_add_card_inter B C
  rw [← h2] at eq
  have := card_sdiff_add_card_inter C F
  rw [h1] at ht
  omega

variable {G : Type*} [AddCommGroup G]

omit [Fintype V] in
/-- Choose the root before taking a cycle. If the cycle has trivial
observable, remove it and repeat on the remaining even chain. -/
private theorem rooted [Finite V] (ends : E → V × V) (good : ∀ e, (ends e).1 ≠ (ends e).2)
    (g : E → G) (S : Finset E) (even : marks ends S = 0) (bad : ∑ i ∈ S, g i ≠ 0) :
    ∃ C ⊆ S, marks ends C = 0 ∧ (∑ i ∈ C, g i ≠ 0) ∧
      ∃ r, g r ≠ 0 ∧ ∃ l ∈ walks ends univ (C.card - 1) (ends r).1 (some r),
        (r :: l).toFinset = C := by
  obtain ⟨r, hr, hgr⟩ := exists_ne_zero_of_sum_ne_zero bad
  obtain ⟨C, sub, hC, zero, path, -, ls, hls, nd, eq⟩ :=
    exists_cycle_from ends S hr (fun e _ => good e) even
  by_cases trivial : ∑ i ∈ C, g i = 0
  · have rest := sum_sdiff (f := edgeMark ends) sub
    rw [zero, add_zero, show ∑ i ∈ S, edgeMark ends i = 0 from even] at rest
    have nonzero := sum_sdiff (f := g) sub
    rw [trivial, add_zero] at nonzero
    obtain ⟨C', sub', h'⟩ := rooted ends good g (S \ C) rest (nonzero ▸ bad)
    exact ⟨C', sub'.trans sdiff_subset, h'⟩
  refine ⟨C, sub, zero, trivial, r, hgr, ls, ?_, eq⟩
  rw [← eq, List.toFinset_card_of_nodup nd, List.length_cons, Nat.add_sub_cancel]
  obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
  refine mem_walks (isNBWalk_of_walk _ _ path ls (some r) hls hd (fun _ _ => mem_univ _) ?_)
  intro j hj
  obtain rfl : r = j := by simpa using hj
  exact hn
termination_by S.card
decreasing_by
  rw [card_sdiff_of_subset sub]
  have := card_pos.mpr (show C.Nonempty from ⟨_, hC⟩)
  have := card_le_card sub
  omega


private def cutFamily (ends : E → V × V) (R : Finset E) (s : ℕ) :=
  R.biUnion fun r =>
    (walks ends univ (s - 1) (ends r).1 (some r)).image fun l => (r :: l).toFinset

private def cutWitnesses (ends : E → V × V) (R : Finset E) (d : ℕ) :=
  univ.filter fun C : Finset E => d ≤ C.card ∧ C ∈ cutFamily ends R C.card

omit [Fintype V] in
private theorem count_cutWitnesses (ends : E → V × V) (R : Finset E)
    {D d : ℕ} (hD : 1 ≤ D) (hd : 1 ≤ d)
    (deg : ∀ v, degreeIn ends univ v ≤ D + 1) (s : ℕ) (hs : d ≤ s) :
      (#((cutWitnesses ends R d).filter fun C => C.card = s) : ℝ) ≤
        (R.card : ℝ) / D * (D : ℝ) ^ s := by
  have hsub : (cutWitnesses ends R d).filter (fun C => C.card = s) ⊆ cutFamily ends R s := by
    intro C hC
    obtain ⟨hc, rfl⟩ := mem_filter.mp hC
    exact (mem_filter.mp hc).2.2
  have hcard : (cutFamily ends R s).card ≤ R.card * D ^ (s - 1) := by
    apply card_biUnion_le_card_mul
    exact fun r _ => card_image_le.trans
      (card_walks_some deg _ (mem_univ _) (Or.inl rfl))
  calc
    _ ≤ (R.card : ℝ) * (D : ℝ) ^ (s - 1) := by
      exact_mod_cast (card_le_card hsub).trans hcard
    _ = _ := by
      conv_rhs => rw [← Nat.sub_add_cancel (hd.trans hs), pow_succ]
      field_simp

omit [Fintype V] in
/-- **Cut bound for erasure decoding.** If the marked set contains any
even subset on which the observable is nonzero, a whole cycle rooted on
the cut is marked. Its cost is the full length, including at odd distance. -/
theorem prob_marked_cycle_le [Finite V] (ends : E → V × V)
    (good : ∀ e, (ends e).1 ≠ (ends e).2) {D d : ℕ} (hD : 1 ≤ D) (hd : 1 ≤ d)
    (deg : ∀ v, degreeIn ends univ v ≤ D + 1)
    (g : E → G) (R : Finset E) (roots : ∀ i, g i ≠ 0 → i ∈ R)
    (long : ∀ C, marks ends C = 0 → (∑ e ∈ C, g e) ≠ 0 → d ≤ C.card)
    {w : Finset E → ℝ} {p : ℝ} (hp : 0 ≤ p) (noise : IsLocalStochastic w (fun _ => p))
    (hr : D * p < 1) (bad : Finset E → Prop) [DecidablePred bad]
    (witness : ∀ F, bad F → ∃ S ⊆ F, marks ends S = 0 ∧ ∑ e ∈ S, g e ≠ 0) :
    ∑ F with bad F, w F ≤ R.card / (D : ℝ) * (D * p) ^ d / (1 - D * p) := by
  classical
  let Cs := cutWitnesses ends R d
  have sub : (univ.filter bad) ⊆ Cs.biUnion (fun C => univ.filter fun F => C ⊆ F) := by
    intro F hF
    obtain ⟨S,hS,he,hg⟩ := witness F (mem_filter.mp hF).2
    obtain ⟨C, hc, closed, ne, r, hgr, ls, walk, eq⟩ := rooted ends good g S he hg
    refine mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨mem_univ _,long C closed ne, ?_⟩,
      mem_filter.mpr ⟨mem_univ _,hc.trans hS⟩⟩
    exact mem_biUnion.mpr ⟨r, roots r hgr, mem_image.mpr ⟨ls, walk, eq⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => noise.nonneg _).trans
    ((sum_biUnion_le_sum_of_nonneg _ _ _ noise.nonneg).trans ?_)
  exact BadFamily.sum_by_size_le_geom Cs Finset.card hp (by positivity) (by positivity)
    hr (fun C _ => (noise.sum_superset_le C).trans_eq (prod_const p))
    (count_cutWitnesses ends R hD hd deg) (fun _ h => (mem_filter.mp h).2.1)

/-- A cut of size `A`, continuation degree at most `D`, and minimum
nontrivial cycle length `d`. Odd distances retain their integer exponent. -/
noncomputable def cutBound (A D d : ℕ) (p : ℝ) : ℝ :=
  (A : ℝ) / D * (((2 * D : ℝ) ^ d * p ^ ((d + 1) / 2) +
    (2 * D : ℝ) ^ (d + 1) * p ^ ((d + 2) / 2)) / (1 - (2 * D : ℝ) ^ 2 * p))

/-- **Matching bound rooted on a cut.** The additive observable `g` vanishes
off `R`. A change requires a cycle with at least `d` labels. The prefactor
counts just one orientation starting at each possible label in `R`. -/
theorem prob_closedDecode_le [DecidableEq G] (ends : E → V × V)
    (good : ∀ e, (ends e).1 ≠ (ends e).2) {D d : ℕ} (hD : 1 ≤ D) (hd : 1 ≤ d)
    (deg : ∀ v, degreeIn ends univ v ≤ D + 1)
    (g : E → G) (R : Finset E) (roots : ∀ i, g i ≠ 0 → i ∈ R)
    (long : ∀ C, marks ends C = 0 → (∑ e ∈ C, g e) ≠ 0 → d ≤ C.card)
    {w : Finset E → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (noise : IsLocalStochastic w (fun _ => p)) (hr : (2 * D : ℝ) ^ 2 * p < 1) :
    ∑ F with ∑ e ∈ F ∆ closedDecode ends (marks ends F), g e ≠ 0, w F ≤
      cutBound R.card D d p := by
  classical
  let Cs := cutWitnesses ends R d
  have count := count_cutWitnesses ends R hD hd deg
  refine le_trans ?_ ((BadFamily.prob_not_avoiding_le noise (BadFamily.halfBad Cs)).trans
    (BadFamily.enumerator_halfBad_le_ceil Cs hp (by positivity) (by positivity)
      hr count (fun _ h => (mem_filter.mp h).2.1)))
  refine sum_le_sum_of_subset_of_nonneg ?_ fun F _ _ => noise.nonneg F
  intro F hF
  have even : marks ends (F ∆ closedDecode ends (marks ends F)) = 0 := by
    rw [marks_symmDiff, (closedDecode_spec ends F).1, F2.vec_add_self]
  obtain ⟨C, sub, closed, ne, r, hgr, ls, walk, hc⟩ :=
    rooted ends good g _ even (mem_filter.mp hF).2
  refine mem_filter.mpr ⟨mem_univ _, (BadFamily.not_avoiding_halfBad_iff Cs F).mpr
    ⟨C, mem_filter.mpr ⟨mem_univ _, long C closed ne, ?_⟩, half ends F C sub closed⟩⟩
  exact mem_biUnion.mpr ⟨r, roots r hgr, mem_image.mpr ⟨ls, walk, hc⟩⟩

/-- Combining the two cycle parities preserves the full ceiling exponent.
The first term has an extra factor `1/x` at odd distance, and the second
has an extra factor `x p < 1/x` at even distance. -/
private theorem numerator_le (d : ℕ) {x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p)
    (hr : x ^ 2 * p < 1) :
    x ^ d * p ^ ((d + 1) / 2) + x ^ (d + 1) * p ^ ((d + 2) / 2) ≤
      (1 + 1 / x) * (x ^ 2 * p) ^ ((d + 1) / 2) := by
  rcases Nat.even_or_odd d with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · have h : x * p ≤ 1 / x := (le_div_iff₀ hx).mpr (by nlinarith)
    rw [show (m + m + 1) / 2 = m by omega, show (m + m + 2) / 2 = m + 1 by omega,
      show m + m = 2 * m by omega]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add_right h 1)
      (by positivity : 0 ≤ (x ^ 2 * p) ^ m))
    rw [pow_succ, pow_succ p, pow_mul, mul_pow]
    exact le_of_eq (by ring)
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 2) / 2 = m + 1 by omega, pow_succ x, pow_succ x, pow_succ x,
      pow_mul, mul_pow, pow_succ (x ^ 2)]
    apply le_of_eq
    field_simp
    ring

/-- Simplified bound expressed in terms of the paired-step ratio. -/
theorem cutBound_le_geometric {A D : ℕ} (d : ℕ) {p c : ℝ} (hD : 0 < D)
    (hp : 0 ≤ p) (hr : (2 * D : ℝ) ^ 2 * p < 1)
    (hc : (A : ℝ) / D * (1 + 1 / (2 * D)) ≤ c) :
    cutBound A D d p ≤ c * ((2 * D : ℝ) ^ 2 * p) ^ ((d + 1) / 2) / (1 - (2 * D : ℝ) ^ 2 * p) := by
  rw [cutBound, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hr.le)
  refine (mul_le_mul_of_nonneg_left (numerator_le d (by positivity) hp hr)
    (by positivity : 0 ≤ (A : ℝ) / D)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end MatchingDecoder

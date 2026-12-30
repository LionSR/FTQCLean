/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageInformation

/-!
# Independent missed detections of leakage

The two-layer law used in `LeakageInformation` exactly realizes a
physical start at rate `p` followed by a missed detection with probability
`μ`, independently on every wire and round. The identity is for the
whole pair of sets, including inactive wires, with no conditioning on a
positive-probability outcome. Overlap of the two auxiliary layers is
invisible to the decoder and does not enlarge the active footprint.
-/

open Finset IsLocalStochastic

namespace Toric.Extraction.Leakage.Partial

variable {L T : ℕ} {p μ : ℝ}

/-- Report probability. -/
def seen (p μ : ℝ) := p * (1 - μ)

/-- Probability of a start conditional on there being no report. -/
noncomputable def unseen (p μ : ℝ) := p * μ / (1 - seen p μ)

theorem seen_nonneg (hp : 0 ≤ p) (hu : μ ≤ 1) : 0 ≤ seen p μ :=
  mul_nonneg hp (sub_nonneg.mpr hu)

theorem seen_le (hp : 0 ≤ p) (hu : 0 ≤ μ) : seen p μ ≤ p :=
  mul_le_of_le_one_right hp (sub_le_self _ hu)

theorem unseen_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ μ) :
    0 ≤ unseen p μ := div_nonneg (mul_nonneg hp hu)
  (sub_nonneg.mpr ((seen_le hp hu).trans hp'))

theorem unseen_le (hp : 0 ≤ p) (hp' : p < 1) (hu : 0 ≤ μ) : unseen p μ ≤ 1 := by
  rw [unseen, div_le_one (sub_pos.mpr ((seen_le hp hu).trans_lt hp'))]
  unfold seen
  linarith

theorem miss_prob (hp : 0 ≤ p) (hp' : p < 1) (hu : 0 ≤ μ) :
    (1 - seen p μ) * unseen p μ = p * μ :=
  mul_div_cancel₀ _ (sub_pos.mpr ((seen_le hp hu).trans_lt hp')).ne'

theorem idle_prob (hp : 0 ≤ p) (hp' : p < 1) (hu : 0 ≤ μ) :
    (1 - seen p μ) * (1 - unseen p μ) = 1 - p := by
  rw [mul_sub, miss_prob hp hp' hu]
  unfold seen
  ring

/-- Law of independent reports on a given set of actual starts. -/
def reportLaw (μ : ℝ) (U V : Finset (Mech L T)) : ℝ :=
  if V ⊆ U then ∏ x ∈ U, if x ∈ V then 1 - μ else μ else 0

private theorem union_mass {X : Type*} [Fintype X] [DecidableEq X] (r : X → ℝ)
    {U V : Finset X} (h : V ⊆ U) :
    ∑ H with V ∪ H = U, faultWeight r H =
      (∏ x ∈ U \ V, r x) * ∏ x ∈ Uᶜ, (1 - r x) := by
  have hd : Disjoint (U \ V) Uᶜ := disjoint_left.mpr fun x hx hc =>
    (mem_compl.mp hc) (mem_sdiff.mp hx).1
  rw [← sum_faultWeight_forced r hd]
  congr 1
  ext H
  simp only [mem_filter,mem_univ,true_and,disjoint_left,mem_compl]
  constructor
  · rintro rfl
    refine ⟨fun x hx => ?_, fun x hx hx' => hx (mem_union_right _ hx')⟩
    exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
  · rintro ⟨h₁,h₂⟩
    ext x
    rw [mem_union]
    exact ⟨fun hx => hx.elim (fun hv => h hv)
        (fun hh => Classical.byContradiction fun hc => h₂ hc hh),
      fun hx => or_iff_not_imp_left.mpr fun hv => h₁ (mem_sdiff.mpr ⟨hx,hv⟩)⟩

private theorem report_mass (hp : 0 ≤ p) (hp' : p < 1) (hu : 0 ≤ μ)
    (U V : Finset (Mech L T)) :
    faultWeight (rate 0 (seen p μ)) V *
      ∑ H with V ∪ H = U, faultWeight (rate 0 (unseen p μ)) H =
      faultWeight (rate 0 p) U * reportLaw μ U V := by
  by_cases hs : V ⊆ U
  · rw [union_mass _ hs, reportLaw, ite_eq_left hs, faultWeight_eq_prod, faultWeight_eq_prod,
      ← Fintype.prod_ite_mem (U \ V), ← Fintype.prod_ite_mem Uᶜ, ← Fintype.prod_ite_mem U,
      ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    by_cases hv : x ∈ V
    · have hx := hs hv
      cases x <;> simp [hv,hx,rate,seen]
    · by_cases hx : x ∈ U
      · cases x <;> simp [hv,hx,rate,miss_prob hp hp' hu]
      · cases x <;> simp [hv,hx,rate,idle_prob hp hp' hu]
  · have he (H : Finset (Mech L T)) : V ∪ H ≠ U :=
      fun h => hs (h ▸ subset_union_left)
    simp [reportLaw, hs, he]

/-- **Exact joint law.** The first set is the physical union and the
second the reports. Every start is retained independently with
probability `1 - μ`. No extra information is transmitted. -/
theorem detection_law (hp : 0 ≤ p) (hp' : p < 1) (hu : 0 ≤ μ)
    (U V : Finset (Mech L T)) :
    ∑ S with erasureSet S = V ∧ active S = U,
      faultWeight (rates 0 (seen p μ) (unseen p μ)) S =
        faultWeight (rate 0 p) U * reportLaw μ U V := by
  unfold active
  rw [separate_sum _ _ (fun W H => W = V ∧ W ∪ H = U), ← report_mass hp hp' hu]
  refine sum_eq_single V ?_ (fun h => (h (mem_univ V)).elim) |>.trans ?_
  · intro W _ hw
    simp [hw]
  · simp

/-- The actual set of starts has exactly the independent mechanism
law on the original circuit. -/
theorem active_law (hp : 0 ≤ p) (hp' : p < 1) (hu : 0 ≤ μ) :
    Mechanism.mechanismLaw (active (L := L) (T := T))
      (faultWeight (rates 0 (seen p μ) (unseen p μ))) = faultWeight (rate 0 p) := by
  let G (x : Mech L T) := ({(false,x),(true,x)} : Finset (Bool × Mech L T))
  have he : active = hitBlocks G := by
    funext S
    ext x
    simp [active, mem_hitBlocks, G, or_iff_not_imp_left]
  have hd : Pairwise fun x y => Disjoint (G x) (G y) := by
    intro x y h
    simp [disjoint_left, G, h]
  have hr (x : Mech L T) :
      1 - ∏ a ∈ G x, (1 - rates 0 (seen p μ) (unseen p μ) a) = rate 0 p x := by
    cases x <;> simp [G, rates, rate, idle_prob hp hp' hu]
  rw [he]
  exact (hitBlocks_law _ G hd).trans (congrArg faultWeight (funext hr))

end Toric.Extraction.Leakage.Partial

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.ToricCutPercolation
import FTQCLean.FT.Counting.Percolation.ToricErasedPlane
import FTQCLean.FT.Counting.Percolation.ToricSitePercolation
import FTQCLean.FT.Noise.TailBounds.BoundedReplication
import FTQCLean.FT.Noise.Risk.ErasureInformation

/-!
# A winding plane of independently erased locations

This file gives a finite bound for the erasure experiment associated
with independent physical faults. Data edges are charged at the rate for
an entire column to survive. A single surviving check can obstruct four
edges. We give a cut bound charging these columns a fourth root,
and a site bound avoiding the root loss entirely. Full time blocks
use disjoint locations and give independent trials.
-/

open Finset IsLocalStochastic BinaryInformation LabelledCycles Toric.Percolation

namespace Toric.Spacetime.Erased

variable {L T B j : ℕ} {p q u v : ℝ}

theorem phenomRate_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) (i : Location L T) : 0 ≤ phenomRate p q i := by
  cases i
  · exact hp
  · exact hq

theorem phenomRate_le_one (hp : p ≤ 1) (hq : q ≤ 1) (i : Location L T) : phenomRate p q i ≤ 1 := by
  cases i
  · exact hp
  · exact hq

open Classical in
theorem witness_subset {x : Column L} {C : Finset (Location L T)}
    (hc : C ∈ witnesses T B j x) : C ⊆ column T B j x := by
  cases x with
  | inl e => exact (mem_singleton.mp hc).le
  | inr v =>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact singleton_subset_iff.mpr hi

theorem disjoint_columns (T B j : ℕ) {x y : Column L} (ne : x ≠ y) :
    Disjoint (column T B j x) (column T B j y) := by
  refine disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨t,-,rfl⟩ := mem_image.mp hi
  obtain ⟨s,-,e⟩ := mem_image.mp hi'
  exact ne (loc_inj e).2.symm

open Classical in
private theorem witness_rate (hfull : (j + 1) * B ≤ T) (hu : (1 - 2 * p) ^ (2 * B) ≤ u)
    (hv : 4 * B * (1 / 2 - q) ^ 2 ≤ v) (x : Column L) :
    ∑ C ∈ witnesses T B j x, ∏ i ∈ C, (1 - erasure (phenomRate p q) i) ≤
      Sum.elim (fun _ => u) (fun _ => v) x := by
  have hinj (y : Column L) : Function.Injective (fun t : Fin T => loc t y) :=
    fun _ _ e => (loc_inj e).1
  cases x with
  | inl e =>
    rw [witnesses, sum_singleton, column, prod_image (hinj _).injOn]
    simp only [erasure, phenomRate, loc, Sum.elim_inl, prod_const, Vote.times_card hfull]
    rw [show 1 - 4*p*(1-p) = (1-2 * p) ^ 2 by ring, ← pow_mul]
    exact hu
  | inr a =>
    rw [witnesses, sum_image (fun _ _ _ _ e => singleton_injective e)]
    rw [column, sum_image (hinj _).injOn]
    simp only [prod_singleton, erasure, phenomRate,
      loc, Sum.elim_inr, sum_const, Vote.times_card hfull, nsmul_eq_mul]
    linarith

theorem blocked_noise {w : Finset (Location L T) → ℝ}
    (h : IsLocalStochastic w (fun i => 1 - erasure (phenomRate p q) i))
    (hfull : (j + 1) * B ≤ T) (hu : (1 - 2 * p) ^ (2 * B) ≤ u)
    (hv : 4 * B * (1 / 2 - q) ^ 2 ≤ v) :
    IsLocalStochastic (fiberWeight (blocked B j) w) (Sum.elim (fun _ => u) fun _ => v) where
  nonneg _ := sum_nonneg fun _ _ => h.nonneg _
  sum_eq_one := by rw [sum_fiberWeight, h.sum_eq_one]
  sum_superset_le R := by
    classical
    rw [sum_fiberWeight_filter]
    refine (h.sum_le_prod_of_disjoint_witness R (witnesses T B j)
      (fun F => R ⊆ blocked B j F) ?_).trans (prod_le_prod₀
        (fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun i _ => h.rate_nonneg i)
        fun x _ => witness_rate hfull hu hv x)
    intro F hR
    choose! g hg hs using fun x hx => (mem_filter.mp (hR (show x ∈ R from hx))).2
    exact ⟨g,fun x hx => ⟨hg x hx, hs x hx⟩,fun x hx y hy ne =>
      (disjoint_columns T B j ne).mono (witness_subset (hg x hx)) (witness_subset (hg y hy))⟩

private def cap : Column L → ℕ := Sum.elim (fun _ => 1) (fun _ => 4)

private theorem cap_bound [NeZero L] (x : Column L) :
    (univ.filter fun e => x ∈ causes e).card ≤ cap x := by
  cases x with
  | inl d =>
    refine le_trans (card_le_card (t := {d}) ?_) (by simp [cap])
    intro e he
    simpa [causes, eq_comm] using he
  | inr a =>
    refine le_trans (card_le_card ?_) (degreeIn_edgeEnds_le_four a)
    intro e he
    simpa [causes, Incident, eq_comm] using he

theorem missing_noise (hL : 2 ≤ L) {w : Finset (Location L T) → ℝ}
    (h : IsLocalStochastic w (fun i => 1 - erasure (phenomRate p q) i))
    (hfull : (j + 1) * B ≤ T) (hu : (1 - 2 * p) ^ (2 * B) ≤ u)
    (hv : 4 * B * (1 / 2 - q) ^ 2 ≤ v ^ 4) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hr : u + 2 * v < 1 / 3) :
    IsLocalStochastic (fiberWeight (missing B j) w) (fun _ => u + 2 * v) := by
  have : NeZero L := ⟨by omega⟩
  have hn := blocked_noise h hfull hu hv
  have hb := fiberWeight_of_replication h.nonneg hn (missing B j) causes
    (fun _ _ he => (mem_filter.mp he).2) cap cap_bound
    (Sum.elim (fun _ => u) fun _ => v) (by rintro (_|_) <;> assumption)
    (by rintro (_|_) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith)
    (by rintro (_|_) <;> simp [cap])
  refine hb.mono fun e => ?_
  rw [causes, sum_insert (by simp), sum_pair (by simpa using edgeEnds_ne hL e)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  linarith

private theorem law_compl (w : Finset (Location L T) → ℝ) (B j : ℕ) :
    fiberWeight (missing B j) (fun F => w Fᶜ) = fun F => fiberWeight (plane B j) w Fᶜ := by
  let e : Equiv.Perm (Finset (Location L T)) :=
    ⟨Compl.compl, Compl.compl, compl_compl, compl_compl⟩
  funext F
  unfold fiberWeight
  rw [sum_filter, sum_filter]
  conv => lhs; rw [← Equiv.sum_comp e]
  simp [e, plane]

/-- Bound for a single full block. Columns belonging to data and checks
have different lengths as witnesses of non-erasure. -/
theorem prob_dual_plane (hL : 2 ≤ L) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hfull : (j + 1) * B ≤ T)
    (hu : (1 - 2 * p) ^ (2 * B) ≤ u) (hv : 4 * B * (1 / 2 - q) ^ 2 ≤ v ^ 4)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hr : u + 2 * v < 1 / 3) (o : Bool) :
    eventProb (faultWeight (erasure (phenomRate p q))) (fun E : Finset (Location L T) =>
      Wraps o (dualEdges (plane B j E)ᶜ)) ≤ cutWrapBound L (u + 2 * v) := by
  classical
  have h := isLocalStochastic_faultWeight_compl
    (erasure_nonneg (phenomRate_nonneg (L := L) (T := T) hp hq) (phenomRate_le_one hp' hq'))
    (erasure_le_one _)
  have hm := missing_noise hL h hfull hu hv hu0 hv0 hr
  rw [law_compl] at hm
  have hw := prob_dual_wraps_le
    (w := fiberWeight (plane (T := T) B j) (faultWeight (erasure (phenomRate p q)))) hm o
    (fun _ h' => prob_wraps_le_cut hL h' hr o)
  rwa [← sum_filter_eq_eventProb, sum_fiberWeight_filter, sum_filter_eq_eventProb] at hw

/-- Assign each obstructed data edge to one endpoint. There are just
two such edges at each site, in addition to its own readout column. -/
private def tag : Column L → Option (Site L)
  | .inl (.inl x) | .inl (.inr x) | .inr x => some x

private theorem tag_rate (u v : ℝ) (x : Site L) :
    linkRate tag (Sum.elim (fun _ => u) fun _ => v) x = 2 * u + v := by
  have eq : (univ.filter fun i => tag i = some x) =
      {Sum.inl (.inl x),Sum.inl (.inr x),Sum.inr x} := by
    ext i
    rw [mem_filter]
    rcases i with (y | y) | y <;> simp [tag]
  rw [linkRate, eq, sum_insert (by simp), sum_pair (by simp)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

private theorem tagged {e : Edge L} {x : Column L} (hx : x ∈ causes e) :
    ∃ y, tag x = some y ∧ Incident edgeEnds e y := by
  simp only [causes,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rcases e with ⟨i,j⟩ | ⟨i,j⟩
    · exact ⟨_,rfl,.inr rfl⟩
    · exact ⟨_,rfl,.inl rfl⟩
  · exact ⟨_,rfl,.inl rfl⟩
  · exact ⟨_,rfl,.inr rfl⟩

private theorem site_obstruction {o : Bool} {F : Finset (Location L T)}
    (h : Wraps o (dualEdges (missing B j F))) :
    Sites.blocks o (labelSet tag (blocked B j F)) := by
  refine ⟨_, h, fun e he => ?_⟩
  obtain ⟨x,hx,hb⟩ := (mem_filter.mp (mem_dualEdges.mp he)).2
  obtain ⟨y,eq,hi⟩ := tagged hx
  exact ⟨y,mem_labelSet.mpr ⟨x,hb,eq⟩,hi⟩

/-- **A single block via site percolation.** Only `2u + v` enters the
site estimate, where `v` bounds the probability of any surviving check
in a column. In particular, this approach avoids the fourth root. -/
theorem prob_dual_plane_sites (hL : 2 ≤ L) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hfull : (j + 1) * B ≤ T)
    (hu : (1 - 2 * p) ^ (2 * B) ≤ u) (hv : 4 * B * (1 / 2 - q) ^ 2 ≤ v) (o : Bool) :
    eventProb (faultWeight (erasure (phenomRate p q))) (fun E : Finset (Location L T) =>
      Wraps o (dualEdges (plane B j E)ᶜ)) ≤ Sites.bound L (2 * u + v) := by
  classical
  let w : Finset (Location L T) → ℝ := faultWeight (erasure (phenomRate p q))
  have h : IsLocalStochastic (fun F => w Fᶜ) (fun i => 1 - erasure (phenomRate p q) i) :=
    isLocalStochastic_faultWeight_compl
      (erasure_nonneg (phenomRate_nonneg hp hq) (phenomRate_le_one hp' hq')) (erasure_le_one _)
  have hn := (blocked_noise h hfull hu hv).pushWeight tag
  have hh := Sites.prob_blocks_le hL (hn.mono (fun x => (tag_rate u v x).le)) o
  rw [← sum_filter_eq_eventProb, sum_pushWeight, sum_fiberWeight_filter] at hh
  refine le_trans ?_ hh
  rw [← sum_filter_eq_eventProb, sum_filter,
    ← Equiv.sum_comp (Function.Involutive.toPerm compl compl_involutive), ← sum_filter]
  simp only [Function.Involutive.coe_toPerm, plane, compl_compl]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun F _ _ => h.nonneg F
  intro F hF
  exact mem_filter.mpr ⟨mem_univ _,site_obstruction (mem_filter.mp hF).2⟩

private def timeOf : Location L T → Fin T := Sum.elim Prod.fst Prod.fst

private def window (L T a b : ℕ) : Finset (Location L T) :=
  univ.filter fun i => a ≤ (timeOf i).val ∧ (timeOf i).val < b

private theorem plane_inter (B j : ℕ) {a b : ℕ} (ha : a ≤ j * B) (hb : (j + 1) * B ≤ b)
    (E : Finset (Location L T)) :
    plane B j E = plane B j (E ∩ window L T a b) := by
  suffices blocked B j Eᶜ = blocked B j (E ∩ window L T a b)ᶜ by
    unfold plane missing
    rw [this]
  ext x
  simp only [blocked, mem_filter, mem_univ, true_and]
  apply exists_congr
  intro C
  refine and_congr_right fun hc => ⟨fun hs => hs.trans (compl_le_compl (inter_subset_left)),
    fun hs i hi => ?_⟩
  have hw : i ∈ window L T a b := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (witness_subset hc hi)
    have he : timeOf (loc t x) = t := by cases x <;> rfl
    rw [window, mem_filter, he]
    exact ⟨mem_univ _, ha.trans (Vote.mem_times.mp ht).1, (Vote.mem_times.mp ht).2.trans_le hb⟩
  exact mem_compl.mpr fun he => mem_compl.mp (hs hi) (mem_inter.mpr ⟨he,hw⟩)

/-- A dual obstruction in each of the first `M` blocks. -/
def obstructed (B M : ℕ) (o : Bool) (E : Finset (Location L T)) : Prop :=
  ∀ j < M, Wraps o (dualEdges (plane B j E)ᶜ)

private theorem obstructed_inter (B M : ℕ) (o : Bool) (E : Finset (Location L T)) :
    obstructed B M o E ↔ obstructed B M o (E ∩ window L T 0 (M * B)) := by
  unfold obstructed
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [← plane_inter B j (Nat.zero_le _) (Nat.mul_le_mul_right B hj)]

/-- Independent trials in disjoint time windows. Even a decoder which
uses the whole history has to contend with all these trials. -/
theorem prob_obstructed_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    {M : ℕ} (hfull : M * B ≤ T) {r : ℝ} (hr : 0 ≤ r) (o : Bool)
    (single : ∀ j, (j + 1) * B ≤ T → eventProb (faultWeight (erasure (phenomRate p q)))
      (fun E : Finset (Location L T) => Wraps o (dualEdges (plane B j E)ᶜ)) ≤ r) :
    eventProb (faultWeight (erasure (phenomRate p q))) (obstructed (L := L) (T := T) B M o) ≤
      r ^ M := by
  classical
  induction M with
  | zero =>
    have he : obstructed (L := L) (T := T) B 0 o = fun _ => True :=
      funext fun _ => propext (by simp [obstructed])
    simp [he, eventProb, sum_faultWeight]
  | succ M ih =>
    have he : obstructed (L := L) (T := T) B (M + 1) o = fun E =>
        obstructed B M o E ∧ Wraps o (dualEdges (plane B M E)ᶜ) :=
      funext fun _ => propext (Nat.forall_lt_succ_right)
    have hd : Disjoint (window L T 0 (M * B)) (window L T (M * B) ((M+1) * B)) := by
      refine disjoint_left.mpr fun _ h1 h2 => ?_
      exact (mem_filter.mp h1).2.2.not_ge (mem_filter.mp h2).2.1
    rw [he, AdversarialExamples.eventProb_and_eq_mul _ hd (obstructed_inter B M o)
      (fun E => by rw [← plane_inter B M le_rfl le_rfl E]), pow_succ]
    refine mul_le_mul (ih ((Nat.mul_le_mul_right B M.le_succ).trans hfull))
      (single M hfull) ?_ (pow_nonneg hr _)
    exact sum_nonneg fun _ _ => faultWeight_nonneg
      (erasure_nonneg (phenomRate_nonneg hp hq) (phenomRate_le_one hp' hq')) (erasure_le_one _) _

end Toric.Spacetime.Erased

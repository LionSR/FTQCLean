/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.CheckClasses
import FTQCLean.Stabilizer.GeneratorSubset
import FTQCLean.FT.Noise.TailBounds.BinomialExcess

/-!
# An explicit overlap correction from the check degrees

For a loss group `j`, write `d j` for its check degree and `a j` for the rank of the local
restrictions. If each row meets at most `w` groups, its other groups all survive with
probability at least `z = (1-p)^(w-1)`. Each row beyond the first `a j` in the class that
loses exactly `j` contributes at least one independent surviving stabilizer. Thus in addition
to untouched rows one can count `p ∑ j, B(d j, a j, z)`, where `B` is expected binomial
excess. Discrete convexity then eliminates the degree sequence.
-/

open Finset Module Submodule binomialExcess

namespace GroupLoss

namespace CheckViews

variable {β κ V : Type*} [DecidableEq β] [AddCommGroup V] [Module F2 V]
  (P : CheckViews β κ V)

/-- Dimension of the restrictions to a loss group. -/
noncomputable def localRank (j : β) : ℕ :=
  finrank F2 (span F2 (Set.range (P.view {j})))

variable [Fintype κ]

/-- The checks that touch a given group. -/
def incident (j : β) : Finset κ := univ.filter fun i => j ∈ P.flags i

/-- Each occurrence above the local rank supplies an extra surviving dimension. -/
theorem classMass_singleton_ge [FiniteDimensional F2 V] [DecidableEq κ] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    {w : ℕ} (hw : ∀ i, (P.flags i).card ≤ w) (j : β) {a : ℕ}
    (ha : P.localRank j ≤ a) :
    p * binomialExcess (P.incident j).card a ((1 - p) ^ (w - 1)) ≤
      P.classMass (fun _ => p) {j} := by
  let u (i : κ) := ∏ _k ∈ P.flags i \ {j}, (1 - p)
  have hu (i : κ) : u i ≤ 1 :=
    prod_le_one₀ (fun _ _ => sub_nonneg.2 hp') (fun _ _ => sub_le_self _ hp)
  have hu₀ (i : κ) : 0 ≤ u i := prod_nonneg fun _ _ => sub_nonneg.2 hp'
  have hz (i : κ) (hi : i ∈ P.incident j) : (1 - p) ^ (w - 1) ≤ u i := by
    unfold u
    rw [prod_const, sdiff_singleton_eq_erase, card_erase_of_mem (mem_filter.1 hi).2]
    exact pow_le_pow_of_le_one (sub_nonneg.2 hp') (sub_le_self _ hp)
      (Nat.sub_le_sub_right (hw i) _)
  have hs (A : Finset κ) : ((A.card - a : ℕ) : ℝ) ≤ P.relations {j} A := by
    have hle : span F2 ((P.view {j}) '' (A : Set κ)) ≤
        span F2 (Set.range (P.view {j})) :=
      span_mono (Set.image_subset_range _ _)
    exact Nat.cast_le.2 (Nat.sub_le_sub_left ((Submodule.finrank_mono hle).trans ha) _)
  simp only [classMass, prod_singleton, singleton_subset_iff]
  refine mul_le_mul_of_nonneg_left ?_ hp
  apply (le_of_rates (P.incident j) a (pow_nonneg (sub_nonneg.2 hp') _) hu hz).trans
  exact sum_le_sum fun V _ => mul_le_mul_of_nonneg_left (hs _) (faultWeight_nonneg hu₀ hu V)

variable [Fintype β]

/-- **Degree profile bound.** The second term counts cancellations on a single lost
group, beyond the expected number of directly surviving rows. -/
theorem mean_ge_profile [FiniteDimensional F2 V] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {w : ℕ} (hw : ∀ i, (P.flags i).card ≤ w)
    {a : β → ℕ} (ha : ∀ j, P.localRank j ≤ a j) :
    (∑ i, (1 - p) ^ (P.flags i).card) +
      p * (∑ j, binomialExcess (P.incident j).card (a j) ((1 - p) ^ (w - 1))) ≤
        P.meanNullity (fun _ => p) := by
  classical
  let D := (univ : Finset β).image fun j => ({j} : Finset β)
  have h0 : (∅ : Finset β) ∉ D := by simp [D]
  have h := sum_le_sum_of_subset_of_nonneg (f := P.classMass (fun _ => p))
    (subset_univ (insert ∅ D)) (fun E _ _ =>
      P.classMass_nonneg (fun _ => hp) (fun _ => hp') E)
  rw [sum_insert h0, classMass_empty, sum_image fun _ _ _ _ hxy => singleton_injective hxy] at h
  simp only [prod_const] at h
  rw [mul_sum]
  apply le_trans _ (h.trans (P.sum_classMass_le (fun _ => hp) (fun _ => hp')))
  exact add_le_add le_rfl (sum_le_sum fun j _ => P.classMass_singleton_ge hp hp' hw j (ha j))

omit [Module F2 V] in
/-- Count incidences by rows or by groups. -/
theorem sum_incident_card :
    ∑ j, ((P.incident j).card : ℝ) = ∑ i, ((P.flags i).card : ℝ) := by
  have h (j : β) : ((P.incident j).card : ℝ) =
      ∑ i, if j ∈ P.flags i then (1 : ℝ) else 0 := (sum_boole _ _).symm
  simp_rw [h]
  rw [sum_comm]
  simp

end CheckViews

/-- Lower bound from a supporting line at any trial count `t`. Here `w` bounds the number
of groups per check, `a` bounds local rank, `r` counts independent rows and `m` counts
groups. The best choice of `t` is near `wr/m`. -/
noncomputable def checkFloor (p : ℝ) (w a t : ℕ) (r m : ℝ) : ℝ :=
  let z := (1 - p) ^ (w - 1)
  r * (1 - p) ^ w + p * (m * binomialExcess t a z + slope t a z * (w * r - t * m))

/-- The line through the threshold exhibits an explicit improvement when `wr > am`. -/
theorem checkFloor_threshold (p : ℝ) (w a : ℕ) (r m : ℝ) :
    checkFloor p w a a r m = r * (1 - p) ^ w +
      p * ((1 - p) ^ (w - 1)) ^ (a + 1) * (w * r - a * m) := by
  simp only [checkFloor, threshold, slope_threshold]
  ring

/-- Lowering a row's weight by one increases its direct survival by at least
`p(1-p)^(w-1)`. -/
theorem short_row_bonus {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {w d : ℕ} (hd : d ≤ w)
    {s : ℝ} (hs : s ≤ (1 - p) ^ (w - 1)) :
    (1 - p) ^ w + p * s * (w - (d : ℝ)) ≤ (1 - p) ^ d := by
  induction hd using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    have h : s ≤ (1 - p) ^ i := hs.trans (pow_le_pow_of_le_one
      (sub_nonneg.2 hp') (sub_le_self _ hp) (by omega))
    rw [pow_succ, Nat.cast_succ] at ih
    linarith [mul_le_mul_of_nonneg_left h hp]

/-- **Degree-free overlap bound.** Shorter rows can be counted as if they
had maximal weight. Each unit of unused local rank contributes an extra trial
to the supporting line. -/
theorem CheckViews.mean_ge_checkFloor {β κ V : Type*} [DecidableEq β] [Fintype β] [Fintype κ]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] (P : CheckViews β κ V)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {w a : ℕ} (hw : ∀ i, (P.flags i).card ≤ w)
    (u : β → ℕ) (ha : ∀ j, P.localRank j + u j ≤ a) (t : ℕ) :
    checkFloor p w a t (Fintype.card κ) (Fintype.card β) +
      p * slope t a ((1 - p) ^ (w - 1)) * ∑ j, (u j : ℝ) ≤
        P.meanNullity (fun _ => p) := by
  let z := (1 - p) ^ (w - 1)
  have hz : 0 ≤ z := pow_nonneg (sub_nonneg.2 hp') _
  have hz' : z ≤ 1 := pow_le_one₀ (sub_nonneg.2 hp') (sub_le_self _ hp)
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    short_row_bonus hp hp' (hw i) (slope_mem hz hz' t a).2
  have h₂ := sum_le_sum (s := univ) fun j _ =>
    (tangent hz hz' t ((P.incident j).card + u j) a).trans (shift_le hz hz' (ha j) _)
  simp only [Nat.cast_add, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    sum_sub_distrib] at h₁ h₂
  rw [P.sum_incident_card] at h₂
  apply le_trans _ (P.mean_ge_profile hp hp' hw (a := P.localRank) (fun _ => le_rfl))
  change _ ≤ _ + p * (∑ j, binomialExcess (P.incident j).card (P.localRank j) z)
  simp only [checkFloor, z] at h₁ h₂ ⊢
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hp]

variable {ι β κ : Type*} [Fintype ι] [DecidableEq β] (b : ι → β)
  (g : κ → Symp ι F2) [DecidableEq ι]

/-- At most two independent Pauli bits per qubit in a group. -/
theorem localRank_le (j : β) : (stabilizerViews b g).localRank j ≤ 2 * (Fintype.preimage b {j}).card
    := by
  rw [← Symp.finrank_supported]
  refine Submodule.finrank_mono (span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact Symp.restrict_mem_supported _ _

variable [Fintype β]

/-- The product of the independent-row estimate and the group loss rates
gives a correction with no bound on checks per group. -/
theorem meanSurviving_ge_checkFloor [Fintype κ] (S : StabCode ι) (hmem : ∀ i, g i ∈ S.hat)
    (hli : LinearIndependent F2 g) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {w : ℕ} (hw : ∀ i, (blocks b (g i)).card ≤ w)
    {a : ℕ} (ha : ∀ j, (stabilizerViews b g).localRank j ≤ a) (t : ℕ) :
    checkFloor p w a t (Fintype.card κ) (Fintype.card β) ≤
      meanSurviving b S (fun _ => p) := by
  have h := (stabilizerViews b g).mean_ge_checkFloor hp hp' hw (fun _ => 0) ha t
  simp only [Nat.cast_zero, sum_const_zero, mul_zero, add_zero] at h
  exact h.trans (meanNullity_le b g S hmem hli (fun _ => hp) (fun _ => hp'))

/-- **Generator form.** A spanning list may contain redundant or repeated checks.
Only a basis extracted from that list is counted. -/
theorem meanSurviving_ge_of_generated (S : StabCode ι) {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {w : ℕ} (hw : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    {a : ℕ} (ha : ∀ j, 2 * (Fintype.preimage b {j}).card ≤ a) (t : ℕ) :
    checkFloor p w a t S.rank (Fintype.card β) ≤ meanSurviving b S (fun _ => p) := by
  obtain ⟨u, he, hli⟩ := hM.exists_hat_basis
  let v (i : Fin S.rank) := (M (u i)).toSymp
  have hm (i : Fin S.rank) : v i ∈ S.hat := by
    rw [← he]
    exact subset_span (Set.mem_range_self (f := v) i)
  have h := meanSurviving_ge_checkFloor b v S hm hli hp hp' (fun i => hw (u i))
    (fun j => (localRank_le b v j).trans (ha j)) t
  rwa [Fintype.card_fin] at h

omit [DecidableEq ι] in
/-- **Finite-length mean leakage bound** for an arbitrary generating list. -/
theorem meanLogical_ge_of_generated (S : StabCode ι) {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    {w : ℕ} (hw : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    {a : ℕ} (ha : ∀ j, 2 * (Fintype.preimage b {j}).card ≤ a) (t : ℕ) :
    2 * p * Fintype.card ι - S.rank +
      (1 - 2 * p) / (1 - p) * checkFloor p w a t S.rank (Fintype.card β) ≤
        meanLogical b S (fun _ => p) := by
  classical
  have he : (S.rank : ℝ) + S.numLogical = Fintype.card ι := by
    exact_mod_cast S.rank_add_numLogical
  have hs := meanSurviving_ge_of_generated b S hM hp (by linarith) hw ha t
  have hc : 0 ≤ (1 - 2 * p) / (1 - p) := div_nonneg (by linarith) (by linarith)
  apply le_trans _ (meanLogical_ge_uniform b S hp hp')
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hs hc)

end GroupLoss

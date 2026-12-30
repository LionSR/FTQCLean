/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority votes and adaptive labels under local stochastic noise

Two operations for coarse graining a syndrome record. Disjoint votes over
readout bits give a new joint local-stochastic bound with the original data
faults, even if the readout and data faults are dependent. Each fault can
then be assigned a single label chosen after seeing the entire history.

The first argument extends the exponential-moment bound of
Dennis–Kitaev–Landahl–Preskill (quant-ph/0110143, §5.2) by allowing
prescribed data faults alongside the readout tail. The second extends
`IsLocalStochastic.pushWeight` to adaptive assignments.
-/

open Finset

namespace IsLocalStochastic

variable {X Y Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Ω]

/-- The law of an arbitrary random set on a finite sample space. -/
noncomputable def mapLaw (w : Ω → ℝ) (A : Ω → Finset X) (S : Finset X) :=
  ∑ ω with A ω = S, w ω

theorem sum_mapLaw (w : Ω → ℝ) (A : Ω → Finset X) (P : Finset X → Prop) [DecidablePred P] :
    ∑ S with P S, mapLaw w A S = ∑ ω with P (A ω), w ω := by
  unfold mapLaw
  rw [sum_fiberwise_eq_sum_filter]
  simp

/-- A bound on the moment of the number of readout faults on `R` jointly
with the occurrence of any fixed disjoint set `S` of faults. -/
theorem prod_moment_with_subset_le {w : Finset X → ℝ} {p : X → ℝ}
    (noise : IsLocalStochastic w p) (S R : Finset X) (disj : Disjoint S R)
    {a : ℝ} (ha : 0 ≤ a) :
    ∑ F with S ⊆ F, w F * ∏ i ∈ R, (1 + if i ∈ F then a else 0) ≤
      (∏ i ∈ S, p i) * ∏ i ∈ R, (1 + p i * a) := by
  have term (F U : Finset X) : (∏ i ∈ U, if i ∈ F then a else 0) =
      if U ⊆ F then a ^ U.card else 0 := by
    by_cases h : U ⊆ F
    · rw [ite_eq_left h, ← prod_const]
      exact prod_congr rfl fun i hi => ite_eq_left (h hi)
    · rw [ite_eq_right h]
      obtain ⟨i, hi, hn⟩ := not_subset.mp h
      exact prod_eq_zero hi (ite_eq_right hn)
  simp_rw [prod_one_add, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun U hU => ?_
  simp_rw [term, mul_ite, mul_zero]
  rw [← sum_filter, filter_filter, ← sum_mul, prod_mul_distrib, prod_const, ← mul_assoc,
    ← prod_union (disj.mono_right (mem_powerset.mp hU))]
  simp_rw [← union_subset_iff]
  exact mul_le_mul_of_nonneg_right (noise.sum_superset_le _) (pow_nonneg ha _)

/-- The vote factor `1 - 2 (1/2-q)²`. The moment base `1 + 2 (1/2-q)`
avoids division by the readout rate, including at `q = 0`. -/
noncomputable def voteFactor (q : ℝ) : ℝ := 1 - 2 * (1 / 2 - q) ^ 2

theorem voteFactor_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    0 ≤ voteFactor q := by
  unfold voteFactor
  nlinarith

/-- A majority tail on at most `n` bits, counting ties as bad and allowing
a simultaneous set of arbitrary other faults. Missing bits count as correct. -/
theorem sum_majority_with_subset_le {w : Finset X → ℝ} {p : X → ℝ}
    (noise : IsLocalStochastic w p) (S R : Finset X) (disj : Disjoint S R)
    {n : ℕ} (hn : R.card ≤ n) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (rate : ∀ i ∈ R, p i ≤ q) :
    ∑ F with S ⊆ F ∧ n ≤ 2 * (R ∩ F).card, w F ≤ (∏ i ∈ S, p i) * voteFactor q ^ n := by
  let b := 1 + 2 * (1 / 2 - q)
  have hb : 1 ≤ b := by unfold b; linarith
  have hb0 : 0 < b := by linarith
  have ha : 0 ≤ b ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hb)
  have score (F : Finset X) :
      (∏ i ∈ R, (1 + if i ∈ F then b ^ 2 - 1 else 0)) = b ^ (2 * (R ∩ F).card) := by
    rw [pow_mul, ← prod_const, ← filter_mem_eq_inter, prod_filter]
    exact prod_congr rfl fun i _ => by by_cases hi : i ∈ F <;> simp [hi]
  have eq : 1 + q * (b ^ 2 - 1) = voteFactor q * b := by unfold voteFactor b; ring
  have hprod : 0 ≤ ∏ i ∈ S, p i := prod_nonneg fun i _ => noise.rate_nonneg i
  apply le_of_mul_le_mul_right _ (pow_pos hb0 n)
  rw [sum_mul]
  calc
    _ ≤ ∑ F with S ⊆ F, w F * ∏ i ∈ R, (1 + if i ∈ F then b ^ 2 - 1 else 0) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_ |>.trans' (sum_le_sum ?_)
      · exact fun F h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
      · intro F _ _
        rw [score]
        exact mul_nonneg (noise.nonneg F) (by positivity)
      · intro F hF
        rw [score]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (mem_filter.mp hF).2.2)
          (noise.nonneg F)
    _ ≤ _ := noise.prod_moment_with_subset_le S R disj ha
    _ ≤ (∏ i ∈ S, p i) * ∏ _i ∈ R, (1 + q * (b ^ 2 - 1)) := by
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀
        (fun i _ => by have := noise.rate_nonneg i; positivity)
        fun i hi => by gcongr; exact rate i hi) hprod
    _ ≤ (∏ i ∈ S, p i) * (1 + q * (b ^ 2 - 1)) ^ n := by
      rw [prod_const]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by nlinarith) hn) hprod
    _ = _ := by rw [eq, mul_pow, mul_assoc]

/-- Keep each data fault and flag the votes with at least half the nominal
number of readouts faulty. -/
def voteSet {D R : Type*} [DecidableEq D] [DecidableEq R] (n : ℕ)
    (bits : Y → Finset (D ⊕ R)) (F : Finset (D ⊕ R)) : Finset (D ⊕ Y) :=
  F.toLeft.disjSum (univ.filter fun y => n ≤ 2 * (bits y ∩ F).card)

/-- **Joint majority reduction.** The vote events and the unchanged data
events satisfy one local-stochastic law, with no conditional independence
assumptions. The bits in different votes must be disjoint. -/
theorem voteSet_noise {D R : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    {p : D → ℝ} {q : ℝ} {w : Finset (D ⊕ R) → ℝ}
    (noise : IsLocalStochastic w (Sum.elim p fun _ => q)) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (n : ℕ) (bits : Y → Finset (D ⊕ R)) (size : ∀ y, (bits y).card ≤ n)
    (readout : ∀ y i, i ∈ bits y → i.isRight)
    (disj : ∀ y y', y ≠ y' → Disjoint (bits y) (bits y')) :
    IsLocalStochastic (mapLaw w (voteSet n bits)) (Sum.elim p fun _ => voteFactor q ^ n) where
  nonneg _ := sum_nonneg fun ω _ => noise.nonneg ω
  sum_eq_one := by unfold mapLaw; rw [sum_fiberwise, noise.sum_eq_one]
  sum_superset_le A := by
    let S := A.toLeft.map (Function.Embedding.inl : D ↪ D ⊕ R)
    let U := A.toRight.biUnion bits
    have hu : U.card ≤ n * A.toRight.card :=
      (card_biUnion_le_card_mul _ _ _ fun y _ => size y).trans_eq (mul_comm _ _)
    have hdisj : Disjoint S U := by
      rw [disjoint_left]
      intro i hi hU
      obtain ⟨x, _, rfl⟩ := mem_map.mp hi
      obtain ⟨y, _, hy⟩ := mem_biUnion.mp hU
      exact Bool.false_ne_true (readout y _ hy)
    have hr : ∀ i ∈ U, Sum.elim p (fun _ => q) i ≤ q := by
      intro i hi
      obtain ⟨y, _, hy⟩ := mem_biUnion.mp hi
      cases i with
      | inl x => exact (Bool.false_ne_true (readout y _ hy)).elim
      | inr _ => exact le_rfl
    rw [sum_mapLaw, prod_sum_eq_prod_toLeft_mul_prod_toRight]
    refine le_trans ?_ ((noise.sum_majority_with_subset_le S U hdisj hu hq hq' hr).trans_eq ?_)
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun F _ _ => noise.nonneg F
      intro F hF
      have h := (mem_filter.mp hF).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro i hi
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
        simpa [voteSet] using h (show Sum.inl x ∈ A by simpa using hx)
      · have each (y) (hy : y ∈ A.toRight) : n ≤ 2 * (bits y ∩ F).card := by
          simpa [voteSet] using h (show Sum.inr y ∈ A by simpa using hy)
        have hd : (A.toRight : Set Y).PairwiseDisjoint (fun y => bits y ∩ F) :=
          fun y _ z _ hyz => (disj y z hyz).mono inter_subset_left inter_subset_left
        have he : U ∩ F = A.toRight.biUnion fun y => bits y ∩ F := by
          ext i
          simp [U, ← and_assoc, exists_and_right]
        rw [he, card_biUnion hd, mul_sum, mul_comm n, ← sum_const_nat (s := A.toRight)
          (m := n) (f := fun _ => n) (fun _ _ => rfl)]
        exact sum_le_sum each
    · simp [S, pow_mul]

/-- **Adaptive labelling.** For each sample every fault has at most one
label. The assignment can depend on the entire sample, including information
outside the fault set. It suffices to bound the sum of rates of all possible
sources of each output label. A label may also cancel. -/
theorem mapLaw_of_adaptive {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {A : Ω → Finset X} {p : X → ℝ} (noise : IsLocalStochastic (mapLaw w A) p)
    (B : Ω → Finset Y) (f : Ω → X → Y) (src : Y → Finset X)
    (image : ∀ ω, B ω ⊆ (A ω).image (f ω)) (allowed : ∀ ω x, x ∈ src (f ω x)) :
    IsLocalStochastic (mapLaw w B) (fun y => ∑ x ∈ src y, p x) where
  nonneg _ := sum_nonneg fun ω _ => hw ω
  sum_eq_one := by
    have := noise.sum_eq_one
    unfold mapLaw at *
    rw [sum_fiberwise, ← this, sum_fiberwise]
  sum_superset_le C := by
    classical
    let E (S : Finset X) := ∃ g : X → Y, C ⊆ S.image g ∧ ∀ x, x ∈ src (g x)
    rw [sum_mapLaw]
    calc
      _ ≤ ∑ Φ with E Φ, mapLaw w A Φ := by
        rw [sum_mapLaw]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω hω
        exact mem_filter.mpr ⟨mem_univ _, f ω, (mem_filter.mp hω).2.trans (image ω), allowed ω⟩
      _ ≤ ∏ y ∈ C, ∑ S ∈ (src y).image (fun x => {x}), ∏ x ∈ S, p x := by
        refine noise.sum_le_prod_of_disjoint_witness _ _ E ?_
        rintro Φ ⟨g, hsub, hs⟩
        rcases C.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
        · exact ⟨fun _ => ∅, by simp, by simp⟩
        obtain ⟨x, -, -⟩ := mem_image.mp (hsub hy)
        have : Nonempty X := ⟨x⟩
        choose! a ha he using fun z hz => mem_image.mp (hsub (show z ∈ C from hz))
        refine ⟨fun z => {a z}, fun z hz => ?_, ?_⟩
        · have h := hs (a z)
          rw [he z hz] at h
          exact ⟨mem_image_of_mem _ h, singleton_subset_iff.mpr (ha z hz)⟩
        · intro z hz z' hz' hne
          rw [disjoint_singleton]
          exact fun e => hne ((he z hz).symm.trans ((congrArg g e).trans (he z' hz')))
      _ = _ := prod_congr rfl fun y _ => by
        rw [sum_image (fun _ _ _ _ e => singleton_injective e)]
        simp

end IsLocalStochastic

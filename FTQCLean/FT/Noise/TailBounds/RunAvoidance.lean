/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.HarrisMoment
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp

/-!
# When a line has no clear run

For m independent Bernoulli triggers, compare the probability of
hitting every D-slot window with the probability of no triggers at
all. Their ratio satisfies a renewal equation with total coefficient
D p / (1−p). Below one the ratio decays exponentially. Above one it
grows exponentially, even if both endpoints are required to fire.

We use both directions for sliding erasure channels, at *different*
window widths D.
-/

open Finset Filter

namespace RunAvoidance

/-- Every D-slot window inside the line has a trigger. -/
def Hits (D m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a, a + D ≤ m → ∃ b ∈ S, a ≤ b ∧ b < a + D

variable {D m : ℕ} {S : Finset ℕ} {t : ℝ}

open Classical in
private noncomputable def family (D m : ℕ) : Finset (Finset ℕ) :=
  (range m).powerset.filter (Hits D m)

private theorem mem_family : S ∈ family D m ↔ S ⊆ range m ∧ Hits D m S := by
  classical
  simp [family]

/-- Total weight in units of the empty configuration, for trigger odds t. -/
noncomputable def mass (D : ℕ) (t : ℝ) (m : ℕ) : ℝ :=
  ∑ S ∈ family D m, t ^ S.card

theorem mass_initial (hm : m < D) (t : ℝ) : mass D t m = (1 + t) ^ m := by
  have h : family D m = (range m).powerset := by
    ext S
    rw [mem_family, mem_powerset]
    exact and_iff_left (fun a ha => by omega)
  unfold mass
  rw [h]
  simpa only [prod_const, card_range] using
    (prod_one_add (f := fun _ => t) (range m)).symm

private theorem append {j : ℕ} (hj : j ≤ m) (hd : m < j + D) (hs : S ∈ family D j) :
    insert j S ∈ family D (m + 1) := by
  obtain ⟨h₁, h₂⟩ := mem_family.1 hs
  refine mem_family.2 ⟨?_, ?_⟩
  · intro b hb
    rw [mem_range]
    rcases mem_insert.1 hb with rfl | hb
    · omega
    have := mem_range.1 (h₁ hb)
    omega
  · intro a ha
    by_cases he : a + D ≤ j
    · obtain ⟨b, hb, hu⟩ := h₂ a he
      exact ⟨b, mem_insert_of_mem hb, hu⟩
    exact ⟨j, mem_insert_self _ _, by omega, by omega⟩

private theorem peel (hm : D ≤ m + 1) (hs : S ∈ family D (m + 1)) :
    ∃ j ≤ m, m < j + D ∧ j ∈ S ∧ S.erase j ∈ family D j := by
  obtain ⟨h₁, h₂⟩ := mem_family.1 hs
  obtain ⟨b, hb, hu, _⟩ := h₂ (m + 1 - D) (by omega)
  let j := S.max' ⟨b, hb⟩
  have hj : j ∈ S := S.max'_mem _
  have hle : b ≤ j := S.le_max' b hb
  have hlt := mem_range.1 (h₁ hj)
  refine ⟨j, by omega, by omega, hj, mem_family.2 ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨hne, ha'⟩ := mem_erase.1 ha
    exact mem_range.2 (lt_of_le_of_ne (S.le_max' a ha') hne)
  · intro a ha
    obtain ⟨c, hc, hv, hw⟩ := h₂ a (by omega)
    exact ⟨c, mem_erase.2 ⟨by omega, hc⟩, hv, hw⟩

private theorem le_last {j : ℕ} (hs : S ∈ (family D j).image (insert j)) :
    j ∈ S ∧ ∀ a ∈ S, a ≤ j := by
  obtain ⟨T, ht, rfl⟩ := mem_image.1 hs
  refine ⟨mem_insert_self _ _, fun a ha => ?_⟩
  rcases mem_insert.1 ha with rfl | ha
  · exact le_rfl
  exact (mem_range.1 ((mem_family.1 ht).1 ha)).le

/-- Partition by the last trigger. There are D possible terminal gaps. -/
theorem recurrence (hm : D ≤ m + 1) (t : ℝ) :
    mass D t (m + 1) = ∑ d ∈ range D, t * mass D t (m - d) := by
  let B (d : ℕ) := (family D (m - d)).image (insert (m - d))
  have hd : (range D : Set ℕ).PairwiseDisjoint B := by
    intro d hd e he hne
    refine disjoint_left.2 fun U hU hV => ?_
    obtain ⟨h₁, h₂⟩ := le_last (D := D) hU
    obtain ⟨h₃, h₄⟩ := le_last (D := D) hV
    have := h₂ _ h₃
    have := h₄ _ h₁
    simp only [mem_coe, mem_range] at hd he
    omega
  have hs : family D (m + 1) = (range D).biUnion B := by
    ext S
    rw [mem_biUnion]
    constructor
    · intro h
      obtain ⟨j, hj, ht, he, hS⟩ := peel hm h
      refine ⟨m - j, mem_range.2 (by omega), ?_⟩
      unfold B
      rw [show m - (m - j) = j by omega]
      exact mem_image.2 ⟨S.erase j, hS, insert_erase he⟩
    · rintro ⟨d, hd, h⟩
      obtain ⟨S, hS, rfl⟩ := mem_image.1 h
      have := mem_range.1 hd
      exact append (by omega) (by omega) hS
  unfold mass
  rw [hs, sum_biUnion hd]
  refine sum_congr rfl fun d _ => ?_
  have h (S : Finset ℕ) (hS : S ∈ family D (m - d)) : m - d ∉ S :=
    fun he => lt_irrefl _ (mem_range.1 ((mem_family.1 hS).1 he))
  unfold B
  rw [sum_image, mul_sum]
  · exact sum_congr rfl fun S hS => by rw [card_insert_of_notMem (h S hS), pow_succ']
  · intro S hs T ht he
    have h' := congrArg (fun U : Finset ℕ => U.erase (m - d)) he
    simpa only [erase_insert (h S hs), erase_insert (h T ht)] using h'

/-- In the contracting regime each additional D positions buy
another factor Dt. This includes t = 0. -/
theorem decay (hD : 0 < D) (ht : 0 ≤ t) (h : D * t ≤ 1)
    (k : ℕ) (hm : k * D ≤ m) : mass D t m ≤ (D * t) ^ k * (1 + t) ^ (D - 1) := by
  have hb : 0 ≤ (1 + t) ^ (D - 1) := by positivity
  have step {j : ℕ} (hj : D ≤ j + 1) {L : ℝ} (hs : ∀ d < D, mass D t (j - d) ≤ L) :
      mass D t (j + 1) ≤ D * t * L := by
    rw [recurrence hj, show (D : ℝ) * t * L = ∑ _d ∈ range D, t * L by
      rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]]
    exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hs d (mem_range.1 hd)) ht
  induction k generalizing m with
  | zero =>
    rw [pow_zero, one_mul]
    clear hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases he : m < D
      · rw [mass_initial he]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      obtain _ | j := m
      · omega
      exact (step (by omega : D ≤ j + 1) fun d _ => ih (j - d) (by omega)).trans
        (mul_le_of_le_one_left hb h)
  | succ k ih =>
    rw [Nat.succ_mul] at hm
    obtain _ | j := m
    · omega
    rw [pow_succ', mul_assoc]
    exact step (by omega) fun d hd => ih (by omega)

/-- Below threshold the probability of hitting every window is
eventually smaller than that of the empty configuration. -/
theorem eventually_mass_lt_one (hD : 0 < D) (ht : 0 ≤ t) (h : D * t < 1) :
    ∀ᶠ m in atTop, mass D t m < 1 := by
  have hc : 0 < (1 + t) ^ (D - 1) := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 hc) h
  filter_upwards [eventually_ge_atTop (k * D)] with m hm
  exact (decay hD ht h.le k hm).trans_lt ((lt_div_iff₀ hc).1 hk)

/-- Dual growth bound, including the non-contraction at the endpoint. -/
theorem growth (hD : 0 < D) (ht : 0 ≤ t) (h : 1 ≤ D * t)
    (k : ℕ) (hm : k * D ≤ m) : (D * t) ^ k ≤ mass D t m := by
  have step {j : ℕ} (hj : D ≤ j + 1) {L : ℝ} (hs : ∀ d < D, L ≤ mass D t (j - d)) :
      D * t * L ≤ mass D t (j + 1) := by
    rw [recurrence hj, show (D : ℝ) * t * L = ∑ _d ∈ range D, t * L by
      rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]]
    exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hs d (mem_range.1 hd)) ht
  induction k generalizing m with
  | zero =>
    rw [pow_zero]
    clear hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases he : m < D
      · rw [mass_initial he]
        exact one_le_pow₀ (by linarith)
      obtain _ | j := m
      · omega
      exact (le_mul_of_one_le_left zero_le_one h).trans
        (step (by omega : D ≤ j + 1) fun d _ => ih (j - d) (by omega))
  | succ k ih =>
    rw [Nat.succ_mul] at hm
    obtain _ | j := m
    · omega
    rw [pow_succ']
    exact step (by omega) fun d hd => ih (by omega)

private theorem weight_probability {p : ℝ} (hp : p < 1)
    (A : Finset (Fin m)) :
    faultWeight (fun _ => p) A = (p / (1 - p)) ^ A.card * (1 - p) ^ m := by
  have hq : 0 < 1 - p := sub_pos.2 hp
  have ha : A.card ≤ m := by simpa using card_le_univ A
  rw [faultWeight_eq_pow, Fintype.card_fin, div_pow, div_mul_eq_mul_div,
    eq_div_iff (pow_pos hq A.card).ne', mul_assoc, ← pow_add, Nat.sub_add_cancel ha]

open Classical in
theorem prob_hits_eq {p : ℝ} (hp : p < 1) (D m : ℕ) :
    (∑ A : Finset (Fin m) with Hits D m (A.map Fin.valEmbedding), faultWeight (fun _ => p) A) =
      mass D (p / (1 - p)) m * (1 - p) ^ m := by
  simp_rw [weight_probability hp]
  rw [← sum_mul]
  congr 1
  refine sum_bij (fun A _ => A.map Fin.valEmbedding) ?_
    (fun A _ B _ he => Finset.map_injective Fin.valEmbedding he) ?_ (fun A _ => by rw [card_map])
  · intro A hA
    refine mem_family.2 ⟨?_, (mem_filter.1 hA).2⟩
    intro j hj
    obtain ⟨b, _, rfl⟩ := mem_map.1 hj
    exact mem_range.2 b.isLt
  · intro S hS
    obtain ⟨hs, hh⟩ := mem_family.1 hS
    have hsub : ∀ a ∈ S, a < m := fun a ha => mem_range.1 (hs ha)
    refine ⟨S.attachFin hsub, mem_filter.2 ⟨mem_univ _, ?_⟩, map_valEmbedding_attachFin hsub⟩
    rwa [map_valEmbedding_attachFin]

/-- A chain starts at zero, stays inside the line and reaches every
suffix within D steps. In particular the last position is occupied. -/
def Chain (D m : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range m ∧ 0 ∈ S ∧ ∀ a < m, ∃ b ∈ S, a ≤ b ∧ b < a + D

private theorem endpoints {A : Finset (Fin m)} (hm : 1 < m)
    (he : ({⟨0, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) ⊆ A)
    (hh : Hits D m (A.map Fin.valEmbedding)) : Chain D m (A.map Fin.valEmbedding) := by
  refine ⟨?_, mem_map.2 ⟨⟨0, by omega⟩, he (mem_insert_self _ _), rfl⟩, ?_⟩
  · intro j hj
    obtain ⟨b, _, rfl⟩ := mem_map.1 hj
    exact mem_range.2 b.isLt
  · intro a ha
    by_cases hb : a + D ≤ m
    · exact hh a hb
    exact ⟨m - 1, mem_map.2 ⟨⟨m - 1, by omega⟩, he (mem_insert_of_mem
      (mem_singleton_self _)), rfl⟩, by omega, by omega⟩

open Classical in
/-- When (D + 1)p > 1, configurations with both endpoints present and
no gap longer than D are eventually likelier than the empty configuration. -/
theorem eventually_prob_gt_empty (hD : 0 < D) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : 1 < (D + 1 : ℝ) * p) :
    ∀ᶠ m : ℕ in atTop, faultWeight (fun _ => p) (∅ : Finset (Fin m)) <
      ∑ A : Finset (Fin m) with Chain D m (A.map Fin.valEmbedding), faultWeight (fun _ => p) A := by
  have hq : 0 < 1 - p := sub_pos.2 hp'
  have h' : 1 < D * (p / (1 - p)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hq]
    linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (p ^ 2)) h'
  filter_upwards [eventually_ge_atTop (k * D), eventually_gt_atTop 1] with m hm hm'
  let E : Finset (Fin m) := {⟨0, by omega⟩, ⟨m - 1, by omega⟩}
  let P := fun A : Finset (Fin m) => Hits D m (A.map Fin.valEmbedding)
  have hP : Monotone P := by
    intro A C hAC hh a ha
    obtain ⟨b, hb, hu⟩ := hh a ha
    exact ⟨b, map_subset_map.2 hAC hb, hu⟩
  have hE : Monotone (fun A => E ⊆ A) := fun _ _ hAC he => he.trans hAC
  have he := BernoulliLaplace.prob_inter_ge (p := fun _ => p) (fun _ => hp.le)
    (fun _ => hp'.le) _ _ hE hP
  dsimp only [P] at he
  have hc : E.card = 2 := by
    unfold E
    rw [card_insert_of_notMem, card_singleton]
    rw [mem_singleton, Fin.ext_iff]
    dsimp
    omega
  rw [sum_faultWeight_superset, prod_const, hc, prob_hits_eq hp'] at he
  have hL := (div_lt_iff₀' (by positivity : 0 < p ^ 2)).1
    (hk.trans_le (growth hD (div_pos hp hq).le h'.le k hm))
  rw [weight_probability hp', card_empty, pow_zero]
  rw [← mul_assoc] at he
  refine (mul_lt_mul_of_pos_right hL (pow_pos hq m)).trans_le (he.trans ?_)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun A _ _ =>
    faultWeight_nonneg (fun _ => hp.le) (fun _ => hp'.le) A)
  intro A hA
  obtain ⟨_, he, hh⟩ := mem_filter.1 hA
  exact mem_filter.2 ⟨mem_univ _, endpoints hm' he hh⟩

end RunAvoidance

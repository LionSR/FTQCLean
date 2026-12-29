/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp

/-!
# When a line has no clear run

Consider subsets S of a line of m positions containing both ends, with
successive gaps at most D. Weight S by t^|S|, where t is the odds of a
trigger. If Dt > 1, their total weight eventually exceeds one. In the
Bernoulli law this means that these configurations alone are likelier
than the empty configuration.

Appending a final trigger at distance 1 through D gives a disjoint
recursion. Only the lower bound is needed.
-/

open Finset Filter

namespace RunAvoidance

/-- A chain starts at zero, stays inside the line and reaches every
suffix within D steps. In particular the last position is occupied. -/
def Chain (D m : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range m ∧ 0 ∈ S ∧ ∀ a < m, ∃ b ∈ S, a ≤ b ∧ b < a + D

variable {D m : ℕ} {S : Finset ℕ}

open Classical in
private noncomputable def chains (D m : ℕ) : Finset (Finset ℕ) :=
  (range m).powerset.filter fun S => Chain D m S

private theorem mem_chains : S ∈ chains D m ↔ Chain D m S := by
  classical
  exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_powerset.2 h.1, h⟩⟩

private theorem append {d : ℕ} (hd : d < D) (hs : Chain D (m - d) S) :
    Chain D (m + 1) (insert m S) := by
  refine ⟨?_, mem_insert_of_mem hs.2.1, ?_⟩
  · intro b hb
    rw [mem_range]
    rcases mem_insert.1 hb with rfl | hb
    · omega
    have := mem_range.1 (hs.1 hb)
    omega
  · intro a ha
    by_cases he : a < m - d
    · obtain ⟨b, hb, hu⟩ := hs.2.2 a he
      exact ⟨b, mem_insert_of_mem hb, hu⟩
    exact ⟨m, mem_insert_self _ _, by omega, by omega⟩

private theorem last_mem (hs : Chain D m S) (hm : 0 < m) : m - 1 ∈ S := by
  obtain ⟨b, hb, h, _⟩ := hs.2.2 (m - 1) (by omega)
  have := mem_range.1 (hs.1 hb)
  rwa [show m - 1 = b by omega]

private theorem no_mem {d : ℕ} (hs : Chain D (m - d) S) : m ∉ S :=
  fun h => by have := mem_range.1 (hs.1 h); omega

private theorem inject {d e : ℕ} {T : Finset ℕ}
    (hs : Chain D (m - d) S) (ht : Chain D (m - e) T) (h : insert m S = insert m T) :
    S = T := by
  have he := congrArg (fun U : Finset ℕ => U.erase m) h
  simpa only [erase_insert (no_mem hs), erase_insert (no_mem ht)] using he

private noncomputable def weight (D : ℕ) (t : ℝ) (m : ℕ) : ℝ :=
  ∑ S ∈ chains D m, t ^ S.card

variable {t : ℝ}

private theorem recurrence (ht : 0 ≤ t) (hm : D ≤ m) :
    ∑ d ∈ range D, t * weight D t (m - d) ≤ weight D t (m + 1) := by
  let B (d : ℕ) := (chains D (m - d)).image (insert m)
  have hd : (range D : Set ℕ).PairwiseDisjoint B := by
    intro d hd e he hne
    refine disjoint_left.2 fun U hU hV => ?_
    obtain ⟨S, hs, rfl⟩ := mem_image.1 hU
    obtain ⟨T, ht', heq⟩ := mem_image.1 hV
    have h₁ := mem_chains.1 hs
    have h₂ := mem_chains.1 ht'
    have h₃ := inject h₂ h₁ heq
    subst T
    simp only [mem_coe, mem_range] at hd he
    have := mem_range.1 (h₁.1 (last_mem h₂ (by omega)))
    have := mem_range.1 (h₂.1 (last_mem h₁ (by omega)))
    omega
  have hs : (range D).biUnion B ⊆ chains D (m + 1) := by
    intro U hu
    obtain ⟨d, hd, h⟩ := mem_biUnion.1 hu
    obtain ⟨S, hS, rfl⟩ := mem_image.1 h
    exact mem_chains.2 (append (mem_range.1 hd) (mem_chains.1 hS))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun S _ _ => pow_nonneg ht S.card))
  rw [sum_biUnion hd]
  refine sum_le_sum fun d _ => le_of_eq ?_
  dsimp only [B, weight]
  rw [sum_image, mul_sum]
  · exact sum_congr rfl fun S hS => by
      rw [card_insert_of_notMem (no_mem (mem_chains.1 hS)), pow_succ']
  · exact fun S hs T ht' he => inject (mem_chains.1 hs) (mem_chains.1 ht') he

private theorem step_lower (ht : 0 < t) (hm : D ≤ m) {L : ℝ}
    (h : ∀ d < D, L ≤ weight D t (m - d)) : D * t * L ≤ weight D t (m + 1) := by
  refine le_trans ?_ (recurrence ht.le hm)
  rw [show (D : ℝ) * t * L = ∑ _d ∈ range D, t * L by
    rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]]
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d (mem_range.1 hd)) ht.le

private theorem base (hD : 0 < D) (ht : 0 < t) (h : 1 < D * t) (hm : 0 < m) :
    (min 1 t) ^ D ≤ weight D t m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : m ≤ D
    · have hs : range m ∈ chains D m := by
        refine mem_chains.2 ⟨Subset.rfl, mem_range.2 hm, ?_⟩
        exact fun a ha => ⟨a, mem_range.2 ha, le_rfl, by omega⟩
      refine le_trans ?_ (single_le_sum (f := fun S => t ^ S.card)
        (fun S _ => pow_nonneg ht.le S.card) hs)
      rw [card_range]
      exact (pow_le_pow_of_le_one (le_min zero_le_one ht.le) (min_le_left 1 t) he).trans
        (pow_le_pow_left₀ (le_min zero_le_one ht.le) (min_le_right 1 t) m)
    obtain _ | m := m
    · omega
    refine le_trans (le_mul_of_one_le_left (pow_nonneg (le_min zero_le_one ht.le) D) h.le)
      (step_lower ht (by omega : D ≤ m) ?_)
    exact fun d hd => ih (m - d) (by omega) (by omega)

private theorem growth (hD : 0 < D) (ht : 0 < t) (h : 1 < D * t)
    (k : ℕ) (hm : k * D < m) : (D * t) ^ k * (min 1 t) ^ D ≤ weight D t m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, one_mul]
    exact base hD ht h (by simpa using hm)
  | succ k ih =>
    obtain _ | m := m
    · omega
    rw [Nat.succ_mul] at hm
    rw [pow_succ', mul_assoc]
    exact step_lower ht (by omega) fun d hd => ih (by omega)

private theorem eventually_weight_gt_one (hD : 0 < D) (ht : 0 < t) (h : 1 < D * t) :
    ∀ᶠ m in atTop, 1 < weight D t m := by
  have hc : 0 < (min 1 t) ^ D := pow_pos (lt_min zero_lt_one ht) D
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (min 1 t) ^ D) h
  filter_upwards [eventually_gt_atTop (k * D)] with m hm
  exact ((div_lt_iff₀ hc).1 hk).trans_le (growth hD ht h k hm)

private theorem weight_probability {p : ℝ} (hp : p < 1)
    (A : Finset (Fin m)) :
    faultWeight (fun _ => p) A = (p / (1 - p)) ^ A.card * (1 - p) ^ m := by
  have hq : 0 < 1 - p := sub_pos.2 hp
  have ha : A.card ≤ m := by simpa using card_le_univ A
  rw [faultWeight_eq_pow, Fintype.card_fin, div_pow, div_mul_eq_mul_div,
    eq_div_iff (pow_pos hq A.card).ne', mul_assoc, ← pow_add, Nat.sub_add_cancel ha]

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
  filter_upwards [eventually_weight_gt_one hD (div_pos hp hq) h'] with m hm
  simp_rw [weight_probability hp']
  rw [card_empty, pow_zero, ← sum_mul]
  refine (mul_lt_mul_of_pos_right hm (pow_pos hq m)).trans_eq ?_
  congr 1
  symm
  refine sum_bij (fun A _ => A.map Fin.valEmbedding)
    (fun A hA => mem_chains.2 (mem_filter.1 hA).2)
    (fun A _ B _ he => Finset.map_injective Fin.valEmbedding he) ?_ (fun A _ => by rw [card_map])
  intro S hS
  have hs := mem_chains.1 hS
  have hsub : ∀ a ∈ S, a < m := fun a ha => mem_range.1 (hs.1 ha)
  refine ⟨S.attachFin hsub, mem_filter.2 ⟨mem_univ _, ?_⟩, map_valEmbedding_attachFin hsub⟩
  rwa [map_valEmbedding_attachFin]

end RunAvoidance

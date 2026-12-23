/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SignedDifferences

/-!
# Signed inclusive bounds from single-location differences

The device at a physical port can be ideal, actual, or one of two
normalized comparison channels. A local perturbation is represented
by δ times the difference of the two comparison channels. The same
local identity must hold with all the other operations fixed. Applying
it recursively on the requested coordinates proves the inclusive
bound, without sampling a positive distribution of fault paths.
-/

open Finset Function

namespace FTQCLean.AharonovBenOr.SignedClock

open RecordChronology

noncomputable section

inductive Mode where
  | ideal
  | actual
  | plus
  | minus
  deriving DecidableEq, Fintype

variable {A V : Type} [DecidableEq A] [AddCommGroup V] [Module ℝ V]

def mask (x : A → Mode) (F : Finset A) (i : A) := if i ∈ F then x i else Mode.ideal

def Difference (T : (A → Mode) → V) (δ : A → ℝ) : Prop :=
  ∀ (i : A) (x : A → Mode),
    T (update x i .actual) - T (update x i .ideal) =
      δ i • (T (update x i .plus) - T (update x i .minus))

variable (T : (A → Mode) → V) {δ : A → ℝ}

def paths (x : A → Mode) : Finset A → V := coefficients fun F => T (mask x F)

theorem mask_update (x : A → Mode) (i : A) (a : Mode) (F : Finset A) :
    mask (update x i a) F = update (mask x F) i (if i ∈ F then a else .ideal) := by
  funext j
  by_cases h : j = i
  · subst j; simp [mask]
  · simp [mask, update_of_ne h]

theorem path_split (h : Difference T δ) (i : A) (x : A → Mode) (F : Finset A) :
    paths T (update x i .actual) F - paths T (update x i .ideal) F =
      δ i • (paths T (update x i .plus) F - paths T (update x i .minus) F) := by
  apply coefficients_affine
  intro S
  by_cases hi : i ∈ S
  · simp only [mask_update, ite_eq_left hi, h i]
  · simp [mask_update, hi]

omit [Module ℝ V] in
theorem path_insert (i : A) (x : A → Mode) (S F : Finset A) :
    (if insert i S ⊆ F then paths T x F else 0) =
      if S ⊆ F then paths T x F - paths T (update x i .ideal) F else 0 := by
  simp only [insert_subset_iff]
  by_cases hi : i ∈ F
  · have hh : paths T (update x i .ideal) F = 0 := by
      refine coefficients_idle _ i (fun G => ?_) hi
      apply congrArg T
      funext j
      by_cases hj : j = i
      · subst j; simp [mask]
      · simp [mask, hj]
    simp [hi, hh]
  · have hh : paths T x F = paths T (update x i .ideal) F := by
      refine coefficients_congr fun G hG => ?_
      apply congrArg T
      funext j
      by_cases hj : j = i
      · subst j; simp [mask, show i ∉ G from fun h => hi (hG h)]
      · simp [mask, hj]
    simp [hi, hh]

variable [Fintype A]

theorem inclusive_insert (h : Difference T δ) (i : A) (x : A → Mode) (S : Finset A)
    (hi : x i = .actual) :
    inclusive (paths T x) (insert i S) =
      δ i • (inclusive (paths T (update x i .plus)) S -
        inclusive (paths T (update x i .minus)) S) := by
  unfold inclusive
  rw [← sum_sub_distrib, smul_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun F _ => ?_
  rw [path_insert]
  have he := path_split T h i x F
  rw [← hi, update_eq_self] at he
  split <;> simp [he]

omit [Module ℝ V] in
theorem total (x : A → Mode) : inclusive (paths T x) ∅ = T x := by
  have he : mask x univ = x := by ext; simp [mask]
  rw [paths, inclusive_empty, he]

variable (g : Gauge V)

/-- Positive comparison channels allow a norm bound by the sum of
their individual masses. -/
theorem inclusive_le (h : Difference T δ) {q b : ℝ} (hd : ∀ i, 0 ≤ δ i)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hδ : ∀ i, 2 * δ i ≤ q)
    (hs : ∀ (a : ℝ) (u v : V), 0 ≤ a →
      g.size (a • (u - v)) ≤ a * (g.size u + g.size v))
    (ht : ∀ x, g.size (T x) ≤ b)
    (S : Finset A) (x : A → Mode) (hx : ∀ i ∈ S, x i = .actual) :
    g.size (inclusive (paths T x) S) ≤ q ^ S.card * b := by
  induction S using Finset.induction_on generalizing x with
  | empty => simpa [total] using ht x
  | @insert i S hi ih =>
    rw [inclusive_insert T h i x S (hx i (mem_insert_self _ _)), card_insert_of_notMem hi]
    have he (a : Mode) : g.size (inclusive (paths T (update x i a)) S) ≤ q ^ S.card * b :=
      ih _ fun j hj => by
        rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact hx j (mem_insert_of_mem hj)
    apply (hs _ _ _ (hd i)).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (he .plus) (he .minus)) (hd i)).trans
    calc
      _ = 2 * δ i * (q ^ S.card * b) := by ring
      _ ≤ q * (q ^ S.card * b) := mul_le_mul_of_nonneg_right (hδ i) (by positivity)
      _ = _ := by ring

theorem bounded_of_difference (h : Difference T δ) {q b : ℝ} (hd : ∀ i, 0 ≤ δ i)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hδ : ∀ i, 2 * δ i ≤ q)
    (hs : ∀ (a : ℝ) (u v : V), 0 ≤ a →
      g.size (a • (u - v)) ≤ a * (g.size u + g.size v))
    (ht : ∀ x, g.size (T x) ≤ b) :
    Bounded g (paths T (fun _ => .actual)) b q :=
  fun S => inclusive_le T g h hd hq hb hδ hs ht S _ (fun _ _ => rfl)

end

end FTQCLean.AharonovBenOr.SignedClock

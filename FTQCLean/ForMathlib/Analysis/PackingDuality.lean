/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Analysis.Optimization.MixedStrategyMinimax
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite packing and covering

Each unit of item `i` uses `M i j` units of budget `j`.
Maximizing total packed weight is dual to buying enough
nonnegative prices to charge each item at least one.
We reduce to the finite game theorem, allowing vanishing
capacities, empty feasible support and real-valued loads.
-/

open Finset

namespace FinitePacking

variable {I J : Type*} [Fintype I] [Fintype J]
    {M : I → J → ℝ} {b : J → ℝ} {p : I → ℝ} {z : J → ℝ}

/-- Feasible nonnegative fractional packing. -/
def Packs (M : I → J → ℝ) (b : J → ℝ) (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ j, ∑ i, p i * M i j ≤ b j

/-- Feasible nonnegative prices, in units of objective. -/
def Covers (M : I → J → ℝ) (z : J → ℝ) : Prop :=
  (∀ j, 0 ≤ z j) ∧ ∀ i, 1 ≤ ∑ j, z j * M i j

theorem weak (hp : Packs M b p) (hz : Covers M z) :
    ∑ i, p i ≤ ∑ j, z j * b j := by
  calc
    _ ≤ ∑ i, p i * ∑ j, z j * M i j :=
      sum_le_sum fun i _ => le_mul_of_one_le_right (hp.1 i) (hz.2 i)
    _ = ∑ j, z j * ∑ i, p i * M i j := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp.2 j) (hz.1 j)

/-- Rescale a finite game when no item uses an unavailable budget. -/
private theorem compatible (hm : ∀ i j, 0 ≤ M i j) (hb : ∀ j, 0 ≤ b j)
    (hr : ∀ i, ∃ j, 0 < M i j) (ha : ∀ i j, b j = 0 → M i j = 0) :
    ∃ p z, Packs M b p ∧ Covers M z ∧ ∑ j, z j * b j ≤ ∑ i, p i := by
  classical
  rcases isEmpty_or_nonempty I with he | hn
  · refine ⟨0, 0, ⟨fun i => isEmptyElim i, ?_⟩,
      ⟨fun _ => le_rfl, fun i => isEmptyElim i⟩, by simp⟩
    intro j
    simpa using hb j
  have : Nonempty J := (hr (Classical.choice hn)).nonempty
  let A (i : I) (j : J) := M i j / b j
  obtain ⟨p, z, v, hp, hp1, hz, hz1, hu, hl⟩ := FiniteGame.exists_probability_saddle A
  have hv : 0 < v := by
    have h : ∃ i, 0 < p i := by
      by_contra! he
      have := sum_nonpos (s := univ) fun i _ => he i
      linarith
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := hr i
    have hbj := (hb j).lt_of_ne (fun he => hj.ne' (ha i j he.symm))
    refine lt_of_lt_of_le ?_ (hu j)
    exact sum_pos' (fun k _ => mul_nonneg (hp k) (div_nonneg (hm k j) hbj.le))
      ⟨i, mem_univ _, mul_pos hi (div_pos hj hbj)⟩
  refine ⟨fun i => p i / v, fun j => z j / b j / v,
    ⟨fun i => div_nonneg (hp i) hv.le, ?_⟩,
    ⟨fun j => div_nonneg (div_nonneg (hz j) (hb j)) hv.le, ?_⟩, ?_⟩
  · intro j
    have he (i) : p i / v * M i j = (p i * A i j) * b j / v := by
      by_cases h : b j = 0
      · simp [h, ha i j h]
      unfold A
      field_simp
    simp only [he, ← Finset.sum_div, ← Finset.sum_mul]
    rw [div_le_iff₀ hv, mul_comm (b j)]
    exact mul_le_mul_of_nonneg_right (hu j) (hb j)
  · intro i
    have he (j) : z j / b j / v * M i j = z j * A i j / v := by unfold A; ring
    simp only [he, ← Finset.sum_div]
    exact (one_le_div hv).mpr (hl i)
  · rw [← Finset.sum_div, hp1, ← hz1, Finset.sum_div]
    refine sum_le_sum fun j _ => ?_
    by_cases h : b j = 0
    · rw [h, mul_zero]
      exact div_nonneg (hz j) hv.le
    · exact le_of_eq (by field_simp)

/-- **Attained strong duality.** Every item consumes some
positive amount of at least one budget. The price and packing
optima coincide even if individual budgets are zero. -/
theorem exists_equal (hm : ∀ i j, 0 ≤ M i j) (hb : ∀ j, 0 ≤ b j) (hr : ∀ i, ∃ j, 0 < M i j) :
    ∃ p z, Packs M b p ∧ Covers M z ∧ ∑ i, p i = ∑ j, z j * b j := by
  classical
  let R (i : I) := ∀ j, b j = 0 → M i j = 0
  obtain ⟨p, z, hp, hz, he⟩ := compatible (M := fun i : Subtype R => M i.val)
    (fun i j => hm i j) hb (fun i => hr i) (fun i => i.property)
  let q (i : I) := if h : R i then p ⟨i, h⟩ else 0
  have hsum (f : I → ℝ) : ∑ i, q i * f i = ∑ i : Subtype R, p i * f i.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype R]
    have h0 (x : {i // ¬ R i}) : q x.val = 0 := dite_eq_right x.property
    have h1 (x : Subtype R) : q x.val = p x := dite_eq_left x.property
    simp only [h0, h1, zero_mul, sum_const_zero, add_zero]
  have hq : Packs M b q := by
    refine ⟨fun i => ?_, fun j => (hsum (fun i => M i j)).trans_le (hp.2 j)⟩
    unfold q
    split
    · exact hp.1 _
    · exact le_rfl
  let u (j : J) := if b j = 0 then ∑ i, (M i j)⁻¹ else 0
  have hu (j) : 0 ≤ u j := by
    unfold u
    split
    · exact sum_nonneg fun i _ => inv_nonneg.mpr (hm i j)
    · exact le_rfl
  have hzu : Covers M (z + u) := by
    refine ⟨fun j => add_nonneg (hz.1 j) (hu j), fun i => ?_⟩
    by_cases hi : R i
    · refine (hz.2 ⟨i, hi⟩).trans (sum_le_sum fun j _ => ?_)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hu j)) (hm i j)
    · unfold R at hi
      push Not at hi
      obtain ⟨j, hj, hij⟩ := hi
      refine le_trans ?_ (single_le_sum
        (f := fun k => (z + u) k * M i k)
        (fun k _ => mul_nonneg (add_nonneg (hz.1 k) (hu k)) (hm i k)) (mem_univ j))
      rw [Pi.add_apply]
      calc
        (1 : ℝ) = (M i j)⁻¹ * M i j := (inv_mul_cancel₀ hij).symm
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (hm i j)
          refine le_trans ?_ (le_add_of_nonneg_left (hz.1 j))
          unfold u
          rw [ite_eq_left hj]
          exact single_le_sum (f := fun k => (M k j)⁻¹)
            (fun k _ => inv_nonneg.mpr (hm k j)) (mem_univ i)
  refine ⟨q, z + u, hq, hzu, le_antisymm (weak hq hzu) ?_⟩
  have hcost (j) : (z + u) j * b j = z j * b j := by
    by_cases h : b j = 0 <;> simp [h, u]
  rw [sum_congr rfl (fun j _ => hcost j)]
  exact he.trans_eq (by simpa using (hsum (fun _ => 1)).symm)

/-- Maximum total mass, used with explicit attainment certificates. -/
noncomputable def optimum (M : I → J → ℝ) (b : J → ℝ) : ℝ :=
  sSup {x | ∃ p, Packs M b p ∧ ∑ i, p i = x}

theorem optimum_eq (hp : Packs M b p) (hz : Covers M z) (he : ∑ i, p i = ∑ j, z j * b j) :
    optimum M b = ∑ i, p i :=
  IsGreatest.csSup_eq ⟨⟨p, hp, rfl⟩, fun _ ⟨_, h, eq⟩ =>
    eq.ge.trans ((weak h hz).trans he.ge)⟩

theorem attainment (hm : ∀ i j, 0 ≤ M i j) (hb : ∀ j, 0 ≤ b j) (hr : ∀ i, ∃ j, 0 < M i j) :
    ∃ p z, Packs M b p ∧ Covers M z ∧ ∑ i, p i = optimum M b ∧ ∑ j, z j * b j = optimum M b := by
  obtain ⟨p, z, hp, hz, he⟩ := exists_equal hm hb hr
  have h := (optimum_eq hp hz he).symm
  exact ⟨p, z, hp, hz, h, he.symm.trans h⟩

end FinitePacking

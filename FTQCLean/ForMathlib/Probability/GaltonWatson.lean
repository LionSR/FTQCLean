/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Extinction of a Galton–Watson process

Each individual has `k` children with probability `p k` (`k ≤ N`), independently. With the
generating function `f s = ∑ p k s^k`, the probability `q n` that the line of one ancestor is
extinct by generation `n` satisfies `q 0 = 0`, `q (n + 1) = f (q n)`.

* `GaltonWatson.tendsto_q`: `q n` increases to the extinction probability `L`.
* `GaltonWatson.f_L`, `GaltonWatson.L_le`: `L` is the least fixed point of `f` in `[0, 1]`.
* `GaltonWatson.extinction` (Watson 1874, Steffensen 1930): if the mean offspring number
  `m = ∑ k p k` is at most `1` and `p 1 < 1`, extinction is certain: `L = 1`.
* `GaltonWatson.survival`: if `m > 1` then `L < 1`.
-/

namespace GaltonWatson

open Finset Filter Topology

variable (N : ℕ) (p : ℕ → ℝ)

/-- The offspring generating function. -/
def f (s : ℝ) : ℝ := ∑ k ∈ range (N + 1), p k * s ^ k

/-- The probability of extinction by generation `n`. -/
def q : ℕ → ℝ
  | 0 => 0
  | n + 1 => f N p (q n)

/-- The mean offspring number. -/
def m : ℝ := ∑ k ∈ range (N + 1), p k * k

/-- `(f 1 - f s) = (1 - s) g s`. -/
def g (s : ℝ) : ℝ := ∑ k ∈ range (N + 1), p k * ∑ i ∈ range k, s ^ i

variable {N p}

section

variable (hp : ∀ k, 0 ≤ p k) (h1 : ∑ k ∈ range (N + 1), p k = 1)
include hp

theorem f_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : f N p s ≤ f N p t :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst k) (hp k)

theorem f_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f N p s :=
  sum_nonneg fun k _ => mul_nonneg (hp k) (pow_nonneg hs k)

include h1

omit hp in
theorem f_one : f N p 1 = 1 := by simp [f, h1]

theorem q_mem (n : ℕ) : 0 ≤ q N p n ∧ q N p n ≤ 1 := by
  induction n with
  | zero => simp [q]
  | succ n ih =>
    exact ⟨f_nonneg hp ih.1, (f_mono hp ih.1 ih.2).trans (f_one h1).le⟩

theorem q_mono : Monotone (q N p) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact f_nonneg hp le_rfl
  | succ n ih => exact f_mono hp (q_mem hp h1 n).1 ih

/-- Every fixed point in `[0, 1]` bounds the `q n`. -/
theorem q_le {t : ℝ} (ht : 0 ≤ t) (hft : f N p t = t) (n : ℕ) : q N p n ≤ t := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [q, ← hft]; exact f_mono hp (q_mem hp h1 n).1 ih

omit hp h1 in
theorem f_continuous : Continuous (f N p) := by
  unfold f; fun_prop

omit hp h1 in
theorem g_continuous : Continuous (g N p) := by
  unfold g; fun_prop

/-- The extinction probability. -/
noncomputable def L : ℝ := ⨆ n, q N p n

theorem bdd : BddAbove (Set.range (q N p)) := ⟨1, by
  rintro _ ⟨n, rfl⟩; exact (q_mem hp h1 n).2⟩

theorem tendsto_q : Tendsto (q N p) atTop (𝓝 (L (N := N) (p := p))) :=
  tendsto_atTop_ciSup (q_mono hp h1) (bdd hp h1)

theorem L_mem : 0 ≤ L (N := N) (p := p) ∧ L (N := N) (p := p) ≤ 1 :=
  ⟨le_trans (q_mem hp h1 0).1 (le_ciSup (bdd hp h1) 0),
    ciSup_le fun n => (q_mem hp h1 n).2⟩

/-- `L` is a fixed point. -/
theorem f_L : f N p (L (N := N) (p := p)) = L (N := N) (p := p) := by
  have h₁ : Tendsto (fun n => q N p (n + 1)) atTop (𝓝 (L (N := N) (p := p))) :=
    (tendsto_q hp h1).comp (tendsto_add_atTop_nat 1)
  have h₂ : Tendsto (fun n => f N p (q N p n)) atTop (𝓝 (f N p (L (N := N) (p := p)))) :=
    ((f_continuous (N := N) (p := p)).tendsto _).comp (tendsto_q hp h1)
  exact tendsto_nhds_unique h₂ h₁

/-- `L` is the least fixed point in `[0, 1]`. -/
theorem L_le {t : ℝ} (ht : 0 ≤ t) (hft : f N p t = t) : L (N := N) (p := p) ≤ t :=
  ciSup_le fun n => q_le hp h1 ht hft n

omit hp in
theorem one_sub_f (s : ℝ) : 1 - f N p s = (1 - s) * g N p s := by
  have e : (1 : ℝ) - f N p s = ∑ k ∈ range (N + 1), p k * (1 - s ^ k) := by
    have : ∑ k ∈ range (N + 1), p k * (1 - s ^ k) = ∑ k ∈ range (N + 1), p k - f N p s := by
      rw [f, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
    rw [this, h1]
  rw [e, g, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have := geom_sum_mul s k
  linear_combination (p k) * this

/-- **Extinction is certain when `m ≤ 1`** (and `p 1 < 1`). -/
theorem extinction (hm : m N p ≤ 1) (hp1 : p 1 < 1) : L (N := N) (p := p) = 1 := by
  obtain ⟨hL0, hL1⟩ := L_mem hp h1
  by_contra hne
  have hlt : L (N := N) (p := p) < 1 := lt_of_le_of_ne hL1 hne
  set s := L (N := N) (p := p)
  have hfs := f_L hp h1
  have hg : g N p s = 1 := by
    have := one_sub_f h1 s
    rw [hfs] at this
    have h' : (1 - s) * (g N p s - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h | h
    · exact absurd h (by linarith)
    · linarith
  -- each geometric sum is at most `k`, strictly for `k ≥ 2`
  have hle : ∀ k, ∑ i ∈ range k, s ^ i ≤ k := fun k => by
    calc ∑ i ∈ range k, s ^ i ≤ ∑ i ∈ range k, (1 : ℝ) :=
          sum_le_sum fun i _ => pow_le_one₀ hL0 hlt.le
      _ = k := by simp
  by_cases hbig : ∃ k ∈ range (N + 1), 2 ≤ k ∧ 0 < p k
  · obtain ⟨k₀, hk₀, h2, hpk⟩ := hbig
    have hstrict : ∑ i ∈ range k₀, s ^ i < k₀ := by
      calc ∑ i ∈ range k₀, s ^ i < ∑ i ∈ range k₀, (1 : ℝ) := by
            refine sum_lt_sum (fun i _ => pow_le_one₀ hL0 hlt.le) ⟨1, mem_range.2 (by omega), ?_⟩
            rw [pow_one]; exact hlt
        _ = k₀ := by simp
    have : g N p s < m N p :=
      sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hle k) (hp k))
        ⟨k₀, hk₀, mul_lt_mul_of_pos_left hstrict hpk⟩
    linarith
  · push Not at hbig
    have : g N p s ≤ p 1 := by
      calc g N p s ≤ ∑ k ∈ range (N + 1), if 1 = k then p 1 else 0 := by
            refine sum_le_sum fun k hk => ?_
            rcases Nat.lt_or_ge k 2 with h | h
            · interval_cases k
              · simp
              · simp
            · rw [le_antisymm (hbig k hk h) (hp k), zero_mul]
              split_ifs <;> simp [hp]
        _ ≤ p 1 := by
            rw [sum_ite_eq]
            split_ifs
            · exact le_rfl
            · exact hp 1
    linarith

/-- **Survival has positive probability when `m > 1`.** -/
theorem survival (hm : 1 < m N p) : L (N := N) (p := p) < 1 := by
  have hg1 : g N p 1 = m N p := by simp [g, m]
  have hcont := (g_continuous (N := N) (p := p)).tendsto 1
  rw [hg1] at hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually (lt_mem_nhds hm))
  set s := max 0 (1 - δ / 2)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s < 1 := max_lt (by norm_num) (by linarith)
  have hgs : 1 < g N p s := hball (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> [skip; linarith]
    have : 1 - δ / 2 ≤ s := le_max_right _ _
    linarith)
  have hfs : f N p s < s := by
    have := one_sub_f h1 s
    nlinarith
  -- a fixed point in `[0, s]`
  have hcon : ContinuousOn (fun x => f N p x - x) (Set.Icc 0 s) :=
    ((f_continuous (N := N) (p := p)).sub continuous_id).continuousOn
  have hf0 := f_nonneg (N := N) hp (le_refl (0 : ℝ))
  obtain ⟨c, ⟨hc0, hcs⟩, hc⟩ := intermediate_value_Icc' hs0 hcon
    (show (0 : ℝ) ∈ Set.Icc (f N p s - s) (f N p 0 - 0) from ⟨by linarith, by linarith⟩)
  have hfc : f N p c = c := by simp only at hc; linarith
  exact lt_of_le_of_lt ((L_le hp h1 hc0 hfc).trans hcs) hs1

end

end GaltonWatson

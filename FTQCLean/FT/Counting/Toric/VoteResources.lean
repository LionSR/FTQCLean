/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.TerminalMatching
import FTQCLean.FT.Counting.Toric.VoteThreshold

/-!
# A rate and resource theorem uniform in readout bias and duration

Let `δ = 1/2 - q`. For `T` rounds, switch between a single planar matching
and a vote followed by spacetime matching. The guaranteed rate and the
worst-case obstruction are both of order `max (1/T) δ²`, with explicit
constants, including when `δ = 0`. Only order `max 1 (T δ²)` time layers
are needed in the matching graph. This counts graph labels, not runtime or
storage of the raw input. All results concern local stochastic noise and
include the perfect terminal sample.
-/

open Finset

namespace Toric.Spacetime.Vote

variable {L T : ℕ} {p q ε a : ℝ} {hL : 2 ≤ L}

/-- Sufficient data rate with a uniform factor of two per two units of side. -/
noncomputable def safeRate (T : ℕ) (q : ℝ) : ℝ :=
  max (1 / (72 * T)) ((1 / 2 - q) ^ 2 / 10000)

/-- A bound on the number of time layers, up to the final boundary. -/
noncomputable def layers (T : ℕ) (q : ℝ) : ℝ := max 1 (T * (1 / 2 - q) ^ 2 / 2)

/-- Use only the last syndrome when that already certifies the target decay. -/
noncomputable def recover (p q : ℝ) : Recovery L T :=
  if 72 * T * p ≤ 1 then terminal else correct (window q)

/-- Number of labels in the chosen matching graph. -/
noncomputable def graphSize (L T : ℕ) (p q : ℝ) : ℕ :=
  if 72 * T * p ≤ 1 then Fintype.card (Edge L) else Fintype.card (Link L (bins T (window q)))

theorem graphSize_eq (L T : ℕ) (p q : ℝ) :
    graphSize L T p q =
      if 72 * T * p ≤ 1 then 2 * L ^ 2 else 9 * bins T (window q) * L ^ 2 := by
  simp only [graphSize, Edge, Site, Link, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  split <;> ring

private theorem long_run (hT : 1 ≤ T) (hq : q ≤ 1 / 2)
    (hpq : p ≤ safeRate T q) (hlong : ¬72 * T * p ≤ 1) :
    q < 1 / 2 ∧ p ≤ (1 / 2 - q) ^ 2 / 10000 ∧ (bins T (window q) : ℝ) ≤ layers T q := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have h : 1 / (72 * T : ℝ) < p :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hp := (le_max_iff.mp hpq).resolve_left h.not_ge
  have hq' : q < 1 / 2 := lt_of_le_of_ne hq (by
    rintro rfl
    norm_num at hp
    exact h.not_ge (hp.trans (by positivity)))
  refine ⟨hq', hp, le_trans ?_ (le_max_right _ _)⟩
  let B := window q
  have hb : 1 ≤ B := window_pos hq'
  have c : (bins T B : ℝ) * B ≤ T + (B : ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self (T + B - 1) B).trans (Nat.sub_le _ _)
  have c' : (bins T B : ℝ) ≤ T / (B : ℝ) + 1 := by
    have hb' : (0 : ℝ) < B := by exact_mod_cast hb
    rw [← sub_le_iff_le_add, le_div_iff₀ hb']
    linarith
  have hd := sub_pos.mpr hq'
  have hw : (4 : ℝ) ≤ B * (1 / 2 - q) ^ 2 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 2 - q) ^ 2)).mp (Nat.le_ceil _)
  have c'' : T / (B : ℝ) ≤ T * (1 / 2 - q) ^ 2 / 4 := by
    rw [div_le_iff₀ (show (0 : ℝ) < B by exact_mod_cast hb)]
    nlinarith [mul_le_mul_of_nonneg_left hw ht.le]
  have e := mul_le_mul_of_nonneg_left hp ht.le
  change (bins T B : ℝ) ≤ _
  linarith

theorem graphSize_le (L : ℕ) (hT : 1 ≤ T) (hq : q ≤ 1 / 2) (hpq : p ≤ safeRate T q) :
    (graphSize L T p q : ℝ) ≤ 9 * layers T q * L ^ 2 := by
  rw [graphSize_eq]
  split
  · push_cast
    have h : (1 : ℝ) ≤ layers T q := le_max_left _ _
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · next h =>
    push_cast
    have := (long_run hT hq hpq h).2.2
    gcongr

/-- The single-sector operational guarantee, including the perfect-readout
and completely random-readout endpoints. -/
theorem failure_recover_le (hL : 2 ≤ L) (hT : 1 ≤ T) {w : Finset (Location L T) → ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) fun _ => q))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hpq : p ≤ safeRate T q) :
    failure hL (recover p q) w ≤ 2 * L * layers T q * (1 / 2 : ℝ) ^ ((L + 1) / 2) := by
  unfold recover
  split
  · next h =>
    have hr : 36 * (T * p) ≤ 1 / 2 := by linarith
    refine (failure_terminal_le hL noise hp (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - 36 * (T * p))]
    have hly : 1 ≤ layers T q := le_max_left _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (1 : ℝ) / 2 ≤ 1 - 36 * (T * p) by linarith) (by positivity))
    calc
      _ ≤ L * (1 / 2 : ℝ) ^ ((L + 1) / 2) := by gcongr
      _ ≤ layers T q * (L * (1 / 2 : ℝ) ^ ((L + 1) / 2)) :=
        le_mul_of_one_le_left (by positivity) (le_max_left _ _)
      _ = _ := by ring
  · next h =>
    obtain ⟨h₁,h₂,h₃⟩ := long_run hT hq' hpq h
    refine (prob_failure_le_quadratic hL noise hp hq h₁ h₂).trans ?_
    gcongr

/-- Existence of one recovery with a uniform guarantee over all allowed laws. -/
def Reliable (hL : 2 ≤ L) (T : ℕ) (p q ε : ℝ) :=
  ∃ d : Recovery L T, ∀ w : Finset (Location L T) → ℝ,
    IsLocalStochastic w (Sum.elim (fun _ => p) fun _ => q) → failure hL d w ≤ ε

theorem reliable (hL : 2 ≤ L) (hT : 1 ≤ T)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hpq : p ≤ safeRate T q)
    (fit : 2 * L * layers T q * (1 / 2 : ℝ) ^ ((L + 1) / 2) ≤ ε) :
    Reliable hL T p q ε :=
  ⟨recover p q,fun _ noise => (failure_recover_le hL hT noise hp hq hq' hpq).trans fit⟩

theorem Reliable.lower {u : ℝ} (rel : Reliable hL T p q ε) (bad : Hard hL T p q u) : u ≤ ε := by
  obtain ⟨d,hd⟩ := rel
  obtain ⟨w,hw,hw'⟩ := bad
  exact (hw' d).trans (hd w hw)

theorem Reliable.necessary (rel : Reliable hL T p q ε)
    (hT : 2 ≤ T) (hq : 2 / 5 ≤ q) (hq' : q ≤ 1 / 2) (he : ε < 1 / 2) :
    p < 25 / 8 * scale T q := by
  by_contra! h
  exact he.not_ge (rel.lower (hard_half hL hT hq hq' h))

theorem Reliable.budget (rel : Reliable hL T p q ε)
    (hT : 2 ≤ T) (hq : 2 / 5 ≤ q) (hq' : q ≤ 1 / 2) (he : ε < 1 / 2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 25 / 8 * scale T q * a ≤ p) :
    (L : ℝ) * max 1 (T * scale T q / 2) * a ^ ((L + 1) / 2) ≤ 2 * ε := by
  have h := rel.lower (hard_scale hL hT hq hq' ha ha' hp)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), min_le_iff] at h
  rcases h with h | h <;> linarith

/-- The largest uniformly correctable data rate, defined as a supremum over
the usual low-noise range. The decoder may depend on the rates and duration.
The theorem below supplies a nonempty feasible set. -/
noncomputable def maxDataRate (hL : 2 ≤ L) (T : ℕ) (q ε : ℝ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ Reliable hL T p q ε}

theorem safeRate_ge (T : ℕ) (q : ℝ) : scale T q / 400000 ≤ safeRate T q := by
  rw [scale, div_le_iff₀ (by norm_num : (0 : ℝ) < 400000), max_le_iff]
  have h₁ : 1 / (72 * (T : ℝ)) ≤ safeRate T q := le_max_left _ _
  have h₂ : (1 / 2 - q) ^ 2 / 10000 ≤ safeRate T q := le_max_right _ _
  rw [show 1 / (72 * (T : ℝ)) = 1 / T / (72 : ℝ) by
    rw [div_mul_eq_div_div_swap]] at h₁
  constructor <;> linarith [show 0 ≤ 1 / (T : ℝ) by positivity]

/-- **Two-sided minimax scaling, uniform in `T` and `q`.** For the indicated
failure target the supremum of correctable data rates is between constant
multiples of `max (1/T) (40 δ²)`. The two numerical constants need not be
optimal. The quantifier on decoders is over all functions of the full record. -/
theorem maxDataRate_bounds (hL : 2 ≤ L) (hT : 2 ≤ T) (hq : 2 / 5 ≤ q)
    (hq' : q ≤ 1 / 2) (he : ε < 1 / 2)
    (fit : 2 * L * layers T q * (1 / 2 : ℝ) ^ ((L + 1) / 2) ≤ ε) :
    scale T q / 400000 ≤ maxDataRate hL T q ε ∧
      maxDataRate hL T q ε ≤ 25 / 8 * scale T q := by
  let S := {p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ Reliable hL T p q ε}
  have ht : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hs : safeRate T q ∈ S := by
    have hs₀ : 0 ≤ safeRate T q := le_max_of_le_left (by positivity)
    refine ⟨hs₀, max_le ?_ ?_, reliable hL (by omega) hs₀ (by linarith) hq' le_rfl fit⟩
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · nlinarith
  have bound : ∀ p ∈ S, p ≤ 25 / 8 * scale T q := fun _ h =>
    (h.2.2.necessary hT hq hq' he).le
  exact ⟨(safeRate_ge T q).trans (le_csSup ⟨_,fun p => bound p⟩ hs), csSup_le ⟨_,hs⟩ bound⟩

end Toric.Spacetime.Vote

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-!
# The de Bruijn–Erdős theorem

A *linear space* on a finite point set has lines with at least two points each, and every two
distinct points lie on exactly one line. If not all points lie on one line, there are at least
as many lines as points.

The proof is Conway's double count. Let `r_p` be the number of lines through `p` and `k_L` the
number of points on `L`. If `p ∉ L` then `r_p ≥ k_L`, since the lines joining `p` to the points
of `L` are distinct. Then

`1 = ∑_{p ∉ L} 1 / (n (m - r_p)) = ∑_{p ∉ L} 1 / (m (n - k_L))`,

and if `m < n` every term on the left is strictly larger than the matching term on the right.

## Main results

* `DeBruijnErdos.card_le_card_lines`: `#points ≤ #lines`.
-/

open Finset

namespace DeBruijnErdos

variable {P : Type*} [Fintype P]

/-- A finite linear space whose points are not all collinear. -/
structure IsLinearSpace (𝓛 : Finset (Finset P)) : Prop where
  two_le : ∀ L ∈ 𝓛, 2 ≤ #L
  unique : ∀ p q, p ≠ q → ∃! L, L ∈ 𝓛 ∧ p ∈ L ∧ q ∈ L
  ne_univ : ∀ L ∈ 𝓛, L ≠ univ

variable {𝓛 : Finset (Finset P)}

/-- The number of lines through `p`. -/
def r [DecidableEq P] (𝓛 : Finset (Finset P)) (p : P) : ℕ := #(𝓛.filter fun L => p ∈ L)

namespace IsLinearSpace

variable (h : IsLinearSpace 𝓛)
include h

theorem eq_of_mem {p q : P} (hpq : p ≠ q) {L M : Finset P} (hL : L ∈ 𝓛) (hM : M ∈ 𝓛)
    (hpL : p ∈ L) (hqL : q ∈ L) (hpM : p ∈ M) (hqM : q ∈ M) : L = M :=
  (h.unique p q hpq).unique ⟨hL, hpL, hqL⟩ ⟨hM, hpM, hqM⟩

/-- If `p ∉ L`, at least `#L` lines pass through `p`. -/
theorem card_le_r [DecidableEq P] {p : P} {L : Finset P} (hL : L ∈ 𝓛) (hp : p ∉ L) :
    #L ≤ r 𝓛 p := by
  have hne : ∀ x ∈ L, p ≠ x := fun x hx hpx => hp (hpx ▸ hx)
  let f : P → Finset P := fun x =>
    if hx : p ≠ x then (h.unique p x hx).exists.choose else ∅
  have hf : ∀ x ∈ L, f x ∈ 𝓛 ∧ p ∈ f x ∧ x ∈ f x := fun x hx => by
    simp only [f, hne x hx, ne_eq, not_false_eq_true, ↓reduceDIte]
    exact (h.unique p x (hne x hx)).exists.choose_spec
  refine card_le_card_of_injOn f (fun x hx => ?_) fun x hx y hy hxy => ?_
  · obtain ⟨h1, h2, -⟩ := hf x hx
    exact mem_filter.2 ⟨h1, h2⟩
  · by_contra hxy'
    obtain ⟨hx1, hx2, hx3⟩ := hf x hx
    obtain ⟨hy1, -, hy3⟩ := hf y hy
    rw [← hxy] at hy3
    have := h.eq_of_mem hxy' hL hx1 hx hy hx3 hy3
    exact hp (this ▸ hx2)

/-- Every point misses some line. -/
theorem exists_not_mem (hn : 2 ≤ Fintype.card P) (p : P) : ∃ M ∈ 𝓛, p ∉ M := by
  obtain ⟨q, hq⟩ := Fintype.exists_ne_of_one_lt_card hn p
  obtain ⟨L, ⟨hL, hpL, hqL⟩, -⟩ := h.unique p q hq.symm
  obtain ⟨s, hs⟩ : ∃ s, s ∉ L := by
    by_contra hall
    push Not at hall
    exact h.ne_univ L hL (eq_univ_of_forall hall)
  have hqs : q ≠ s := fun hqs => hs (hqs ▸ hqL)
  obtain ⟨M, ⟨hM, hqM, hsM⟩, -⟩ := h.unique q s hqs
  refine ⟨M, hM, fun hpM => hs ?_⟩
  have := h.eq_of_mem hq.symm hL hM hpL hqL hpM hqM
  exact this ▸ hsM

theorem r_lt [DecidableEq P] (hn : 2 ≤ Fintype.card P) (p : P) : r 𝓛 p < #𝓛 := by
  obtain ⟨M, hM, hpM⟩ := h.exists_not_mem hn p
  exact card_lt_card ⟨filter_subset _ _, fun hsub => hpM (mem_filter.1 (hsub hM)).2⟩

theorem card_lt {L : Finset P} (hL : L ∈ 𝓛) : #L < Fintype.card P := by
  obtain ⟨s, hs⟩ : ∃ s, s ∉ L := by
    by_contra hall
    push Not at hall
    exact h.ne_univ L hL (eq_univ_of_forall hall)
  exact card_lt_univ_of_notMem hs

/-- **The de Bruijn–Erdős theorem.** A linear space on at least two points, not all collinear,
has at least as many lines as points. -/
theorem card_le_card_lines (hn : 2 ≤ Fintype.card P) : Fintype.card P ≤ #𝓛 := by
  classical
  by_contra hlt
  push Not at hlt
  set n := Fintype.card P with hndef
  set m := #𝓛 with hmdef
  obtain ⟨p₀⟩ : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  have hm : 0 < m := (Nat.zero_le _).trans_lt (h.r_lt hn p₀)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- the two expressions for 1
  have hcardp : ∀ p, #(𝓛.filter fun L => p ∉ L) = m - r 𝓛 p := fun p => by
    have := card_filter_add_card_filter_not (s := 𝓛) (fun L => p ∈ L)
    rw [r]
    omega
  have hcardL : ∀ L, #(univ.filter fun p => p ∉ L) = n - #L := fun L => by
    have := card_filter_add_card_filter_not (s := (univ : Finset P)) (fun p => p ∈ L)
    rw [filter_mem_eq_inter, univ_inter, card_univ] at this
    omega
  have hS : ∑ p, ∑ L ∈ 𝓛.filter (fun L => p ∉ L), 1 / ((n : ℝ) * (m - r 𝓛 p)) = 1 := by
    have : ∀ p, ∑ L ∈ 𝓛.filter (fun L => p ∉ L), 1 / ((n : ℝ) * (m - r 𝓛 p)) = 1 / n := by
      intro p
      have hr : r 𝓛 p < m := h.r_lt hn p
      have hpos : (0 : ℝ) < m - r 𝓛 p := by
        have : (r 𝓛 p : ℝ) < m := by exact_mod_cast hr
        linarith
      rw [sum_const, hcardp, nsmul_eq_mul, Nat.cast_sub hr.le]
      field_simp
    rw [sum_congr rfl fun p _ => this p, sum_const, card_univ, nsmul_eq_mul, ← hndef]
    field_simp
  have hT : ∑ L ∈ 𝓛, ∑ p ∈ univ.filter (fun p => p ∉ L), 1 / ((m : ℝ) * (n - #L)) = 1 := by
    have : ∀ L ∈ 𝓛, ∑ p ∈ univ.filter (fun p => p ∉ L), 1 / ((m : ℝ) * (n - #L)) = 1 / m := by
      intro L hL
      have hk : #L < n := h.card_lt hL
      have hpos : (0 : ℝ) < n - #L := by
        have : (#L : ℝ) < n := by exact_mod_cast hk
        linarith
      rw [sum_const, hcardL, nsmul_eq_mul, Nat.cast_sub hk.le]
      field_simp
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, ← hmdef]
    field_simp
  have hswap : ∑ p, ∑ L ∈ 𝓛.filter (fun L => p ∉ L), 1 / ((n : ℝ) * (m - r 𝓛 p)) =
      ∑ L ∈ 𝓛, ∑ p ∈ univ.filter (fun p => p ∉ L), 1 / ((n : ℝ) * (m - r 𝓛 p)) :=
    sum_comm' fun p L => by simp [and_comm]
  have hlt' : ∑ L ∈ 𝓛, ∑ p ∈ univ.filter (fun p => p ∉ L), 1 / ((m : ℝ) * (n - #L)) <
      ∑ L ∈ 𝓛, ∑ p ∈ univ.filter (fun p => p ∉ L), 1 / ((n : ℝ) * (m - r 𝓛 p)) := by
    obtain ⟨M, hM, -⟩ := h.exists_not_mem hn p₀
    refine sum_lt_sum_of_nonempty ⟨M, hM⟩ fun L hL => ?_
    obtain ⟨s, hs⟩ : ∃ s, s ∉ L := by
      by_contra hall
      push Not at hall
      exact h.ne_univ L hL (eq_univ_of_forall hall)
    refine sum_lt_sum_of_nonempty ⟨s, by simpa using hs⟩ fun p hp => ?_
    have hpL : p ∉ L := (mem_filter.1 hp).2
    have hkr : (#L : ℝ) ≤ r 𝓛 p := by exact_mod_cast h.card_le_r hL hpL
    have hk2 : (2 : ℝ) ≤ #L := by exact_mod_cast h.two_le L hL
    have hmn : (m : ℝ) < n := by exact_mod_cast hlt
    have hr : (r 𝓛 p : ℝ) < m := by exact_mod_cast h.r_lt hn p
    refine one_div_lt_one_div_of_lt (mul_pos hnR (by linarith)) ?_
    nlinarith
  linarith

end IsLinearSpace

end DeBruijnErdos

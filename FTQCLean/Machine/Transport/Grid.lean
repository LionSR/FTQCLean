/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.AtomArray
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Counting quantum communication across shifted squares

A link joins two sites. Each factor of two in the Schmidt rank that a gate or a qubit in
motion can supply across a cut is represented by one link. A repeated link counts each time.
For a tiling by squares of side `L`, exactly
`L² - (L - |dx|)₊ (L - |dy|)₊` shifts separate the ends of a link. This counts discrete
translations, so the estimates require no distributional or continuum assumptions.
-/

open Finset

namespace AtomArray.Transport

/-- A quantum communication link, specified by its two locations in the plane. -/
abbrev Link := Point × Point

/-- Manhattan length in units of the integer trap spacing. -/
def length (e : Link) : ℕ :=
  (e.1.1 - e.2.1).natAbs + (e.1.2 - e.2.2).natAbs

/-- Points of a square with lower corner `z`, including the left and bottom boundaries. -/
def square (z : Point) (L : ℕ) : Finset Point :=
  Ico z.1 (z.1 + L) ×ˢ Ico z.2 (z.2 + L)

theorem card_square (z : Point) (L : ℕ) : (square z L).card = L ^ 2 := by
  simp [square, Int.card_Ico, pow_two]

/-- The tile index of a point after adding the integral shift `s` to its coordinates. -/
def tile (L : ℕ) (s : ℕ × ℕ) (p : Point) : Point :=
  ((p.1 + s.1) / L, (p.2 + s.2) / L)

/-- Lower corner of the tile with index `t`. -/
def corner (L : ℕ) (s : ℕ × ℕ) (t : Point) : Point :=
  (t.1 * L - s.1, t.2 * L - s.2)

private theorem ediv_eq_iff {L : ℕ} (hL : 0 < L) (x a t : ℤ) :
    (x + a) / L = t ↔ t * L - a ≤ x ∧ x < t * L - a + L := by
  have h : (0 : ℤ) < L := by omega
  rw [le_antisymm_iff, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul h,
    Int.le_ediv_iff_mul_le h, add_mul, one_mul]
  omega

theorem mem_square_corner {L : ℕ} (hL : 0 < L) (s : ℕ × ℕ) (t p : Point) :
    p ∈ square (corner L s t) L ↔ tile L s p = t := by
  simp only [square, mem_product, mem_Ico, corner, tile, Prod.ext_iff, ediv_eq_iff hL]

/-- One unit for a link with exactly one endpoint in the region. -/
def crosses (U : Finset Point) (e : Link) : ℕ :=
  if e.1 ∈ U ↔ e.2 ∈ U then 0 else 1

/-- Number of links crossing a cut, with multiplicity. -/
def crossings (E : List Link) (U : Finset Point) : ℕ :=
  (E.map (crosses U)).sum

/-- Number of shifts for which the endpoints lie in different tiles. Natural subtraction clips
the contribution of a very long move. -/
def separated (L : ℕ) (e : Link) : ℕ :=
  L ^ 2 - (L - (e.1.1 - e.2.1).natAbs) * (L - (e.1.2 - e.2.2).natAbs)

private theorem common_shifts_le {L : ℕ} (hL : 0 < L) {x y : ℤ} (hxy : x ≤ y) :
    (∑ i ∈ range L, if (x + i) / L = (y + i) / L then 1 else 0 : ℕ) =
      L - (x - y).natAbs := by
  have h : (0 : ℤ) < L := by omega
  have hstep (i : ℕ) : (x + i + L) / L = (x + i) / L + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self h.ne']
  by_cases hnear : y ≤ x + L
  · have hid (i : ℕ) : (if (x + i) / L = (y + i) / L then 1 else 0 : ℤ) =
        1 - ((y + i) / L - (x + i) / L) := by
      have h₁ := Int.ediv_le_ediv h (show x + i ≤ y + i by omega)
      have h₂ := Int.ediv_le_ediv h (show y + i ≤ x + i + L by omega)
      rw [hstep] at h₂
      split <;> omega
    have he : (∑ i ∈ range L, if (x + i) / L = (y + i) / L then 1 else 0 : ℤ) =
        L - (y - x) := by
      simp_rw [hid, sum_sub_distrib, Int.sum_range_add_ediv _ hL]
      simp
    have hc : ((∑ i ∈ range L, if (x + i) / L = (y + i) / L then 1 else 0 : ℕ) : ℤ) =
        L - (y - x) := by push_cast; exact he
    omega
  · have hne (i : ℕ) : (x + i) / L ≠ (y + i) / L := by
      have hl := Int.ediv_le_ediv h (show x + i + L ≤ y + i by omega)
      rw [hstep] at hl
      omega
    simp only [ite_eq_right (hne _), sum_const_zero]
    omega

private theorem common_shifts {L : ℕ} (hL : 0 < L) (x y : ℤ) :
    (∑ i ∈ range L, if (x + i) / L = (y + i) / L then 1 else 0 : ℕ) =
      L - (x - y).natAbs := by
  rcases le_total x y with h | h
  · exact common_shifts_le hL h
  · rw [show (x - y).natAbs = (y - x).natAbs by omega]
    simpa only [eq_comm] using common_shifts_le hL h

theorem sum_common {L : ℕ} (hL : 0 < L) (e : Link) :
    (∑ s ∈ range L ×ˢ range L, if tile L s e.1 = tile L s e.2 then 1 else 0 : ℕ) =
      (L - (e.1.1 - e.2.1).natAbs) * (L - (e.1.2 - e.2.2).natAbs) := by
  rw [← common_shifts hL, ← common_shifts hL, sum_product, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [tile, Prod.ext_iff]
  split_ifs <;> first | rfl | tauto

theorem sum_separated {L : ℕ} (hL : 0 < L) (e : Link) :
    (∑ s ∈ range L ×ˢ range L, if tile L s e.1 = tile L s e.2 then 0 else 1 : ℕ) =
      separated L e := by
  have hboth : (∑ s ∈ range L ×ˢ range L, if tile L s e.1 = tile L s e.2 then 0 else 1 : ℕ) +
      (∑ s ∈ range L ×ˢ range L, if tile L s e.1 = tile L s e.2 then 1 else 0 : ℕ) = L ^ 2 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _s ∈ range L ×ˢ range L, (1 : ℕ) := sum_congr rfl fun s _ ↦ by split <;> rfl
      _ = L ^ 2 := by simp [pow_two]
  rw [sum_common hL] at hboth
  unfold separated
  omega

private theorem sum_crosses_le {L : ℕ} (hL : 0 < L) (e : Link) (s : ℕ × ℕ)
    (I : Finset Point) :
    ∑ t ∈ I, crosses (square (corner L s t) L) e ≤
      2 * if tile L s e.1 = tile L s e.2 then 0 else 1 := by
  simp only [crosses, mem_square_corner hL]
  by_cases he : tile L s e.1 = tile L s e.2
  · simp [he]
  rw [ite_eq_right he, mul_one]
  calc
    _ ≤ ∑ t ∈ I, ((if tile L s e.1 = t then 1 else 0) +
        (if tile L s e.2 = t then 1 else 0)) := by
      refine sum_le_sum fun t _ ↦ ?_
      split_ifs <;> first | omega | tauto
    _ ≤ 2 := by rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]; split_ifs <;> decide

/-- Sum over all shifts and any collection of tiles for each shift. A separated pair can
contribute to at most two tile boundaries. -/
theorem sum_crossings_le {L : ℕ} (hL : 0 < L) (E : List Link) (I : ℕ × ℕ → Finset Point) :
    ∑ s ∈ range L ×ˢ range L, ∑ t ∈ I s, crossings E (square (corner L s t) L) ≤
      2 * (E.map (separated L)).sum := by
  induction E with
  | nil => simp [crossings]
  | cons e E ih =>
    simp only [crossings, List.map_cons, List.sum_cons, sum_add_distrib, mul_add]
    refine Nat.add_le_add ?_ ih
    rw [← sum_separated hL, mul_sum]
    exact sum_le_sum fun s _ ↦ sum_crosses_le hL e s (I s)

/-- Averaging charges at most the length of each link, capped at the tile size. -/
theorem separated_le (L : ℕ) (e : Link) : separated L e ≤ L * min L (length e) := by
  rw [mul_min_of_nonneg _ _ (Nat.zero_le L), le_min_iff, ← pow_two]
  refine ⟨Nat.sub_le .., ?_⟩
  unfold separated length
  rw [pow_two, Nat.sub_le_iff_le_add, Nat.sub_mul, Nat.mul_sub,
    Nat.mul_add]
  have h := Nat.mul_le_mul_left (e.1.1 - e.2.1).natAbs (Nat.sub_le L (e.1.2 - e.2.2).natAbs)
  rw [mul_comm _ L] at h
  omega

end AtomArray.Transport

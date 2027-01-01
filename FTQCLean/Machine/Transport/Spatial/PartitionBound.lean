/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Cells

/-!
# Space and movement from a lower bound on spatial partition costs

The geometrical estimates depend only on the cost of partitioning
the data into correctable cells. Subdivide only the crowded squares,
so idle ancillas may be distributed arbitrarily over the plane.
-/

open Finset

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pos : ι → Point}
  {E : List Link} {k d B : ℕ}

theorem CutDemand.separated_bound (h : CutDemand pos E d k)
    (hp : Function.Injective pos) {L : ℕ} (hL : 0 < L) (hsmall : L ^ 2 < d) :
    k * L ^ 2 ≤ 2 * (E.map (separated L)).sum := by
  calc
    k * L ^ 2 = ∑ _s ∈ range L ×ˢ range L, k := by simp [pow_two, mul_comm]
    _ ≤ _ := ?_
  refine le_trans ?_ (sum_crossings_le hL E (occupied pos L))
  refine sum_le_sum fun s _ ↦ ?_
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  apply h.le
  rw [Finset.mul_sum, ← tile_cover pos hL s]
  exact TileCost.biUnion _ _ _ (tile_disjoint pos hL s) fun t _ =>
    .single ((card_sites_le hp _).trans_lt ((card_square ..).trans_lt hsmall)) le_rfl

theorem CutDemand.clipped_bound (h : CutDemand pos E d k)
    (hp : Function.Injective pos) {L : ℕ} (hL : 0 < L) (hsmall : L ^ 2 < d) :
    k * L ≤ 2 * (E.map fun e ↦ min L (length e)).sum := by
  apply Nat.le_of_mul_le_mul_left _ hL
  rw [← mul_assoc, mul_comm L k, mul_assoc, ← pow_two, mul_left_comm L 2,
    ← List.sum_map_mul_left]
  exact (h.separated_bound hp hL hsmall).trans <|
    Nat.mul_le_mul_left _ <| List.sum_le_sum fun e _ ↦ separated_le L e

/-- A heavy square is charged to its own data count. The children
share the same data, and each has half the side length. -/
private theorem subdivide (hd : 2 ≤ d) (hp : Function.Injective pos)
    (hb : BoundaryBound E B) (t : ℕ) (z : Point) :
    TileCost pos E d (sites pos (square z (2 ^ t)))
      (B * 2 ^ t * (d + 2 * (sites pos (square z (2 ^ t))).card)) := by
  induction t generalizing z with
  | zero =>
    have hlt : (sites pos (square z (2 ^ 0))).card < d :=
      (card_sites_le hp _).trans_lt ((card_square ..).trans_lt (by norm_num; omega))
    exact .single hlt ((Nat.mul_le_mul_left d (hb z _)).trans (by rw [mul_comm d]; gcongr; omega))
  | succ t ih =>
    rw [pow_succ']
    let L := 2 ^ t
    let U := square z (2 * L)
    let F := fun b ↦ sites pos (square (child z L b) L)
    by_cases hlt : (sites pos U).card < d
    · exact .single hlt ((Nat.mul_le_mul_left d (hb z _)).trans
        (by rw [mul_comm d]; gcongr; omega))
    have he : ∑ b, (F b).card = (sites pos U).card :=
      (card_biUnion (child_disjoint pos z L)).symm.trans (congrArg card (child_cover pos z L))
    have h := TileCost.biUnion univ F (fun b => B * L * (d + 2 * (F b).card))
      (child_disjoint pos z L) (fun b _ => ih _)
    rw [show univ.biUnion F = sites pos U from child_cover pos z L] at h
    refine h.mono ?_
    calc
      _ = B * L * (4 * d + 2 * (sites pos U).card) := by
        rw [← mul_sum, sum_add_distrib, sum_const, ← mul_sum, he]
        simp
      _ ≤ B * (2 * L) * (d + 2 * (sites pos U).card) := by
        rw [show B * (2 * L) * (d + 2 * (sites pos U).card) =
          B * L * (2 * (d + 2 * (sites pos U).card)) by ring]
        exact Nat.mul_le_mul_left _ (by omega)

private theorem CutDemand.adaptive_at (h : CutDemand pos E d k) (hd : 2 ≤ d)
    (hp : Function.Injective pos) (hb : BoundaryBound E B) (t : ℕ) (s : ℕ × ℕ) :
    d * k ≤ d * (∑ u ∈ occupied pos (2 ^ t) s,
        crossings E (square (corner (2 ^ t) s u) (2 ^ t))) +
      3 * B * 2 ^ t * Fintype.card ι := by
  let L := 2 ^ t
  have hL : 0 < L := by unfold L; positivity
  let I := occupied pos L s
  let U := fun u ↦ square (corner L s u) L
  let F := fun u ↦ sites pos (U u)
  have hsum : ∑ u ∈ I, (F u).card = Fintype.card ι := by
    have hsum := card_biUnion (tile_disjoint pos hL s)
    rw [tile_cover pos hL, card_univ] at hsum
    exact hsum.symm
  have ht : ∀ u ∈ I, TileCost pos E d (F u)
      (d * crossings E (U u) + 3 * B * L * (F u).card) := by
    intro u _
    rcases lt_or_ge (F u).card d with hu | hu
    · exact .single hu (Nat.le_add_right ..)
    refine (subdivide hd hp hb t (corner L s u)).mono ?_
    refine le_trans ?_ (Nat.le_add_left ..)
    change B * L * (d + 2 * (F u).card) ≤ _
    rw [show 3 * B * L * (F u).card = B * L * (3 * (F u).card) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hh := TileCost.biUnion I F _ (tile_disjoint pos hL s) ht
  rw [show I.biUnion F = univ from tile_cover pos hL s, sum_add_distrib, ← mul_sum,
    ← mul_sum, hsum] at hh
  exact h.le hh

/-- **All dyadic scales.** Sparse tiles pay just their crossing counts. Dense tiles pay at
most three times their data count times the side length and the boundary coefficient, divided
by the distance. -/
theorem CutDemand.adaptive_bound (h : CutDemand pos E d k) (hd' : 2 ≤ d)
    (hp : Function.Injective pos) (hb : BoundaryBound E B) (t : ℕ) :
    d * k * 2 ^ t ≤ 2 * d * work E + 3 * (B * Fintype.card ι) * (2 ^ t) ^ 2 := by
  let L := 2 ^ t
  have hL : 0 < L := by unfold L; positivity
  let A := range L ×ˢ range L
  have hA : A.card = L ^ 2 := by simp [A, pow_two]
  apply Nat.le_of_mul_le_mul_left _ hL
  calc
    _ = ∑ _s ∈ A, d * k := by rw [sum_const, hA, smul_eq_mul]; unfold L; ring
    _ ≤ ∑ s ∈ A, (d * (∑ u ∈ occupied pos L s, crossings E (square (corner L s u) L)) +
        3 * B * L * Fintype.card ι) := sum_le_sum fun s _ ↦ h.adaptive_at hd' hp hb t s
    _ ≤ d * (2 * (L * work E)) + L ^ 2 * (3 * B * L * Fintype.card ι) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, hA, smul_eq_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ ((sum_crossings_le hL E (occupied pos L)).trans
        (Nat.mul_le_mul_left _ (sum_separated_le E L)))) le_rfl
    _ = _ := by unfold L; ring

/-- Balance a bound valid at every dyadic length. The scale is chosen using only the total
work per logical qubit, so no division by the possibly zero boundary coefficient occurs. -/
private theorem balance {k d W B : ℕ} (hk : k ≤ 2 * W)
    (h : ∀ t : ℕ, d * k * 2 ^ t ≤ 2 * d * W + 3 * B * (2 ^ t) ^ 2) :
    k ^ 2 * d ≤ 27 * B * W := by
  rcases k.eq_zero_or_pos with rfl | hk'
  · simp
  obtain ⟨t, hlo, hhi⟩ := exists_nat_pow_near
    ((Nat.le_div_iff_mul_le hk').mpr (show 1 * k ≤ 6 * W by omega)) (show 1 < (2 : ℕ) by decide)
  let L := 2 ^ t
  have hu : L * k ≤ 6 * W := (Nat.le_div_iff_mul_le hk').mp hlo
  have hl : 3 * W ≤ L * k := by
    rw [pow_succ, Nat.div_lt_iff_lt_mul hk'] at hhi
    change 6 * W < L * 2 * k at hhi
    rw [mul_right_comm L 2 k] at hhi
    omega
  have hquad : (L * k) ^ 2 + 18 * W ^ 2 ≤ 9 * W * (L * k) := by
    nlinarith only [hl, hu]
  apply Nat.le_of_mul_le_mul_left (c := L ^ 2) _ (by unfold L; positivity)
  have ht : d * k * L ≤ 2 * d * W + 3 * B * L ^ 2 := h t
  calc
    _ = d * (L * k) ^ 2 := by ring
    _ ≤ L ^ 2 * (27 * B * W) := by
      nlinarith only [Nat.mul_le_mul_left d hquad, Nat.mul_le_mul_left (9 * W) ht]

/-- **Work versus boundary capacity.** For any demand `k` on distinct
integer sites the product of work and boundary coefficient is at least `k² d / (27 n)`.
No assumption is made on the number or location of idle sites. -/
theorem CutDemand.work_bound (h : CutDemand pos E d k) (hd' : 2 ≤ d)
    (hp : Function.Injective pos) (hb : BoundaryBound E B) :
    k ^ 2 * d ≤ 27 * (B * Fintype.card ι) * work E := by
  apply balance _ (h.adaptive_bound hd' hp hb)
  have h1 := h.separated_bound hp (L := 1) (by decide) (by norm_num; omega)
  simpa using h1.trans (Nat.mul_le_mul_left 2 (sum_separated_le E 1))

end AtomArray.Transport

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Squares
import FTQCLean.Quantum.Code.CutRank

/-!
# A transport tradeoff from correctable regions

One nonzero codeword suffices. Let `E` be a list of links paying for its Schmidt ranks across
spatial cuts, with total Manhattan length `W`. If at most `B L` links cross any square of side
`L`, then a code of dimension at least `2^k`, distance at least `d ≥ 2`, on `n` distinct
integer sites satisfies

* `k L² ≤ 2 ∑ e, separated L e` whenever `L² < d`;
* `k² d ≤ 27 B n W`.

The second bound allows many more physical atoms than data sites. First average over all shifts
of a coarse square tiling, and recursively subdivide *only* the tiles with at least `d` data sites.
The contribution of the subdivisions is controlled by the sum of the numbers of data sites,
even on an unbounded plane with a nonuniform distribution of ancillas.

The use of correctable partitions follows Baspin, Fawzi and Shayeghi, arXiv:2302.04317,
Theorems 23–24. Compare also arXiv:2609.39705v3, Appendix D.4, for fixed hardware graphs.
Here both the endpoints of links and the data layout may vary with the branch.
-/

open Finset ManyBody

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {pos : ι → Point} {Q : QCode (∀ i, X i)} {ψ : (∀ i, X i) → ℂ}
  {E : List Link} {k d B : ℕ}

/-- The links of a branch pay for every finite spatial cut. No codes or distances enter this
definition. A tensor product needs no links, a crossing CZ or a crossing qubit needs one. -/
def Pays (pos : ι → Point) (E : List Link) (ψ : (∀ i, X i) → ℂ) : Prop :=
  ∀ U, cutRank (sites pos U) ψ ≤ 2 ^ crossings E U

private theorem bits_le (hk : 2 ^ k ≤ Module.finrank ℂ Q) : k ≤ Q.regionBits univ := by
  exact (Nat.clog_pow 2 k (by decide)).symm.le.trans
    (Nat.clog_mono_right 2 (hk.trans Q.finrank_le_regionRank_univ))

private theorem Pays.local_bound (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hd : Q.DistGE d) (U : Finset Point) (hU : (sites pos U).card < d) :
    Q.regionBits (sites pos U) ≤ crossings E U :=
  Nat.clog_le_of_le_pow ((QCode.regionRank_le_cutRank (hd _ hU) hc hne).trans (h U))

/-- Exact shifted-grid inequality. Unlike the sum of lengths, the right side gives no extra
credit to a link once one of its coordinate displacements reaches `L`. -/
theorem Pays.separated_bound (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hp : Function.Injective pos)
    {L : ℕ} (hL : 0 < L) (hsmall : L ^ 2 < d) :
    k * L ^ 2 ≤ 2 * (E.map (separated L)).sum := by
  calc
    k * L ^ 2 = ∑ _s ∈ range L ×ˢ range L, k := by simp [pow_two, mul_comm]
    _ ≤ _ := ?_
  refine le_trans ?_ (sum_crossings_le hL E (occupied pos L))
  refine sum_le_sum fun s _ ↦ ?_
  have ht := Q.regionBits_biUnion_le _ _ (tile_disjoint pos hL s)
  rw [tile_cover pos hL] at ht
  refine (bits_le hk).trans <| ht.trans <| sum_le_sum fun t _ ↦
    h.local_bound hc hne hd _ ?_
  exact (card_sites_le hp _).trans_lt ((card_square ..).trans_lt hsmall)

/-- This form counts total work, with each individual link charged at most `L`. -/
theorem Pays.clipped_bound (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hp : Function.Injective pos)
    {L : ℕ} (hL : 0 < L) (hsmall : L ^ 2 < d) :
    k * L ≤ 2 * (E.map fun e ↦ min L (length e)).sum := by
  apply Nat.le_of_mul_le_mul_left _ hL
  rw [← mul_assoc, mul_comm L k, mul_assoc, ← pow_two, mul_left_comm L 2,
    ← List.sum_map_mul_left]
  exact (h.separated_bound hc hne hk hd hp hL hsmall).trans <|
    Nat.mul_le_mul_left _ <| List.sum_le_sum fun e _ ↦ separated_le L e

/-- A heavy square can be charged to its own data count. After subdivision its four children
share the same data, and each has half the side length. -/
private theorem Pays.subdivide (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hd : Q.DistGE d) (hd' : 2 ≤ d) (hp : Function.Injective pos)
    (hb : BoundaryBound E B) (t : ℕ) (z : Point) :
    d * Q.regionBits (sites pos (square z (2 ^ t))) ≤
      B * 2 ^ t * (d + 2 * (sites pos (square z (2 ^ t))).card) := by
  induction t generalizing z with
  | zero =>
    let U := square z (2 ^ 0)
    have hlt : (sites pos U).card < d :=
      (card_sites_le hp U).trans_lt ((card_square ..).trans_lt (by norm_num; omega))
    have hle := (h.local_bound hc hne hd U hlt).trans (hb z _)
    exact (Nat.mul_le_mul_left d hle).trans (by rw [mul_comm d]; gcongr; omega)
  | succ t ih =>
    rw [pow_succ']
    let L := 2 ^ t
    let U := square z (2 * L)
    let F := fun b ↦ sites pos (square (child z L b) L)
    by_cases hlt : (sites pos U).card < d
    · have hle := (h.local_bound hc hne hd U hlt).trans (hb z _)
      exact (Nat.mul_le_mul_left d hle).trans (by rw [mul_comm d]; gcongr; omega)
    have he : ∑ b, (F b).card = (sites pos U).card :=
      (card_biUnion (child_disjoint pos z L)).symm.trans (congrArg card (child_cover pos z L))
    have hpart : Q.regionBits (sites pos U) ≤ ∑ b, Q.regionBits (F b) := by
      have hpart := Q.regionBits_biUnion_le _ _ (child_disjoint pos z L)
      rw [child_cover] at hpart
      exact hpart
    change d * Q.regionBits (sites pos U) ≤ B * (2 * L) * (d + 2 * (sites pos U).card)
    calc
      _ ≤ ∑ b, d * Q.regionBits (F b) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hpart
      _ ≤ ∑ b, B * L * (d + 2 * (F b).card) := sum_le_sum fun b _ ↦ ih _
      _ = B * L * (4 * d + 2 * (sites pos U).card) := by
        rw [← mul_sum, sum_add_distrib, sum_const, ← mul_sum, he]
        simp
      _ ≤ _ := by
        rw [show B * (2 * L) * (d + 2 * (sites pos U).card) =
          B * L * (2 * (d + 2 * (sites pos U).card)) by ring]
        exact Nat.mul_le_mul_left _ (by omega)

private theorem Pays.adaptive_at (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hd' : 2 ≤ d)
    (hp : Function.Injective pos) (hb : BoundaryBound E B) (t : ℕ) (s : ℕ × ℕ) :
    d * k ≤ d * (∑ u ∈ occupied pos (2 ^ t) s,
        crossings E (square (corner (2 ^ t) s u) (2 ^ t))) +
      3 * B * 2 ^ t * Fintype.card ι := by
  let L := 2 ^ t
  have hL : 0 < L := by unfold L; positivity
  let I := occupied pos L s
  let U := fun u ↦ square (corner L s u) L
  let F := fun u ↦ sites pos (U u)
  have ht := Q.regionBits_biUnion_le _ _ (tile_disjoint pos hL s)
  rw [tile_cover pos hL] at ht
  have hsum : ∑ u ∈ I, (F u).card = Fintype.card ι := by
    have hsum := card_biUnion (tile_disjoint pos hL s)
    rw [tile_cover pos hL, card_univ] at hsum
    exact hsum.symm
  calc
    d * k ≤ ∑ u ∈ I, d * Q.regionBits (F u) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((bits_le hk).trans ht)
    _ ≤ ∑ u ∈ I, (d * crossings E (U u) + 3 * B * L * (F u).card) := by
      refine sum_le_sum fun u _ ↦ ?_
      rcases lt_or_ge (F u).card d with hu | hu
      · exact (Nat.mul_le_mul_left _ (h.local_bound hc hne hd (U u) hu)).trans (Nat.le_add_right ..)
      · refine (h.subdivide hc hne hd hd' hp hb t (corner L s u)).trans ?_
        refine le_trans ?_ (Nat.le_add_left ..)
        change B * L * (d + 2 * (F u).card) ≤ _
        rw [show 3 * B * L * (F u).card = B * L * (3 * (F u).card) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum]

/-- **All dyadic scales.** Sparse tiles pay just their crossing counts. Dense tiles pay at
most three times their data count times the side length and the boundary coefficient, divided
by the distance. -/
theorem Pays.adaptive_bound (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hd' : 2 ≤ d)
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
        3 * B * L * Fintype.card ι) := sum_le_sum fun s _ ↦ h.adaptive_at hc hne hk hd hd' hp hb t s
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

/-- **Work versus boundary capacity.** For one nonzero codeword of a possibly nonadditive
code on distinct integer sites, the product of total link length and boundary coefficient
is at least `k² d / (27 n)`. No assumption is made on the number or location of idle sites. -/
theorem Pays.work_bound (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hd' : 2 ≤ d)
    (hp : Function.Injective pos) (hb : BoundaryBound E B) :
    k ^ 2 * d ≤ 27 * (B * Fintype.card ι) * work E := by
  apply balance _ (h.adaptive_bound hc hne hk hd hd' hp hb)
  have h1 := h.separated_bound hc hne hk hd hp (L := 1) (by decide) (by norm_num; omega)
  simpa using h1.trans (Nat.mul_le_mul_left 2 (sum_separated_le E 1))

end AtomArray.Transport

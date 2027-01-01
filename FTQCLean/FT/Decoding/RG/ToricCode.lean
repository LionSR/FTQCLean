/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.RG.Threshold

/-!
# The renormalization group decoder of the toric code

The two-dimensional toric code on the `L × L` torus, for `Z` errors: the qubits are the edges, the
checks the vertex operators, the stabilizers the products of face operators. The edge `(0, u)` goes
from `u` to `u + (1, 0)` and `(1, u)` from `u` to `u + (0, 1)`; it sits at the site `u`. The check
of the vertex `v` sits at the elementary cube with lowest corner `v - (1, 1)`, whose vertices are
the sites of the four edges at `v`. The `X` errors are decoded in the same way on the dual lattice.

* `mem_range_face`: a cycle that crosses some column and some row of the torus nowhere is a sum of
  faces.
* `toricData`: the toric code satisfies the topological order condition of Bravyi and Haah
  (arXiv:1112.3252, Definition 1) at the scale `Lt = L / 3`.
* `toric_rpow_lt_card_of_fail`, `toric_prob_fail_le`: so the decoder of Bravyi and Haah corrects
  every `Z` error on at most `((L / 3 - 2) / 6) ^ log_6 3` sites, and under local stochastic noise
  of rate `p` fails with probability at most `L ^ 2 (204800 p) ^ (((L / 3 - 2) / 6) ^ log_6 3)`.
-/

open Finset

namespace RGDecoder

namespace Toric

variable {L : ℕ} [NeZero L]

/-- The vertices of the torus. -/
abbrev Vert (L : ℕ) : Type := ZMod L × ZMod L

/-- The edges of the torus: a direction and the lower end. -/
abbrev Edge (L : ℕ) : Type := Fin 2 × Vert L

/-- The vertex checks. -/
def H : (Edge L → F2) →ₗ[F2] (Vert L → F2) where
  toFun y v := y (0, v) + y (1, v) + y (0, (v.1 - 1, v.2)) + y (1, (v.1, v.2 - 1))
  map_add' a b := by
    funext v
    simp only [Pi.add_apply]
    ring
  map_smul' c a := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [NeZero L] in
theorem H_apply (y : Edge L → F2) (v : Vert L) :
    H y v = y (0, v) + y (1, v) + y (0, (v.1 - 1, v.2)) + y (1, (v.1, v.2 - 1)) := rfl

/-- The boundaries of the faces; the face `u` has lowest corner `u`. -/
def face : (Vert L → F2) →ₗ[F2] (Edge L → F2) where
  toFun f e := if e.1 = 0 then f e.2 + f (e.2.1, e.2.2 - 1) else f e.2 + f (e.2.1 - 1, e.2.2)
  map_add' a b := by
    funext e
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c a := by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

omit [NeZero L] in
theorem face_zero (f : Vert L → F2) (u : Vert L) : face f (0, u) = f u + f (u.1, u.2 - 1) := rfl

omit [NeZero L] in
theorem face_one (f : Vert L → F2) (u : Vert L) : face f (1, u) = f u + f (u.1 - 1, u.2) := rfl

omit [NeZero L] in
theorem H_face (f : Vert L → F2) : H (face f) = 0 := by
  funext v
  rw [H_apply, face_zero, face_one, face_zero, face_one, Pi.zero_apply]
  have h1 := F2.add_self (f v)
  have h2 := F2.add_self (f (v.1, v.2 - 1))
  have h3 := F2.add_self (f (v.1 - 1, v.2))
  have h4 := F2.add_self (f (v.1 - 1, v.2 - 1))
  linear_combination (exp := 1) h1 + h2 + h3 + h4

/-! ### Cycles are boundaries -/

theorem sum_range_add (g : ZMod L → F2) (b : ZMod L) :
    ∑ k ∈ range L, g (b + k) = ∑ x, g x := by
  refine sum_bij' (fun k _ => b + k) (fun x _ => (x - b).val) (fun _ _ => mem_univ _)
    (fun x _ => mem_range.2 (ZMod.val_lt _)) (fun k hk => ?_) (fun x _ => ?_) (fun _ _ => rfl)
  · rw [add_sub_cancel_left, ZMod.val_cast_of_lt (mem_range.1 hk)]
  · rw [ZMod.natCast_zmod_val, add_sub_cancel]

omit [NeZero L] in
theorem natCast_ne_neg_one {n : ℕ} (hn : n + 1 < L) : (n : ZMod L) ≠ -1 := by
  intro h
  have h1 : ((n + 1 : ℕ) : ZMod L) = 0 := by push_cast; rw [h]; ring
  rw [ZMod.natCast_eq_zero_iff] at h1
  exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)

theorem val_neg_one_add_one : (-1 : ZMod L).val + 1 = L := by
  have h1 : (((-1 : ZMod L).val + 1 : ℕ) : ZMod L) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 := ZMod.val_lt (-1 : ZMod L)
  exact le_antisymm (by omega) (Nat.le_of_dvd (by omega) h1)

/-- The vertical edges of a row of a cycle add up to the same in all rows. -/
theorem colSum_eq {y : Edge L → F2} (hy : H y = 0) (r j : ZMod L) :
    ∑ x, y (1, (x, j)) = ∑ x, y (1, (x, r)) := by
  have step : ∀ j : ZMod L, ∑ x, y (1, (x, j)) = ∑ x, y (1, (x, j - 1)) := by
    intro j
    have h1 : ∑ x, H y (x, j) = 0 := by rw [hy]; simp
    simp only [H_apply, sum_add_distrib] at h1
    have h2 : ∑ x : ZMod L, y (0, (x - 1, j)) = ∑ x, y (0, (x, j)) :=
      Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ => rfl
    rw [h2] at h1
    have h3 := F2.add_self (∑ x, y (0, (x, j)))
    have h4 := F2.add_self (∑ x, y (1, (x, j - 1)))
    linear_combination (exp := 1) h1 - h3 - h4
  have key : ∀ n : ℕ, ∑ x, y (1, (x, r + n)) = ∑ x, y (1, (x, r)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [step, ← ih]
      push_cast
      ring_nf
  have := key (j - r).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- **A cycle that misses a column and a row is a sum of faces.** If no horizontal edge of the cycle
`y` starts in the column `c` and no vertical edge starts in the row `r`, then `y` is the boundary of
a set of faces. -/
theorem mem_range_face (hL : 1 < L) {y : Edge L → F2} (hy : H y = 0) (c : ZMod L)
    (hc : ∀ j, y (0, (c, j)) = 0) (r : ZMod L) (hr : ∀ x, y (1, (x, r)) = 0) :
    y ∈ LinearMap.range face := by
  have : Fact (1 < L) := ⟨hL⟩
  have hV : ∀ j, ∑ x, y (1, (x, j)) = 0 := fun j => by
    rw [colSum_eq hy r j]
    simp [hr]
  set t : ZMod L → ℕ := fun x => (x - (c + 1)).val with ht
  have htx : ∀ x, c + 1 + (t x : ZMod L) = x := fun x => by
    simp only [ht, ZMod.natCast_zmod_val]
    ring
  set f : Vert L → F2 := fun p => ∑ k ∈ range (t p.1 + 1), y (1, (c + 1 + k, p.2)) with hf
  -- the cycle condition
  have hcyc : ∀ x j, y (1, (x, j)) + y (1, (x, j - 1)) = y (0, (x, j)) + y (0, (x - 1, j)) := by
    intro x j
    have h1 := congrFun hy (x, j)
    rw [H_apply, Pi.zero_apply] at h1
    have h2 := F2.add_self (y (0, (x, j)))
    have h3 := F2.add_self (y (0, (x - 1, j)))
    linear_combination (exp := 1) h1 - h2 - h3
  have htel : ∀ j (n : ℕ), ∑ k ∈ range (n + 1),
      (y (1, (c + 1 + k, j)) + y (1, (c + 1 + k, j - 1))) = y (0, (c + 1 + n, j)) := by
    intro j n
    induction n with
    | zero =>
      rw [sum_range_one, hcyc]
      simp [hc]
    | succ n ih =>
      rw [sum_range_succ, ih, hcyc]
      have e : c + 1 + ((n + 1 : ℕ) : ZMod L) - 1 = c + 1 + (n : ZMod L) := by push_cast; ring
      rw [e]
      have := F2.add_self (y (0, (c + 1 + n, j)))
      push_cast
      linear_combination (exp := 1) this
  refine ⟨f, funext fun e => ?_⟩
  obtain ⟨d, x, j⟩ := e
  fin_cases d
  · -- a horizontal edge
    change face f (0, (x, j)) = y (0, (x, j))
    rw [face_zero]
    simp only [hf]
    rw [← sum_add_distrib, htel, htx]
  · -- a vertical edge
    change face f (1, (x, j)) = y (1, (x, j))
    rw [face_one]
    simp only [hf]
    by_cases hx : x = c + 1
    · subst hx
      have h1 : t (c + 1) = 0 := by simp [ht]
      have h2 : t (c + 1 - 1) + 1 = L := by
        simp only [ht]
        rw [show c + 1 - 1 - (c + 1) = -1 by ring]
        exact val_neg_one_add_one
      rw [h1, h2, sum_range_add (fun x => y (1, (x, j))), hV, sum_range_one]
      simp
    · have h1 : t x = t (x - 1) + 1 := by
        have h3 : (1 : ZMod L).val ≤ (x - (c + 1)).val := by
          rw [ZMod.val_one, Nat.one_le_iff_ne_zero]
          intro h0
          rw [ZMod.val_eq_zero, sub_eq_zero] at h0
          exact hx h0
        rw [ZMod.val_one] at h3
        have h4 : (x - 1 - (c + 1)).val = (x - (c + 1)).val - 1 := by
          rw [show x - 1 - (c + 1) = x - (c + 1) - 1 by ring, ZMod.val_sub (by rwa [ZMod.val_one]),
            ZMod.val_one]
        change (x - (c + 1)).val = (x - 1 - (c + 1)).val + 1
        omega
      have e : c + 1 + ((t (x - 1) + 1 : ℕ) : ZMod L) = x := by rw [← h1]; exact htx x
      rw [h1, sum_range_succ, e]
      have := F2.add_self (∑ k ∈ range (t (x - 1) + 1), y (1, (c + 1 + k, j)))
      linear_combination (exp := 1) this

/-! ### Straight paths -/

/-- The horizontal path of `n` edges from `p`. -/
def hpath (p : Vert L) (n : ℕ) : Edge L → F2 :=
  ∑ k ∈ range n, Pi.single ((0 : Fin 2), (p.1 + k, p.2)) 1

/-- The vertical path of `n` edges from `p`. -/
def vpath (p : Vert L) (n : ℕ) : Edge L → F2 :=
  ∑ k ∈ range n, Pi.single ((1 : Fin 2), (p.1, p.2 + k)) 1

theorem one_ne_zero_fin : (1 : Fin 2) ≠ 0 := by decide

omit [NeZero L] in
theorem H_single_zero (u : Vert L) :
    H (Pi.single ((0 : Fin 2), u) 1) = Pi.single u 1 + Pi.single (u.1 + 1, u.2) 1 := by
  obtain ⟨u1, u2⟩ := u
  funext v
  obtain ⟨v1, v2⟩ := v
  simp only [H_apply, Pi.single_apply, Pi.add_apply, Prod.mk.injEq, one_ne_zero_fin,
    false_and, ite_false, true_and, add_zero, sub_eq_iff_eq_add]

omit [NeZero L] in
theorem H_single_one (u : Vert L) :
    H (Pi.single ((1 : Fin 2), u) 1) = Pi.single u 1 + Pi.single (u.1, u.2 + 1) 1 := by
  obtain ⟨u1, u2⟩ := u
  funext v
  obtain ⟨v1, v2⟩ := v
  simp only [H_apply, Pi.single_apply, Pi.add_apply, Prod.mk.injEq, one_ne_zero_fin.symm,
    false_and, ite_false, true_and, zero_add, add_zero, sub_eq_iff_eq_add]

omit [NeZero L] in
theorem H_hpath (p : Vert L) (n : ℕ) :
    H (hpath p n) = Pi.single p 1 + Pi.single (p.1 + n, p.2) 1 := by
  induction n with
  | zero => simp [hpath, F2.vec_add_self]
  | succ n ih =>
    rw [hpath, sum_range_succ, map_add, ← hpath, ih, H_single_zero]
    have := F2.vec_add_self (Pi.single (p.1 + (n : ZMod L), p.2) (1 : F2))
    push_cast
    rw [add_assoc (p.1 : ZMod L)]
    linear_combination (exp := 1) this

omit [NeZero L] in
theorem H_vpath (p : Vert L) (n : ℕ) :
    H (vpath p n) = Pi.single p 1 + Pi.single (p.1, p.2 + n) 1 := by
  induction n with
  | zero => simp [vpath, F2.vec_add_self]
  | succ n ih =>
    rw [vpath, sum_range_succ, map_add, ← vpath, ih, H_single_one]
    have := F2.vec_add_self (Pi.single (p.1, p.2 + (n : ZMod L)) (1 : F2))
    push_cast
    rw [add_assoc (p.2 : ZMod L)]
    linear_combination (exp := 1) this

omit [NeZero L] in
theorem hpath_ne {p : Vert L} {n : ℕ} {e : Edge L} (h : hpath p n e ≠ 0) :
    ∃ k < n, e = (0, (p.1 + k, p.2)) := by
  rw [hpath, Finset.sum_apply] at h
  obtain ⟨k, hk, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨k, mem_range.1 hk, ?_⟩
  by_contra h'
  exact hne (Pi.single_eq_of_ne h' _)

omit [NeZero L] in
theorem vpath_ne {p : Vert L} {n : ℕ} {e : Edge L} (h : vpath p n e ≠ 0) :
    ∃ k < n, e = (1, (p.1, p.2 + k)) := by
  rw [vpath, Finset.sum_apply] at h
  obtain ⟨k, hk, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨k, mem_range.1 hk, ?_⟩
  by_contra h'
  exact hne (Pi.single_eq_of_ne h' _)

/-- The path from the corner `m` up and then right to `v`. -/
def comb (m v : Vert L) : Edge L → F2 :=
  vpath m (v.2 - m.2).val + hpath (m.1, v.2) (v.1 - m.1).val

theorem H_comb (m v : Vert L) : H (comb m v) = Pi.single m 1 + Pi.single v 1 := by
  rw [comb, map_add, H_vpath, H_hpath, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  simp only [add_sub_cancel]
  have := F2.vec_add_self (Pi.single (m.1, v.2) (1 : F2))
  linear_combination (exp := 1) this

/-! ### Arcs -/

omit [NeZero L] in
theorem val_eq_of_eq_add {a z : ZMod L} {n : ℕ} (h : z = a + n) (hn : n < L) : (z - a).val = n := by
  rw [h, add_sub_cancel_left, ZMod.val_cast_of_lt hn]

theorem eq_add_val (z a : ZMod L) : z = a + ((z - a).val : ZMod L) := by
  rw [ZMod.natCast_zmod_val]; ring

/-- **Points between two points of a short arc lie in every short arc that contains both.** -/
theorem arc {Lt ℓ : ℕ} (hL : 2 * Lt + 1 < L) (hℓ : ℓ ≤ Lt) {a b w v z : ZMod L}
    (hv : (v - a).val ≤ Lt + 1) (hwz : (w - a).val ≤ (z - a).val)
    (hzv : (z - a).val ≤ (v - a).val) (hw : ∃ n ≤ ℓ, w - 1 = b + n)
    (hvb : ∃ n ≤ ℓ, v - 1 = b + n) : ∃ n ≤ ℓ + 1, z = b + n := by
  obtain ⟨nw, hnw, ew⟩ := hw
  obtain ⟨nv, hnv, ev⟩ := hvb
  have hz := eq_add_val z a
  have hw' := eq_add_val w a
  have hv' := eq_add_val v a
  set tw := (w - a).val
  set tv := (v - a).val
  set tz := (z - a).val
  have key : (tv : ℤ) - tw - (nv - nw) = 0 := by
    have h1 : (((tv : ℤ) - tw - (nv - nw) : ℤ) : ZMod L) = 0 := by
      push_cast
      linear_combination -hv' + hw' + ev - ew
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    obtain ⟨k, hk⟩ := h1
    have h2 : (tv : ℤ) - tw - (nv - nw) < L := by omega
    have h3 : -(L : ℤ) < (tv : ℤ) - tw - (nv - nw) := by omega
    rw [hk] at h2 h3 ⊢
    have hL0 : (0 : ℤ) < L := by omega
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · nlinarith
    · ring
    · nlinarith
  refine ⟨nw + 1 + (tz - tw), by omega, ?_⟩
  push_cast [Nat.cast_sub hwz]
  linear_combination hz - hw' + ew

/-! ### Topological order -/

/-- The site of an edge. -/
def site (u : Vert L) : LatticeSite L 2 := ![u.1, u.2]

omit [NeZero L] in
@[simp] theorem site_zero (u : Vert L) : site u 0 = u.1 := rfl

omit [NeZero L] in
@[simp] theorem site_one (u : Vert L) : site u 1 = u.2 := rfl

/-- The elementary cube of the check of a vertex. -/
def cube (v : Vert L) : LatticeSite L 2 := ![v.1 - 1, v.2 - 1]

omit [NeZero L] in
@[simp] theorem cube_zero (v : Vert L) : cube v 0 = v.1 - 1 := rfl

omit [NeZero L] in
@[simp] theorem cube_one (v : Vert L) : cube v 1 = v.2 - 1 := rfl

/-- An operator near a square with lowest corner `a`. -/
def Near (Lt : ℕ) (a : LatticeSite L 2) (y : Edge L → F2) : Prop :=
  ∀ e, y e ≠ 0 → ∀ j, ∃ n ≤ Lt, site e.2 j = a j + (n : ℕ)

omit [NeZero L] in
theorem not_near_left {Lt : ℕ} (hL : Lt + 1 < L) {a z : ZMod L} (h : ∃ n ≤ Lt, z = a + n) :
    z ≠ a - 1 := by
  obtain ⟨n, hn, rfl⟩ := h
  intro h
  exact natCast_ne_neg_one (L := L) (n := n) (by omega) (by linear_combination h)

/-- **Condition (1)**: a cycle near a small square is a sum of faces. -/
theorem tqo_one {Lt : ℕ} (hL : Lt + 1 < L) {a : LatticeSite L 2} {y : Edge L → F2}
    (hy : Near Lt a y) (h0 : H y = 0) : y ∈ LinearMap.range face := by
  refine mem_range_face (by omega) h0 (a 0 - 1) (fun j => ?_) (a 1 - 1) (fun x => ?_)
  · by_contra h
    exact not_near_left hL (hy _ h 0) rfl
  · by_contra h
    exact not_near_left hL (hy _ h 1) rfl

omit [NeZero L] in
/-- The defects of an operator near a square are near the square. -/
theorem defect_near {Lt : ℕ} (hL : Lt + 1 < L) {a : LatticeSite L 2} {y : Edge L → F2}
    (hy : Near Lt a y) {v : Vert L} (hv : H y v ≠ 0) (j : Fin 2) :
    (site v j - a j).val ≤ Lt + 1 := by
  have key : ∀ u : Vert L, ∀ d : Fin 2, y (d, u) ≠ 0 → ∀ j, (site u j - a j).val ≤ Lt := by
    intro u d h j
    obtain ⟨n, hn, e⟩ := hy _ h j
    rw [val_eq_of_eq_add e (by omega)]
    exact hn
  have shift : ∀ u : Vert L, ∀ d : Fin 2, y (d, u) ≠ 0 → ∀ j, site v j = site u j ∨
      site v j = site u j + 1 → (site v j - a j).val ≤ Lt + 1 := by
    intro u d h j hj
    obtain ⟨n, hn, e⟩ := hy _ h j
    rcases hj with hj | hj
    · rw [hj, val_eq_of_eq_add e (by omega)]; omega
    · rw [val_eq_of_eq_add (n := n + 1) (by rw [hj, e]; push_cast; ring) (by omega)]; omega
  rw [H_apply] at hv
  by_cases h1 : y (0, v) ≠ 0
  · exact (key v 0 h1 j).trans (Nat.le_succ _)
  by_cases h2 : y (1, v) ≠ 0
  · exact (key v 1 h2 j).trans (Nat.le_succ _)
  by_cases h3 : y (0, (v.1 - 1, v.2)) ≠ 0
  · refine shift _ 0 h3 j ?_
    fin_cases j
    · right; simp
    · left; simp
  by_cases h4 : y (1, (v.1, v.2 - 1)) ≠ 0
  · refine shift _ 1 h4 j ?_
    fin_cases j
    · left; simp
    · right; simp
  push Not at h1 h2 h3 h4
  exact absurd (by rw [h1, h2, h3, h4]; simp) hv

/-- Every edge meets two checks, so the number of defects is even. -/
theorem card_defects_eq_zero (y : Edge L → F2) : ((univ.filter (H y · ≠ 0)).card : F2) = 0 := by
  have h1 : ∑ v, H y v = ((univ.filter (H y · ≠ 0)).card : F2) := by
    rw [← sum_filter_ne_zero, cast_card]
    exact sum_congr rfl fun v hv => F2.eq_one_of_ne_zero (mem_filter.1 hv).2
  rw [← h1]
  simp only [H_apply, sum_add_distrib]
  have e1 : ∑ v : Vert L, y (0, (v.1 - 1, v.2)) = ∑ v, y (0, v) :=
    Fintype.sum_equiv ((Equiv.subRight 1).prodCongr (Equiv.refl _)) _ _ fun _ => rfl
  have e2 : ∑ v : Vert L, y (1, (v.1, v.2 - 1)) = ∑ v, y (1, v) :=
    Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.subRight 1)) _ _ fun _ => rfl
  rw [e1, e2]
  have h2 := F2.add_self (∑ v, y (0, v))
  have h3 := F2.add_self (∑ v, y (1, v))
  linear_combination (exp := 1) h2 + h3

/-- **Condition (2)**: an operator near a small square with defects can be moved to the
neighborhood of the smallest box that encloses its defects. -/
theorem tqo_two {Lt : ℕ} (hLt : 2 ≤ Lt) (hL3 : 3 * Lt ≤ L) {a : LatticeSite L 2}
    {y : Edge L → F2} (hy : Near Lt a y) (h0 : H y ≠ 0) :
    ∃ g ∈ (LinearMap.range face : Submodule F2 (Edge L → F2)), ∀ e, (y + g) e ≠ 0 →
      site e.2 ∈ boxHull Lt (cube '' {c | H y c ≠ 0}) := by
  classical
  have hL1 : Lt + 1 < L := by omega
  have hL2 : 2 * Lt + 1 < L := by omega
  set D := univ.filter (H y · ≠ 0) with hDdef
  have hD : D.Nonempty := by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 h0
    exact ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩
  have hmemD : ∀ {d}, d ∈ D ↔ H y d ≠ 0 := by simp [hDdef]
  obtain ⟨w0, hw0, hmin0⟩ := D.exists_min_image (fun d => (d.1 - a 0).val) hD
  obtain ⟨w1, hw1, hmin1⟩ := D.exists_min_image (fun d => (d.2 - a 1).val) hD
  have hdn : ∀ d ∈ D, (d.1 - a 0).val ≤ Lt + 1 ∧ (d.2 - a 1).val ≤ Lt + 1 := fun d hd =>
    ⟨defect_near hL1 hy (hmemD.1 hd) 0, defect_near hL1 hy (hmemD.1 hd) 1⟩
  -- distances from the corner
  have hd0 : ∀ d ∈ D, (d.1 - w0.1).val = (d.1 - a 0).val - (w0.1 - a 0).val := fun d hd => by
    rw [show d.1 - w0.1 = (d.1 - a 0) - (w0.1 - a 0) by ring, ZMod.val_sub (hmin0 d hd)]
  have hd1 : ∀ d ∈ D, (d.2 - w1.2).val = (d.2 - a 1).val - (w1.2 - a 1).val := fun d hd => by
    rw [show d.2 - w1.2 = (d.2 - a 1) - (w1.2 - a 1) by ring, ZMod.val_sub (hmin1 d hd)]
  have hloc0 : ∀ k : ℕ, (w0.1 - a 0).val + k < L →
      (w0.1 + k - a 0).val = (w0.1 - a 0).val + k := fun k hk =>
    val_eq_of_eq_add (by
      have := eq_add_val w0.1 (a 0)
      push_cast
      linear_combination this) hk
  have hloc1 : ∀ k : ℕ, (w1.2 - a 1).val + k < L →
      (w1.2 + k - a 1).val = (w1.2 - a 1).val + k := fun k hk =>
    val_eq_of_eq_add (by
      have := eq_add_val w1.2 (a 1)
      push_cast
      linear_combination this) hk
  set m : Vert L := (w0.1, w1.2) with hm
  set y' : Edge L → F2 := ∑ d ∈ D, comb m d with hy'
  have hc : (#D : F2) = 0 := card_defects_eq_zero y
  have hz : (#D • Pi.single m (1 : F2) : Vert L → F2) = 0 := by
    funext v
    rw [Pi.smul_apply, nsmul_eq_mul, hc, zero_mul]
    rfl
  have hHy' : H y' = H y := by
    rw [hy', map_sum]
    simp_rw [H_comb]
    rw [sum_add_distrib, sum_const, hz, zero_add]
    funext v
    simp only [Finset.sum_apply, Pi.single_apply, sum_ite_eq]
    by_cases hv : v ∈ D
    · simp only [hv, ↓reduceIte]
      exact (F2.eq_one_of_ne_zero (hmemD.1 hv)).symm
    · simp only [hv, ↓reduceIte]
      by_contra h
      exact hv (hmemD.2 (Ne.symm h))
  have hsupp : ∀ e, y' e ≠ 0 → ∃ d ∈ D,
      (∃ k < (d.2 - w1.2).val, e = (1, (w0.1, w1.2 + k))) ∨
        (∃ k < (d.1 - w0.1).val, e = (0, (w0.1 + k, d.2))) := by
    intro e he
    rw [hy', Finset.sum_apply] at he
    obtain ⟨d, hd, hne⟩ := exists_ne_zero_of_sum_ne_zero he
    refine ⟨d, hd, ?_⟩
    rw [comb, Pi.add_apply] at hne
    by_cases hv : vpath m (d.2 - m.2).val e = 0
    · rw [hv, zero_add] at hne
      exact Or.inr (hpath_ne hne)
    · exact Or.inl (vpath_ne hv)
  refine ⟨y + y', ?_, fun e he => ?_⟩
  · -- the difference is a cycle away from the column `a 0 - 1` and the row `a 1 - 1`
    have hcyc : H (y + y') = 0 := by rw [map_add, hHy', F2.vec_add_self]
    refine mem_range_face (by omega) hcyc (a 0 - 1) (fun j => ?_) (a 1 - 1) (fun x => ?_)
    · have h1 : y (0, (a 0 - 1, j)) = 0 := by
        by_contra h
        exact not_near_left hL1 (hy _ h 0) rfl
      have h2 : y' (0, (a 0 - 1, j)) = 0 := by
        by_contra h
        obtain ⟨d, hd, ⟨k, hk, he⟩ | ⟨k, hk, he⟩⟩ := hsupp _ h
        · exact absurd (congrArg Prod.fst he) (by simp)
        · have e1 := congrArg (fun e => e.2.1) he
          simp only at e1
          rw [hd0 d hd] at hk
          have hdd := (hdn d hd).1
          refine not_near_left hL1 ⟨(w0.1 - a 0).val + k, by omega, ?_⟩ e1.symm
          have := eq_add_val w0.1 (a 0)
          push_cast
          linear_combination this
      rw [Pi.add_apply, h1, h2, add_zero]
    · have h1 : y (1, (x, a 1 - 1)) = 0 := by
        by_contra h
        exact not_near_left hL1 (hy _ h 1) rfl
      have h2 : y' (1, (x, a 1 - 1)) = 0 := by
        by_contra h
        obtain ⟨d, hd, ⟨k, hk, he⟩ | ⟨k, hk, he⟩⟩ := hsupp _ h
        · have e1 := congrArg (fun e => e.2.2) he
          simp only at e1
          rw [hd1 d hd] at hk
          have hdd := (hdn d hd).2
          refine not_near_left hL1 ⟨(w1.2 - a 1).val + k, by omega, ?_⟩ e1.symm
          have := eq_add_val w1.2 (a 1)
          push_cast
          linear_combination this
        · exact absurd (congrArg Prod.fst he) (by simp)
      rw [Pi.add_apply, h1, h2, add_zero]
  · -- the moved operator lies in every enclosing box
    have he' : y' e ≠ 0 := by
      have : (y + (y + y')) e = y' e := by rw [← add_assoc, F2.vec_add_self, zero_add]
      rwa [this] at he
    intro b ℓ hℓ hbox j
    have hb : ∀ d ∈ D, ∀ i, ∃ n ≤ ℓ i, site d i - 1 = b i + n := by
      intro d hd i
      obtain ⟨n, hn, h⟩ := hbox (cube d) ⟨d, hmemD.1 hd, rfl⟩ i
      refine ⟨n, hn, ?_⟩
      rw [← h]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
    obtain ⟨d, hd, ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩⟩ := hsupp e he'
    · rw [hd1 d hd] at hk
      have hdd := (hdn d hd).2
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact arc hL2 (hℓ 0) (w := site w0 0) (v := site w0 0) (hdn w0 hw0).1 le_rfl le_rfl
          (hb w0 hw0 0) (hb w0 hw0 0)
      · refine arc hL2 (hℓ 1) (w := site w1 1) (v := site d 1) (hdn d hd).2 ?_ ?_
          (hb w1 hw1 1) (hb d hd 1)
        · simp only [site_one]
          rw [hloc1 k (by omega)]
          omega
        · simp only [site_one]
          rw [hloc1 k (by omega)]
          omega
    · rw [hd0 d hd] at hk
      have hdd := (hdn d hd).1
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · refine arc hL2 (hℓ 0) (w := site w0 0) (v := site d 0) (hdn d hd).1 ?_ ?_
          (hb w0 hw0 0) (hb d hd 0)
        · simp only [site_zero]
          rw [hloc0 k (by omega)]
          omega
        · simp only [site_zero]
          rw [hloc0 k (by omega)]
          omega
      · exact arc hL2 (hℓ 1) (w := site w1 1) (v := site d 1) (hdn d hd).2 (hmin1 d hd) le_rfl
          (hb w1 hw1 1) (hb d hd 1)

/-! ### The toric code as a topological code -/

variable (L) in
/-- **The toric code** for `Z` errors as a topological stabilizer code in the sense of Bravyi and
Haah, with topological order at the scale `L / 3`. -/
noncomputable def toricData (hL : 6 ≤ L) : TorusData L 2 (Edge L) (Vert L) where
  H := H
  S := LinearMap.range face
  loc i := site i.2
  pos := cube
  Lt := L / 3
  pos_surjective x := ⟨(x 0 + 1, x 1 + 1), by
    funext j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [cube]⟩
  H_eq_zero s hs := by
    obtain ⟨f, rfl⟩ := hs
    exact H_face f
  isVertex i c h := by
    obtain ⟨d, u⟩ := i
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · rw [H_single_zero, Pi.add_apply] at h
      have hc : c = u ∨ c = (u.1 + 1, u.2) := by
        by_contra hc
        push Not at hc
        exact h (by rw [Pi.single_eq_of_ne hc.1, Pi.single_eq_of_ne hc.2, add_zero])
      intro j
      rcases hc with rfl | rfl <;> rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
    · rw [H_single_one, Pi.add_apply] at h
      have hc : c = u ∨ c = (u.1, u.2 + 1) := by
        by_contra hc
        push Not at hc
        exact h (by rw [Pi.single_eq_of_ne hc.1, Pi.single_eq_of_ne hc.2, add_zero])
      intro j
      rcases hc with rfl | rfl <;> rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
  three_mul_le := Nat.mul_div_le L 3
  tqo_one a y hy h0 := tqo_one (Lt := L / 3) (by omega) (fun e he => hy e he) h0
  tqo_two a y hy h0 := tqo_two (Lt := L / 3) (by omega) (Nat.mul_div_le L 3)
    (fun e he => hy e he) h0

/-- **The decoder of Bravyi and Haah corrects every `Z` error of the toric code on at most
`((L / 3 - 2) / 6) ^ log_6 3` sites**, for `L ≥ 6`. -/
theorem toric_rpow_lt_card_of_fail (hL : 6 ≤ L) {e y : Edge L → F2}
    (h : (torusCode (toricData L hL)).Decodes e y) (hfail : y ∉ LinearMap.range face) :
    ((((L / 3 : ℕ) : ℝ) - 2) / 6) ^ Real.logb 6 3 < #((torusCode (toricData L hL)).sites e) :=
  torus_rpow_lt_card_of_fail (toricData L hL) (by change 2 ≤ L / 3; omega) h hfail

open Classical in
/-- **The threshold theorem for the decoder of Bravyi and Haah on the toric code**, with the
exponent `log_6 3`: under local stochastic noise of rate `p ≤ 1 / 204800` on the sites, the decoder
fails on `Z` errors with probability at most `L ^ 2 (204800 p) ^ (((L / 3 - 2) / 6) ^ log_6 3)`. -/
theorem toric_prob_fail_le (hL : 6 ≤ L) {w : Finset (LatticeSite L 2) → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 < p) (hp : 204800 * p ≤ 1) :
    ∑ Φ with (torusCode (toricData L hL)).Fails Φ, w Φ ≤
      (L : ℝ) ^ 2 * (204800 * p) ^ (((((L / 3 : ℕ) : ℝ) - 2) / 6) ^ Real.logb 6 3) := by
  have hK : (2 : ℝ) ^ (4 * 2 + 5) * 5 ^ 2 = 204800 := by norm_num
  have h1 := torus_prob_fail_le (toricData L hL) (by change 2 ≤ L / 3; omega) h hp0
    (by rw [hK]; exact hp)
  rw [hK] at h1
  exact h1

end Toric

end RGDecoder

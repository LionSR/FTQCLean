/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.ParallelBlocks
import FTQCLean.Stabilizer.CheckCost.LatinSquare.Sharing

/-!
# A short timetable for shared Latin squares

Each of the `z` controls of a check is used on three squares.
Cycle the color order between them so every control is busy
in all three windows. Within one window the checks reserve a
different slot each for the common site of their square. The
other slots are indexed by a second Latin address.

The order between two colors can change from square to square.
This is safe because the contribution to the commutator from
each individual square vanishes.
-/

open Finset PauliReadout

namespace Symp.Checks.Latin.Sharing

variable {b z h : ℕ} [NeZero b] [NeZero z]

/-- A check uses the slot at its own index for the corner. -/
def localTick (j : Row 1 (Fin b)) : Site 1 (Fin b) ⊕ Unit → Fin (b + 1)
  | .inl w => j.2.castSucc.succAbove (label (0, j.1.2 + 1) w)
  | .inr _ => j.2.castSucc

theorem label_eq (w : Site 1 (Fin b)) (j : Row 1 (Fin b))
    (h : Sum.inl w ∈ support (square j)) : label j.1 w = j.2 := (mem w j).mp (by
  simpa only [square, mem_support, sumElim, mk_inl, mk_inr, Sum.elim_inl, x_apply, z_apply] using h)

theorem tick_injective (j : Row 1 (Fin b)) :
    Set.InjOn (localTick j) ↑(support (square j)) := by
  rintro (x | ⟨⟩) hx (y | ⟨⟩) hy he
  · have hn : ∀ a : Fin 3, a ≠ a + 1 := by decide +kernel
    let k : Row 1 (Fin b) := ((0, j.1.2 + 1), label (0, j.1.2 + 1) y)
    exact congrArg Sum.inl ((meet (j := j) (k := k) (hn _)).unique
      ⟨label_eq x j hx, Fin.succAbove_right_injective (p := j.2.castSucc) he⟩
      ⟨label_eq y j hy, rfl⟩)
  · exact (Fin.succAbove_ne _ _ he).elim
  · exact (Fin.ne_succAbove _ _ he).elim
  rfl

theorem tick_data (i : Site 1 (Fin b) ⊕ Unit) {j k : Row 1 (Fin b)}
    (hj : i ∈ support (square j)) (hk : i ∈ support (square k))
    (hc : j.1.2 = k.1.2) (ht : localTick j i = localTick k i) : j = k := by
  have he : j.1 = k.1 := Prod.ext (Subsingleton.elim _ _) hc
  apply Prod.ext he
  rcases i with w | _
  · rw [← label_eq w j hj, ← label_eq w k hk, he]
  exact Fin.castSucc_injective _ ht

variable {l : ℕ} (p : Fin l ↪ Square z)

omit [NeZero z] in
theorem in_square {j : Rows z (Fin b)} {i : Sites l (Fin b)}
    (hi : i ∈ support (checks p j)) :
    key (p i.1) j.1.1.2 = j.2 ∧ i.2 ∈ support (square j.1) := by
  have he : i.2 ∈ support (place square (index (p i.1)) j) := by
    rw [← block_eq]
    rw [mem_support] at hi ⊢
    exact hi
  by_cases h : ∃ k, index (p i.1) k = j
  · obtain ⟨k, rfl⟩ := h
    rw [place_apply] at he
    exact ⟨rfl, he⟩
  simp [place_zero _ _ _ h] at he

/-- A cyclic rotation per slope balances the three windows. -/
def route (j : Rows z (Fin b)) (i : Sites l (Fin b)) :
    Fin z × Fin (3 * (b + 1)) :=
  ((p i.1).1.2, finProdFinEquiv (j.1.1.2 + (p i.1).1.1, localTick j.1 i.2))

omit [NeZero z] in
theorem control (j : Rows z (Fin b)) :
    Set.InjOn (route p j) ↑(support (checks p j)) := by
  intro x hx y hy he
  obtain ⟨ha, hi⟩ := in_square p (j := j) (i := x) hx
  obtain ⟨hb, hk⟩ := in_square p (j := j) (i := y) hy
  obtain ⟨hz, ht⟩ := Prod.mk.inj he
  obtain ⟨hc, hl⟩ := Prod.mk.inj (finProdFinEquiv.injective ht)
  have hs : (p x.1).1 = (p y.1).1 := Prod.ext (add_left_cancel hc) hz
  unfold key at ha hb
  rw [hs] at ha
  exact Prod.ext (p.injective (Prod.ext hs (add_right_cancel (ha.trans hb.symm))))
    (tick_injective _ hi hk hl)

omit [NeZero z] in
theorem data (i : Sites l (Fin b)) (j : Rows z (Fin b)) (hj : i ∈ support (checks p j))
    (k : Rows z (Fin b)) (hk : i ∈ support (checks p k))
    (he : (route p j i).2 = (route p k i).2) : j = k := by
  obtain ⟨ha, hi⟩ := in_square p hj
  obtain ⟨hb, hl⟩ := in_square p hk
  obtain ⟨hc, ht⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
  have hm : j.1.1.2 = k.1.1.2 := add_right_cancel hc
  rw [hm] at ha
  exact Prod.ext (tick_data _ hi hl hm ht) (ha.symm.trans hb)

omit [NeZero z] in
theorem same_color (u : Square z) (i : Site 1 (Fin b) ⊕ Unit)
    (j k : Rows z (Fin b)) (he : j.1.1.2 = k.1.1.2) :
    Corners.cross (place square (index u)) i j k = 0 := by
  by_cases hj : ∃ l, index u l = j
  · by_cases hk : ∃ m, index u m = k
    · obtain ⟨l, rfl⟩ := hj
      obtain ⟨m, rfl⟩ := hk
      change l.1.2 = m.1.2 at he
      simp only [Corners.cross, place_apply]
      rcases i with w | _
      · simp only [square, sumElim, mk_inl, mk_inr, Sum.elim_inl, Latin.checks, x_mk, z_mk, he]
        split_ifs <;> simp [F2.add_self]
      simp [square, sumElim, corner, he, F2.add_self]
    simp [Corners.cross, place_zero _ _ _ hk]
  simp [Corners.cross, place_zero _ _ _ hj]

omit [NeZero z] in
theorem even (j k : Rows z (Fin b)) :
    (∑ i, if (route p j i).2 < (route p k i).2 then
      Corners.cross (checks p) i k j else 0) = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun u _ => ?_
  change (∑ i, if (route p j (u, i)).2 < (route p k (u, i)).2 then
    Corners.cross (place square (index (p u))) i k j else 0) = 0
  rcases lt_trichotomy (j.1.1.2 + (p u).1.1) (k.1.1.2 + (p u).1.1) with ht | ht | ht
  · have hh (i) : (route p j (u, i)).2 < (route p k (u, i)).2 :=
      block_lt ht (localTick _ _) (localTick _ _)
    simp only [hh, ↓reduceIte]
    simpa only [Corners.cross, form_eq_add, dotProduct, ← sum_add_distrib, x_apply, z_apply]
      using place_orthogonal square_commute (index (p u)) k j
  · simp [same_color (p u) _ k j (add_right_cancel ht.symm)]
  refine sum_eq_zero fun i _ => ite_eq_right (not_lt.mpr (le_of_lt ?_))
  exact block_lt ht (localTick _ _) (localTick _ _)

/-- `z` copies per row and just `3(b+1)` interaction layers. -/
def clock (b : ℕ) [NeZero b] (hz : z ≤ 2 ^ h) :
    CheckClock (checks (X := Fin b) p) h (3 * (b + 1)) where
  a _ := z
  positive _ := NeZero.pos z
  capacity _ := hz
  link := route p
  control := control p
  data := data p
  even := even p

theorem copies (hz : z ≤ 2 ^ h) :
    (clock p b hz).copies = 3 * period z * b * (z - 1) := by
  simp only [clock, CheckClock.copies, sum_const, card_univ, smul_eq_mul, Rows, Band,
    Fintype.card_prod, Fintype.card_fin]
  ring

end Symp.Checks.Latin.Sharing

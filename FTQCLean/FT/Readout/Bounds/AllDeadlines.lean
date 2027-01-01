/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.PackedQuote

/-!
# Complete direct readout budgets for every deadline

Only a finite initial interval needs the critical-site test. Once
there is room for a two-tick sign-free ending at the computed row
price, every later deadline has a sign-free solution at its own
minimum row price. Very narrow groups use more comparison rounds
but the work bound then forces a long clock.
-/

open Finset StabCode

namespace PauliReadout

variable {n r w c A G T L m d q : ℕ}

theorem copies_deadline (hl : Nat.clog 2 w < L) (ht : L ≤ T) :
    copiesNeeded w T ≤ copiesNeeded w L := by
  have hw : w ≤ 2 ^ (L - 1) := (Nat.clog_le_iff_le_pow (by decide)).mp (by omega)
  have hw' : w ≤ 2 ^ (T - 1) :=
    hw.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right ht _))
  refine (copies_le_iff hw').mpr ⟨copies_pos _ _, fun j => ?_⟩
  exact ((copies_le_iff hw).mp le_rfl).2 j |>.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right ht _)) _)

/-- The one-round condition, with enough space to handle smaller
widths by using up to `r` rounds instead. -/
def LaterClocks (n r w L : ℕ) : Prop :=
  5 * r ^ 2 ≤ w ∧ Nat.clog 2 w < L ∧ SwitchRoom n r w (copiesNeeded w L) 1 L

instance : Decidable (LaterClocks n r w L) := by unfold LaterClocks; infer_instance

theorem LaterClocks.room (h : LaterClocks n r w L) (ht : L ≤ T) :
    ∃ b, SwitchRoom n r w (copiesNeeded w T) b T := by
  obtain ⟨hs, hl, hu⟩ := h
  let c := copiesNeeded w T
  have hc : 0 < c := copies_pos _ _
  have hw : c ≤ copiesNeeded w L := copies_deadline hl ht
  by_cases hr : r ≤ c
  · have hh := Nat.clog_mono_right 2 hw
    refine ⟨1, hc, by rwa [one_mul], hu.clashes,
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _).trans hu.space, ?_⟩
    have := hu.time
    change r + Nat.clog 2 c + 2 * 1 ≤ T
    omega
  have hc' : c ≤ r := by omega
  have ht' : Nat.clog 2 c ≤ r :=
    Nat.clog_le_of_le_pow (hc'.trans Nat.lt_two_pow_self.le)
  have hT : 4 * r ≤ T := by
    have hw : w ≤ 2 ^ (T - 1) := (Nat.clog_le_iff_le_pow (by decide)).mp (by omega)
    have hh : w ≤ 2 ^ 0 + (T - (0 + 1)) * c := ((copies_le_iff hw).mp le_rfl).2 0
    by_contra! he
    have ha := Nat.mul_le_mul (show T - (0 + 1) ≤ 4 * r by omega) hc'
    nlinarith
  refine ⟨r, hc, Nat.le_mul_of_pos_right r hc, hu.clashes, ?_, ?_⟩
  · have := Nat.mul_le_mul_left (r + 2 * r) hc'
    change (r + 2 * r) * c + 2 * r ^ 2 ≤ w
    nlinarith
  change r + Nat.clog 2 c + 2 * r ≤ T
  omega

/-- One certificate handles an infinite interval of deadlines. -/
theorem LaterClocks.direct (h : LaterClocks n r w L) (hp : PackedWeight n r w) (ht : L ≤ T) :
    Direct n (n - r) (rowPrice r w T).1 (rowPrice r w T).2 T := by
  obtain ⟨b, hb⟩ := h.room ht
  exact packed_direct hp hb (needed_sufficient (h.2.1.trans_le ht))

/-- The `m` fastest clocks are checked one at a time. A single
monotonicity argument takes over at `L+m`. -/
def DeadlineRange (n r w L m : ℕ) : Prop :=
  LaterClocks n r w (L + m) ∧
    ∀ j ∈ range m, EarlyTest n r w (copiesNeeded w (L + j)) (L + j)

instance : Decidable (DeadlineRange n r w L m) := by unfold DeadlineRange; infer_instance

theorem DeadlineRange.direct (h : DeadlineRange n r w L m)
    (hp : PackedWeight n r w) (ht : L ≤ T) :
    Direct n (n - r) (rowPrice r w T).1 (rowPrice r w T).2 T := by
  rcases lt_or_ge T (L + m) with hl | hl
  · have hh := h.2 (T - L) (mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le ht] at hh
    exact hh.direct hp
  exact h.1.direct hp hl

theorem DeadlineRange.prices (h : DeadlineRange n r w L m)
    (hp : PackedWeight n r w) (ht : L ≤ T) :
    leastControls n (n - r) T = (rowPrice r w T).1 ∧
      leastGatesAt n (n - r) T = (rowPrice r w T).2 :=
  packed_minima hp (requires_needed _ _) (h.direct hp ht)

/-- **Every budget and every deadline.** The first feasible
deadline is forced by a heavily loaded site, all other constraints
come from one row. No bound on redundant rows or spare wires. -/
theorem all_deadlines (h : DeadlineRange n r w (q + d) m)
    (hp : PackedWeight n r w) (hd : 2 ≤ d) (hl : 2 ^ r < 3 * n + 1 + r.choose d)
    (hw : (d - 1) * 2 ^ q < w) :
    Direct n (n - r) A G T ↔
      q + d ≤ T ∧ (rowPrice r w T).1 ≤ A ∧ (rowPrice r w T).2 ≤ G :=
  ⟨fun hx => ⟨hx.packed_delay hp hd hl hw, hx.rowPrice_le hp⟩, fun ⟨ht, ha, hg⟩ =>
    (h.direct hp ht).mono le_rfl ha hg le_rfl⟩

/-- In particular, the hardware prices apply at the first
possible deadline with no slack of even a single layer. -/
theorem perfect_deadlines (h : DeadlineRange n r w (q + r) m)
    (hp : PackedWeight n r w) (he : 2 ^ r = 3 * n + 1) (hw : (r - 1) * 2 ^ q < w) :
    Direct n (n - r) A G T ↔
      q + r ≤ T ∧ (rowPrice r w T).1 ≤ A ∧ (rowPrice r w T).2 ≤ G :=
  all_deadlines h hp ((by decide : 2 ≤ 4).trans hp.rank_ge)
    (by rw [Nat.choose_self, he]; omega) hw

end PauliReadout

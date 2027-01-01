/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Pricing

/-!
# A sharp quadratic charge for the imbalance

All three orderings of the peak classes force the same leading
contribution `56t`. Here `t` will be the integer square root of
the payload. The remaining costs are linear in the slack and
the off-peak parity charge.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

/-- The geometry needed for the numerical bound. Write `z` for
a lower bound on each class and `m` for the number of rows. -/
theorem imbalance (hn : 0 < #(oddRows g p)) (hz : 0 < narrow g p) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    let H := ∑ i ∈ E, siteLoad g i
    let z := narrow g p
    (588 * #D + 294 * z ≤ 294 * siteLoad g p + 420 * #S + J ^ 2 + 468 * H) ∨
    (84 * z + 84 * #D ≤ 420 * #S + J ^ 2 + 342 * H) ∨
    (378 * z + 84 * #D ≤ 126 * Fintype.card κ + 168 * #S + J ^ 2 + 216 * H) := by
  dsimp only
  rcases oddRows_eq g p with hh | ⟨u, hu⟩
  · rw [hh.2.2, card_empty] at hn
    omega
  obtain ⟨A, B, C, f, hx⟩ := Frame.of_label g p u
  have hA := f.min_le
  have hB := f.rotate.min_le
  have hC := f.rotate.rotate.min_le
  have heq := hu.trans hx
  obtain ⟨nb, na⟩ := f.imbalance heq (by omega) (by omega)
  rcases lt_or_gt_of_ne nb with hb | hb <;> rcases lt_or_gt_of_ne na with ha | ha
  · have hh := h.price_largest f heq ha hb
    exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (h.price_middle f.rotate hb ha))
  · exact Or.inr (Or.inr (h.price_middle f.rotate.rotate.swap ha hb))
  have hh := h.price_matching f heq ha hb
  rw [f.load]
  exact Or.inl (by omega)

end SitePartition

/-- Collect the linear resource estimates separately from the
nonlinear part. `d` measures the slack, `u` counts the sites
lost to degeneracies, and `l` is the full load at the peak. -/
structure ImbalanceData (t d L z B J l m r D S H u : ℕ) : Prop where
  slack : 90 ≤ d
  high : 11 * d ≤ t
  peak : 60 * t ≤ 20 * L + B + 780
  classes : 12 * t ≤ 3 * L + 3 * z + B + 432
  full : L ≤ l
  rows : m ≤ r
  rank : l ≤ m
  charge : 6 * r + 4 * L + 5 * l + z + J + 702 ≤ 46 * t + 2 * d
  net : 2 * B ≤ J
  lost : u + 2 * l ≤ 2 * m
  doubles : 6 * r + 3 * l + 3 * B + 351 ≤ 23 * t + d + 3 * D + 3 * u
  stars : 3 * S + 6 * r + 3 * L + 6 * l + 6 * B + 702 ≤ 46 * t + 2 * d
  others : H ≤ 4 * B + 3 * u

namespace ImbalanceData

variable {t d L z B J l m r x y H u : ℕ}
  (w : ImbalanceData t d L z B J l m r x y H u)
include w

theorem separated : 2 * y + H < 2 * x := by
  obtain ⟨hd, ht, hp, hc, hl, hm, hr, hj, hb, hu, hx, hy, hh⟩ := w
  omega

theorem price
    (h : (588 * x + 294 * z ≤ 294 * l + 420 * y + J ^ 2 + 468 * H) ∨
      (84 * z + 84 * x ≤ 420 * y + J ^ 2 + 342 * H) ∨
      (378 * z + 84 * x ≤ 126 * m + 168 * y + J ^ 2 + 216 * H)) :
    56 * t ≤ J ^ 2 + 1200 * d + 220 * J := by
  obtain ⟨hd, ht, hp, hc, hl, hm, hr, hj, hb, hu, hx, hy, hh⟩ := w
  rcases h with h | h | h <;>
    linarith only [hd, ht, hp, hc, hl, hm, hr, hj, hb, hu, hx, hy, hh, h, Nat.zero_le B]

end ImbalanceData

end Symp.Checks.Corners

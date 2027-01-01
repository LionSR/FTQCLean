/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.AllDeadlines

/-!
# The first possible clock at saturation

For the longest block of rank `r`, set `d = 2⌊r/2⌋`. A data site
needs `d` checks, each of which must spend the first
`r-2-⌈log₂ d⌉` layers on tree growth alone. The integer formula
below also bounds the number of doublings at every later clock.
-/

open StabCode

namespace PauliReadout

variable {n r w T A G : ℕ}

def growth (r : ℕ) := r - 2 - Nat.clog 2 (packedDegree r)

def firstClock (r : ℕ) := growth r + packedDegree r

theorem near_weight (hp : PackedWeight n r w) :
    w ≤ 2 ^ (r - 2) ∧ 2 ^ (r - 2) ≤ w + 2 := by
  have := hp.rank_ge
  have he : 2 ^ r = 2 ^ (r - 2) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ r), pow_add]
    rfl
  have := hp.size
  have := hp.weight
  omega

theorem degree_bounds (r : ℕ) : packedDegree r ≤ r ∧ r ≤ packedDegree r + 1 := by
  unfold packedDegree
  omega

private theorem rank_log (hr : 8 ≤ r) : r ≤ 2 ^ (r - 4) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [show r + 1 - 4 = (r - 4) + 1 by omega, pow_succ]
    omega

theorem growth_ge (hr : 8 ≤ r) : 2 ≤ growth r := by
  have := Nat.clog_le_of_le_pow ((degree_bounds r).1.trans (rank_log hr))
  unfold growth
  omega

/-- A power of two brackets the critical ratio with an entire
unit of slack on the right. The evenness of `packedDegree`
matters precisely at the lower end of a dyadic interval. -/
theorem growth_bounds (hp : PackedWeight n r w) (hr : 8 ≤ r) :
    (packedDegree r - 1) * 2 ^ growth r < w ∧
    w ≤ (packedDegree r - 2) * 2 ^ (growth r + 1) := by
  let d := packedDegree r
  let p := Nat.clog 2 d
  let q := growth r
  have hd : 4 ≤ d := by have := degree_bounds r; unfold d; omega
  have hp₂ : 2 ≤ p := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show 2 ^ 1 < d from by omega)
  have hq : 2 ≤ q := growth_ge hr
  have he : p + q = r - 2 := by
    change 2 ≤ r - 2 - p at hq
    change p + (r - 2 - p) = r - 2
    omega
  obtain ⟨hw, hw'⟩ := near_weight hp
  rw [← he, pow_add] at hw hw'
  have h₁ : d ≤ 2 ^ p := Nat.le_pow_clog (by decide) _
  have h₂ : 2 ^ (p - 1) ≤ d - 2 := by
    have hh : 2 ^ (p - 1) < d := Nat.pow_lt_of_lt_clog (show p - 1 < p by omega)
    rw [show p - 1 = p - 2 + 1 by omega, pow_succ] at hh ⊢
    unfold d packedDegree at hh ⊢
    omega
  change (d - 1) * 2 ^ q < w ∧ w ≤ (d - 2) * 2 ^ (q + 1)
  constructor
  · have hl : 4 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
    have ht := Nat.mul_le_mul_right (2 ^ q) h₁
    have hw₀ : 0 < w := by have := hp.length; have := hp.weight; omega
    rw [Nat.sub_mul, one_mul]
    omega
  refine hw.trans (le_trans ?_ (Nat.mul_le_mul_right _ h₂))
  rw [← pow_add, ← pow_add, show p - 1 + (q + 1) = p + q by omega]

theorem packed_layer (hp : PackedWeight n r w) (hr : 8 ≤ r) :
    2 ^ r < 3 * n + 1 + r.choose (packedDegree r) := by
  unfold packedDegree
  rcases hp.size with he | he
  · have := hp.full_rank he
    rw [show 2 * (r / 2) = r by omega, Nat.choose_self, he]
    omega
  have := hp.seven_rank he
  rw [show 2 * (r / 2) = r - 1 by omega]
  exact seven_layer he hr

/-- Unlimited controls do not permit an earlier deadline. -/
theorem Direct.firstClock_le (hx : Direct n (n - r) A G T) (hp : PackedWeight n r w)
    (hr : 8 ≤ r) : firstClock r ≤ T :=
  hx.packed_delay hp (by have := degree_bounds r; omega) (packed_layer hp hr)
    (growth_bounds hp hr).1

/-- At all later deadlines a minimum-width tree needs at most
one more layer than the mandatory delay. -/
theorem growth_suffices (hp : PackedWeight n r w) (hr : 8 ≤ r) (ht : firstClock r ≤ T) :
    Nat.clog 2 w < T ∧ Nat.clog 2 (copiesNeeded w T) ≤ growth r + 1 := by
  have hd := degree_bounds r
  let D := packedDegree r - 1
  have hD : 0 < D := by unfold D; omega
  have he : D + (growth r + 1) = firstClock r := by unfold D firstClock; omega
  have hw : w ≤ D * 2 ^ (growth r + 1) := ((growth_bounds hp hr).2.trans
    (Nat.mul_le_mul_right _ (by unfold D; omega)))
  have hh := possible_weight hD hw
  have hl := (copies_exact hD hw).1
  rw [he] at hh hl
  have hc := Nat.clog_le_of_le_pow hh
  have hT : Nat.clog 2 w < firstClock r := by unfold firstClock at hc ⊢; omega
  exact ⟨hT.trans_le ht, Nat.clog_le_of_le_pow ((copies_deadline hT ht).trans hl)⟩

/-- Finite certificate version of the complete formula. -/
theorem deadlines_of_range {m : ℕ} (hp : PackedWeight n r w) (hr : 8 ≤ r)
    (hc : DeadlineRange n r w (firstClock r) m) :
    Direct n (n - r) A G T ↔
      firstClock r ≤ T ∧ (rowPrice r w T).1 ≤ A ∧ (rowPrice r w T).2 ≤ G :=
  all_deadlines hc hp (by have := degree_bounds r; omega) (packed_layer hp hr)
    (growth_bounds hp hr).1

end PauliReadout

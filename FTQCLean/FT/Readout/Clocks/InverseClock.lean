/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.ExactClocks

/-!
# From two hardware budgets to the fastest readout

No search over clocks, codes or widths. Divide each budget
among the independent rows, remove unavoidable interactions,
and invert a single affine capacity. The final maximum restores
the absolute site bound.
-/

open StabCode

namespace PauliReadout

variable {n r w T A G b : ℕ}

/-- Exact clock at an allocation of `b` controls per independent
row. Width beyond the last useful power of two can be ignored. -/
def layersAt (r w b : ℕ) : ℕ :=
  let a := min b (2 ^ (growth r + 1))
  let j := Nat.clog 2 a
  max (firstClock r) (j + 1 + (w - 2 ^ j) ⌈/⌉ a)

/-- Control groups purchasable after charging every data gate. -/
def affordable (r w A G : ℕ) := min (A / r) (G / r - w + 1)

/-- No readout exists if either price cannot even buy one seed
per row and all unavoidable data interactions. -/
def fastestWith (r w A G : ℕ) : Option ℕ :=
  if r ≤ A ∧ r * w ≤ G then some (layersAt r w (affordable r w A G)) else none

theorem layersAt_iff (hp : PackedWeight n r w) (hr : 8 ≤ r) (hb : 0 < b) :
    layersAt r w b ≤ T ↔ firstClock r ≤ T ∧ copiesNeeded w T ≤ b := by
  let a := min b (2 ^ (growth r + 1))
  let j := Nat.clog 2 a
  change max (firstClock r) (j + 1 + (w - 2 ^ j) ⌈/⌉ a) ≤ T ↔ _
  rw [max_le_iff]
  refine and_congr_right fun ht => ?_
  obtain ⟨hw, hc⟩ := growth_suffices hp hr ht
  have ha : 0 < a := lt_min hb (by positivity)
  have hj : j < T := by
    have hl : j ≤ growth r + 1 := Nat.clog_le_of_le_pow (min_le_right b _)
    have := degree_bounds r
    unfold firstClock at ht
    omega
  have hu : copiesNeeded w T ≤ 2 ^ (growth r + 1) :=
    (Nat.clog_le_iff_le_pow (by decide)).mp hc
  have h₁ : j + 1 + (w - 2 ^ j) ⌈/⌉ a ≤ T ↔ w ≤ throughput a T := by
    change _ ↔ w ≤ 2 ^ j + (T - (j + 1)) * a
    rw [← Nat.sub_le_iff_le_add', mul_comm _ a, ← ceilDiv_le_iff_le_mul ha]
    omega
  rw [h₁]
  constructor
  · intro hh
    have hpw : w ≤ 2 ^ (T - 1) := Nat.le_trans (Nat.le_pow_clog (by decide) w)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have he : copiesNeeded w T ≤ a := (copies_le_iff hpw).mpr
      ⟨ha, fun q => hh.trans (throughput_le_cut ha hj q)⟩
    exact he.trans (min_le_left _ _)
  intro h
  exact (needed_sufficient hw).trans (throughput_mono (copies_pos _ _)
    (show copiesNeeded w T ≤ a from le_min h hu) (by
      have := degree_bounds r
      unfold firstClock at ht
      omega))

private theorem purchase_iff (hr : 0 < r) (w T A G : ℕ) :
    (rowPrice r w T).1 ≤ A ∧ (rowPrice r w T).2 ≤ G ↔
      r ≤ A ∧ r * w ≤ G ∧ copiesNeeded w T ≤ affordable r w A G := by
  let c := copiesNeeded w T
  change r * c ≤ A ∧ r * (w + (c - 1)) ≤ G ↔
    r ≤ A ∧ r * w ≤ G ∧ c ≤ min (A / r) (G / r - w + 1)
  have ha : r ≤ A ↔ 1 ≤ A / r := by rw [Nat.le_div_iff_mul_le hr, one_mul]
  have hc : 0 < c := copies_pos _ _
  rw [mul_comm r c, mul_comm r (w + _), mul_comm r w, ← Nat.le_div_iff_mul_le hr,
    ← Nat.le_div_iff_mul_le hr, ← Nat.le_div_iff_mul_le hr, ha, le_min_iff]
  omega

/-- **Exact time at any two hardware budgets**, including
a proof of impossibility when the result is `none`. -/
theorem fastestWith_spec (hp : PackedWeight n r w) (hr : 16 ≤ r) :
    Direct n (n - r) A G T ↔ ∃ L, fastestWith r w A G = some L ∧ L ≤ T := by
  rw [exact_budgets hp hr, purchase_iff (by omega)]
  unfold fastestWith
  split
  · rename_i hh
    have hb : 0 < affordable r w A G :=
      lt_min (Nat.div_pos hh.1 (by omega)) (Nat.succ_pos _)
    simp only [Option.some.injEq, exists_eq_left', layersAt_iff hp (by omega) hb]
    tauto
  simp only [reduceCtorEq, false_and, exists_false]
  tauto

/-- **Exact depth at any feasible width**, including widths
which are not multiples of the rank. -/
theorem leastDepth_eq_layersAt (hp : PackedWeight n r w) (hr : 16 ≤ r) (ha : r ≤ A) :
    leastDepth n (n - r) A = layersAt r w (A / r) := by
  have hc : 0 < A / r := Nat.div_pos ha (by omega)
  obtain ⟨ht, hw⟩ := (layersAt_iff hp (by omega) hc).mp le_rfl
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm] at hw
  have hu := (exact_clock hp hr ht).mono le_rfl hw le_rfl le_rfl
  obtain ⟨⟨_, hg⟩, h⟩ := leastDepth_spec hu
  obtain ⟨hl, ha', _⟩ := (exact_budgets hp hr).mp hg
  exact h.antisymm ((layersAt_iff hp (by omega) hc).mpr
    ⟨hl, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact ha')⟩)

end PauliReadout

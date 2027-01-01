/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Cubic
import FTQCLean.Stabilizer.CheckCost.TotalGates.WholePrice

/-!
# Readout at the transition to whole layers

For `g³/k → z` finite, both optimal caps lie between explicit
ceilings. When `z=0`, their common interval has length at most
one, including for competing relaxed circuits of any length.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic

/-- One simultaneous upper bound and a lower bound on every single
resource. The function `G` specifies the gate budget at each length. -/
structure Bracket (k : ℕ) (G : ℕ → ℕ) (l u : ℕ) : Prop where
  upper : Direct (k + u) k u (G (k + u)) u
  lower : ∀ {n A T}, Relaxed n k A (G n) T → l ≤ min T (min A (n - k))

/-- At a fixed premium each additional site earns one gate. -/
def Premium (g : ℕ → ℝ) (k l u : ℕ) :=
  Bracket k (fun n => n + 2 * k + premiumBudget g k) l u

/-- At a fixed total the budget is independent of the length. -/
def Total (g : ℕ → ℝ) (k l u : ℕ) :=
  Bracket k (fun _ => totalBudget g k) l u

/-- The rounded prediction works for both gate allowances. -/
def Match (g : ℕ → ℝ) (k : ℕ) :=
  let s := roundedCap g 0 k
  Premium g k s s ∧ Total g k s s

variable {g : ℕ → ℝ} {k l u w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}

theorem Premium.prices (hp : Premium g k l u) (r : ResourceCost R w) :
    resourceAtPremium k (premiumBudget g k) R ∈ Set.Icc (w * l) (w * u) := by
  unfold Premium at hp
  exact ⟨r.floor (iff_spare.mp hp.upper.work_bound).1 hp.lower, r.upper hp.upper⟩

theorem Total.prices (ht : Total g k l u) (r : ResourceCost R w) :
    resourceAtGates k (totalBudget g k) R ∈ Set.Icc (w * l) (w * u) := by
  unfold Total at ht
  exact r.total_interval ht.upper ht.lower

/-- One plan, charged at the smaller of the two gate allowances. -/
theorem Match.direct (hm : Match g k) :
    let s := roundedCap g 0 k
    Direct (k + s) k s (min (k + s + 2 * k + premiumBudget g k) (totalBudget g k)) s := by
  intro s
  obtain ⟨hp, ht⟩ := hm
  unfold Premium at hp
  unfold Total at ht
  rcases le_total (k + s + 2 * k + premiumBudget g k) (totalBudget g k) with h | h
  · rw [min_eq_left h]
    exact hp.upper
  rw [min_eq_right h]
  exact ht.upper

theorem Match.optimal (hm : Match g k) (r : ResourceCost R w) :
    resourceAtPremium k (premiumBudget g k) R = w * roundedCap g 0 k ∧
    resourceAtGates k (totalBudget g k) R = w * roundedCap g 0 k := by
  obtain ⟨hp, ht⟩ := hm
  exact ⟨(hp.prices r).2.antisymm (hp.prices r).1, (ht.prices r).2.antisymm (ht.prices r).1⟩

variable {z x a : ℝ} (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))

include h hz

private theorem upper (hx : 42 * x < 9 * (51 / 7 + a) / 7 * z) :
    ∀ᶠ k in atTop, UpperTest g k (cut g x 0 k) a ∧
      3 * k.sqrt + 1 - cut g x 0 k = roundedCap g x k := by
  have he : Tendsto (fun k => -overhead k (cut g x 0 k) * g k / √(k : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_zero, neg_mul, neg_div] using (overhead_small h hz x 0).neg
  filter_upwards [fits h hz x he hx, room h x 0, cut_pos h x 0, cut_eq h x 0] with k hp hk hr hc
  exact ⟨⟨hr, hk, hp⟩, by omega⟩

private theorem lower (hx : 9 * (9 + a) / 7 * z < 42 * x) :
    ∀ᶠ k in atTop, LowerTest g k (cut g x 1 k) a ∧
      roundedCap g x k ≤ 3 * k.sqrt + 1 - cut g x 1 k + 1 := by
  filter_upwards [excludes h hz x (overhead_small h hz x 1) hx, room h x 1, cut_eq h x 1,
    h.unbounded.eventually (eventually_gt_atTop 0)] with k hp hk hc hg
  exact ⟨⟨hg, hk, hp⟩, by omega⟩

theorem premium_bracket {a b : ℝ} (ha : a < 153 / 686 * z) (hb : 27 / 98 * z < b) :
    ∀ᶠ k in atTop, Premium g k (roundedCap g b k) (roundedCap g a k) := by
  filter_upwards [upper h hz (a := 0) (x := a) (by linarith),
    lower h hz (a := 0) (x := b) (by linarith)] with k hu hl
  refine ⟨?_, fun hd => hl.2.trans (hl.1.premium hd)⟩
  rw [← hu.2]
  exact hu.1.premium

theorem total_bracket {a b : ℝ} (ha : a < 108 / 343 * z) (hb : 18 / 49 * z < b) :
    ∀ᶠ k in atTop, Total g k (roundedCap g b k) (roundedCap g a k) := by
  filter_upwards [upper h hz (a := 3) (x := a) (by linarith),
    lower h hz (a := 3) (x := b) (by linarith)] with k hu hl
  refine ⟨?_, fun hd => hl.2.trans (hl.1.total hd)⟩
  rw [← hu.2]
  exact hu.1.total

omit hz in
theorem common (hzero : Tendsto (second g) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, Premium g k (roundedCap g ε k) (roundedCap g (-ε) k) ∧
      Total g k (roundedCap g ε k) (roundedCap g (-ε) k) :=
  (premium_bracket h hzero (by linarith) (by linarith)).and
    (total_bracket h hzero (by linarith) (by linarith))

omit h hz in
theorem rounded_anti (g : ℕ → ℝ) (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    roundedCap g b k ≤ roundedCap g a k :=
  Nat.ceil_le_ceil (sub_le_sub_left hab _)

omit h hz in
theorem rounded_gap (g : ℕ → ℝ) (k : ℕ) {a b : ℝ} {d : ℕ} (hab : b ≤ a + d) :
    roundedCap g a k ≤ roundedCap g b k + d := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add]
  linarith only [show center g k - b ≤ (roundedCap g b k : ℝ) from Nat.le_ceil _, hab]

omit hz in
/-- At most two adjacent integers suffice for all resources
and both budgets, for every sufficiently large payload. -/
theorem adjacent (hzero : Tendsto (second g) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∃ l u, u ≤ l + 1 ∧ l ≤ roundedCap g 0 k ∧ roundedCap g 0 k ≤ u ∧
      Premium g k l u ∧ Total g k l u := by
  filter_upwards [common h hzero (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
  exact ⟨_, _, rounded_gap g k (by norm_num), rounded_anti g k (by norm_num),
    rounded_anti g k (by norm_num), hk⟩

end PauliReadout.Whole

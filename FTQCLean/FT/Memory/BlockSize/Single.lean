/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Aligned

/-!
# Exact high-rate block sizes by one packing test

The test excludes every shorter block, including those with fewer
logical qubits and a different check count. A matching construction
need only correct all single errors. This complements `exact_single`,
which fixes the payload instead of the rate.
-/

open Finset IsLocalStochastic.Count

namespace StabCode.Memory

variable {a n r m : ℕ} {p ε : ℝ} {J B : Type*} [Fintype J] [DecidableEq J]
  [DecidableEq B] {block : J → B}

private theorem packing_mono {s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r)
    (hv : 1 + 3 * (s * a) ≤ 2 ^ s) : 1 + 3 * (r * a) ≤ 2 ^ r := by
  induction r,hsr using Nat.le_induction with
  | base => exact hv
  | succ r hr ih =>
    have h : a ≤ r * a := le_mul_of_one_le_left (Nat.zero_le _) (hs.trans hr)
    rw [pow_succ]
    nlinarith

/-- Exclude all ranks below `r+1` by checking only rank `r`. -/
theorem AtDensity.packing [Nonempty J] (h : AtDensity n a block p ε)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2) (hact : 2 * ε < Fintype.card J * p)
    (hv : 2 ^ r < 1 + 3 * (r * a)) : (r + 1) * a ≤ n := by
  obtain ⟨S,M,hM,hk,ha,hr⟩ := h
  obtain ⟨h₁,_,h₂⟩ := hr.redundancy hM.isGeneratedBy hk hp hp' he
    (t := 1) (by rwa [pow_one])
  have hn : 1 + 3 * n ≤ 2 ^ S.rank := by
    simpa [QCode.volume,sum_range_succ] using h₂
  suffices r < S.rank from (Nat.mul_le_mul_right _ this).trans ha
  by_contra! h
  exact hv.not_ge (packing_mono (by omega) h ((by omega : 1 + 3 * (S.rank * a) ≤
    1 + 3 * n).trans hn))

/-- A density optimum certified with any suitable distance-three code. -/
theorem exact_density_of_code [Nonempty J] (block : J → B) (ha : 1 < a)
    (hn : n = (r + 1) * a) (hv : 2 ^ r < 1 + 3 * (r * a))
    (hc : ∃ S : StabCode (Fin n), S.rank ≤ r + 1 ∧ S.DistGE 3)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2) (hact : 2 * ε < Fintype.card J * p)
    (hu : Fintype.card J * (n.choose 2 * p ^ 2) ≤ ε) :
    AtDensity n a block p ε ∧ minimumBlock a block p ε = n := by
  have hs : r + 1 < n := hn ▸ lt_mul_of_one_lt_right (Nat.succ_pos _) ha
  have h : AtDensity n a block p ε := by
    have hf := stores_of_checks (block := block) (k := n - (r + 1)) (s := 1)
      hc (by omega) (by omega) hp hp'
      ((mul_le_mul_of_nonneg_left (sharp_le_choose (by omega) hp hp') (Nat.cast_nonneg _)).trans hu)
    exact hf.atDensity (by omega) (by rw [Nat.sub_sub_self hs.le,← hn])
  obtain ⟨hl,hh⟩ := minimumBlock_spec h
  exact ⟨h,hh.antisymm (hn.le.trans (hl.packing hp hp' he hact hv))⟩

/-- In the dyadic address range a grid of eight-site cells supplies
the matching code. -/
theorem exact_density_single [Nonempty J] (block : J → B) (ha : 1 < a)
    (hm : 3 ≤ m) (hn : n = (m + 2) * a) (hc : n ≤ 2 ^ m) (hd : 8 ∣ n)
    (hv : 2 ^ (m + 1) < 1 + 3 * ((m + 1) * a))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2) (hact : 2 * ε < Fintype.card J * p)
    (hu : Fintype.card J * (n.choose 2 * p ^ 2) ≤ ε) :
    AtDensity n a block p ε ∧ minimumBlock a block p ε = n :=
  exact_density_of_code block ha hn hv (single_grid hm hc hd) hp hp' he hact hu

end StabCode.Memory

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.PivotPacking
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerPacking

/-!
# A uniform one-bit bound for degeneracy in the pair layer

New estimates for arbitrary graphs of additional correctable
pairs, with no maximum-degree restriction. The price of every
Pauli label holds up to one bit and an additive 84 *addresses*.
The proof separates the rank of short checks from the full rank.
-/

open Finset Symp QCode

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {n b k a W : ℕ}

theorem LayerBudget.pivot (h : S.LayerBudget 1 b)
    (hn : 4 * (k + 1) + 10 ≤ Fintype.card ι) :
    1 + 3 * Fintype.card ι + 9 * b ≤
        2 ^ S.rank + k * (2 * (1 + 3 * (Fintype.card ι - 1))) ∨
      2 ^ (k + 1) * (1 + 3 * (Fintype.card ι - 4 * (k + 1))) ≤ 2 ^ S.rank := by
  obtain ⟨A, ha, hb, hg⟩ := h
  let H := (univ : Finset ι).supportBall 1
  have hh : S.CorrectsFamily H :=
    fun U hu V hv => hg U (mem_union_left _ hu) V (mem_union_left _ hv)
  have hd : IncidenceLE H 3 := by simpa [H, volume] using incidence_ball (univ : Finset ι) 0
  have he (m) : volume 1 m = 1 + 3 * m := by simp [volume, sum_range_succ]
  have hi : H ∪ A ⊆ (univ : Finset ι).supportBall 2 := by
    rw [supportBall_step _ 1]
    exact union_subset_union Subset.rfl ha
  have hl : labelCount H = 1 + 3 * Fintype.card ι := by
    rw [labelCount_ball, card_univ, he]
  have hx := hg.separates.pivot_alternative (k := k) hh.separates
    (fun _ hu => (mem_supportBall.mp (hi hu)).2) (fun _ hu => (mem_supportBall.mp hu).2)
    hd (by omega)
  rw [labelCount_add ha, show labelCount (univ.supportBall 1 : Finset (Finset ι)) = _ from hl,
    he] at hx
  rcases hx with hx | hx
  · left
    apply le_trans _ hx
    omega
  right
  apply le_trans _ hx
  apply Nat.mul_le_mul_left
  omega

/-- The same arithmetic serves a risk budget that allows up to
`a` single faults to be sacrificed. -/
theorem price_of_pivots (hn : 128 ≤ n) (ha : 8 * a ≤ n) (hb : b ≤ 28 * n)
    (h : ∀ k : ℕ, k ≤ 5 →
      1 + 3 * n + 9 * b ≤ W + k * (2 * (1 + 3 * (n - 1))) ∨
      2 ^ (k + 1) * (1 + 3 * (n - a - 4 * (k + 1))) ≤ W) :
    1 + 3 * n + 9 * b ≤ 2 * W + 12 * a + 84 := by
  by_contra! hV
  have h₁ := (h 0 (by decide)).resolve_left (by omega)
  have h₂ := (h 1 (by decide)).resolve_left (by omega)
  have h₃ := (h 2 (by decide)).resolve_left (by omega)
  have h₄ := (h 3 (by decide)).resolve_left (by omega)
  have h₅ := (h 4 (by decide)).resolve_left (by omega)
  have h₆ := (h 5 (by decide)).resolve_left (by omega)
  omega

/-- All Pauli labels up to a factor of two and an additive
constant in volume, independent of the graph and the rank. -/
theorem LayerBudget.one_bit (h : S.LayerBudget 1 b) (hn : 128 ≤ Fintype.card ι) :
    1 + 3 * Fintype.card ι + 9 * b ≤ 2 * 2 ^ S.rank + 84 := by
  rcases le_total (28 * Fintype.card ι) b with hb | hb
  · have := h.pair_volume hb
    omega
  simpa using price_of_pivots hn (a := 0) (W := 2 ^ S.rank) (by omega) hb
    (fun k hk => h.pivot (by omega))

theorem layerRank_one_bit (hn : 128 ≤ n) (hb : b ≤ n.choose 2) :
    1 + 3 * n + 9 * b ≤ 2 * 2 ^ layerRank n 1 b + 84 := by
  obtain ⟨S, hr, h⟩ := layerRank_attained (t := 1) hb
  simpa [hr] using h.one_bit (by simpa)

end StabCode

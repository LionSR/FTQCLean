/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.PivotTail
import FTQCLean.Stabilizer.CheckCost.Redundancy.PackedWeight
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckRealization

/-!
# Simultaneous row and site economy with seven spare syndromes

In the odd-rank family the full-load site forced by the perfect
syndrome table can be avoided. Both costs hold for one and the
same independent generating family, with a further bound on the
number of sites attaining the maximum.
-/

open Finset Symp.Checks Symp.Checks.Pivot

namespace StabCode.PackedWeight

variable {n r w : ℕ}

theorem seven_rank (h : PackedWeight n r w) (he : 2 ^ r = 3 * n + 8) :
    r = 2 * ((r - 5) / 2) + 5 := by
  have hr := h.rank_ge
  have ho : r ≠ 2 * (r / 2) := by
    intro ha
    have ht : 2 ^ r = 4 ^ (r / 2) := by
      exact (congrArg (fun j => (2 : ℕ) ^ j) ha).trans (pow_mul _ _ _)
    have := Pivot.count (r / 2)
    omega
  omega

/-- Upper bound on the size of the maximum-load layer in our
odd-rank construction. -/
def peakCount (r : ℕ) :=
  let s := (r - 5) / 2
  3 ^ s + 6 * (2 ^ (s + 1) - 1)

/-- **Seven-hole peak construction.** The rows all realize
the weight floor. No site sees more than `r-1` of them. -/
theorem seven_basis (h : PackedWeight n r w) (he : 2 ^ r = 3 * n + 8) :
    ∃ (S : StabCode (Fin n)) (M : Fin r → Pauli (Fin n)), S.IsBasis M ∧ S.DistGE 3 ∧
      n - r ≤ S.numLogical ∧ (∀ j, (M j).weight = w) ∧
      (∀ i, #(univ.filter fun j => i ∈ (M j).support) ≤ r - 1) ∧
      #{i | r - 1 ≤ #(univ.filter fun j => i ∈ (M j).support)} ≤ peakCount r := by
  let s := (r - 5) / 2
  have hr : r = 2 * s + 5 := h.seven_rank he
  have hv : 2 ^ r = 4 ^ (s + 1) * 8 := by
    rw [show r = 2 * (s + 1) + 3 from by omega, pow_add, pow_mul]
    rfl
  have hx := Pivot.count (s + 1)
  have hl : Fintype.card (Index (s + 1)) = r := by
    simp only [Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hn : Fintype.card (Site (s + 1)) = n := by
    rw [Fintype.card_prod, Fintype.card_fin]
    omega
  let e := Fintype.equivFinOfCardEq hn
  let f := Fintype.equivFinOfCardEq hl
  obtain ⟨S, M, hm, hd, _, hw, hi⟩ := (separate _).numbered orthogonal e f.symm
  have hk : n - r ≤ S.numLogical := by
    have hh := hm.rank_le_card
    have hu := S.rank_add_numLogical
    rw [Fintype.card_fin] at hh hu
    omega
  refine ⟨S, M, hm.isBasis_of_card_eq (by rw [Fintype.card_fin, h.rank_eq hd hk]), hd,
    hk, fun j => ?_, fun i => ?_, ?_⟩
  · rw [hw, row_weight]
    have := h.weight
    omega
  · have hh := peak (e.symm i)
    rw [hi, ← hl]
    exact Nat.le_sub_one_of_lt hh
  refine le_trans (le_of_eq (card_equiv e.symm ?_)) (Pivot.tail s)
  intro i
  simp only [mem_filter, mem_univ, hi, hl, siteLoad]

end StabCode.PackedWeight

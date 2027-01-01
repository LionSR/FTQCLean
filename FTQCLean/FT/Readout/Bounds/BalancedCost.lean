/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.PipelineCost
import FTQCLean.FT.Readout.Clocks.LateSigns
import FTQCLean.FT.Readout.Overlap

/-!
# Nearly optimal control budgets at every deadline

Suppose the optimal incidence lower bound is `W` on `r` rows, and
one can cap each row at `w = ⌈W/r⌉` with low site degrees. Then
the same presentation, on a suitable clock, comes within `r-1`
controls of the optimum over all such codes. Phase correction
costs at most one additional layer for wide groups.
-/

open Finset Matrix AncillaMeas

namespace PauliReadout

/-- The total loss from using the same port allocation on each row
is strictly less than one control per row. -/
theorem copies_gap {W w r T A : ℕ} (hw : w ≤ 2 ^ (T - 1)) (ha : r ≤ A)
    (hclose : r * (w - 1) < W)
    (hwork : ∀ q, W ≤ r * 2 ^ q + (T - (q + 1)) * A) :
    r * copiesNeeded w T < A + r := by
  have hr : 0 < r := by
    by_contra! he
    have hu := hwork T
    simp [Nat.eq_zero_of_le_zero he] at hu
    omega
  let c := copiesNeeded w T
  have hc : 0 < c := copies_pos w T
  by_contra! h
  change A + r ≤ r * c at h
  have hi : A ≤ r * (c - 1) := by
    rw [Nat.mul_sub, mul_one]
    omega
  have h₁ : 0 < c - 1 := Nat.pos_of_mul_pos_left (hr.trans_le (ha.trans hi))
  have h₂ : c ≤ c - 1 := by
    refine (copies_le_iff hw).mpr ⟨h₁, fun q => ?_⟩
    have he : r * (w - 1) < r * (2 ^ q + (T - (q + 1)) * (c - 1)) := by
      rw [mul_add, mul_left_comm r _ (c - 1)]
      exact hclose.trans_le ((hwork q).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _))
    have := Nat.lt_of_mul_lt_mul_left he
    omega
  omega

/-- The complete measurement can use the optimal time-dependent
allocation, with all CZ corrections after the last data interaction.
One extra tick suffices if every group has `r - 1` copies. -/
theorem single_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r D h : ℕ} {M : Fin r → Pauli ι}
    (hd : 0 < D) (hw : ∀ j, (M j).weight ≤ D * 2 ^ h) (hi : ∀ i, #(rows M i) ≤ D)
    (hp : ∀ j, r - 1 ≤ allocation M (D + h) j) :
    ∃ (s : Schedule M (allocation M (D + h)) (D + h))
      (g : PairClock (allocation M (D + h)) 1),
      s.DuringTree ∧ Fanout (allocation M (D + h)) (tree _ h) ∧
      ∀ (ψ : (ι → F2) → ℂ) i x,
        (s.late g (tree _ h) *ᵥ Schedule.start M _ ψ) (i, x) =
          unit (Fintype.card (Wires (allocation M (D + h))) - r) *
          (synProj M (parity _ x) *ᵥ ψ) i := by
  have ha : ∀ j, 0 < allocation M (D + h) j := fun _ => copies_pos _ _
  obtain ⟨hb, s, hs⟩ := optimal_tree hd hw hi
  obtain ⟨g⟩ := (PairClock.one_layer ha).mpr hp
  exact ⟨s, g, hs, tree_fanout hb, s.late_extract g ha (tree_fanout hb)⟩

end PauliReadout

open PauliReadout

namespace Light1000

/-- **All deadlines from 15 onward.** A common control width per
check is sufficient. The complete schedule allows a correction
tail of at most `⌈12/c⌉` additional layers. -/
theorem every_deadline (T : ℕ) (ht : 15 ≤ T) :
    let c := copiesNeeded 656 T
    ∃ (S : StabCode (Fin 1000)) (M : Fin 12 → Pauli (Fin 1000))
      (s : Schedule M (fun _ => c) T) (g : PairClock (fun _ : Fin 12 => c) (12 ⌈/⌉ c)),
      S.IsBasis M ∧ S.numLogical = 988 ∧ S.DistGE 3 ∧
      s.DuringTree ∧ Fanout (fun _ : Fin 12 => c) (tree _ 7) ∧
      ∀ (ψ : (Fin 1000 → F2) → ℂ) i x,
        (s.late g (tree _ 7) *ᵥ Schedule.start M _ ψ) (i, x) =
          unit (12 * c - 12) * (synProj M (parity _ x) *ᵥ ψ) i := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (show 7 ≤ T by omega)
  have hd : 8 ≤ D := by omega
  have hw : 656 ≤ D * 2 ^ 7 := by omega
  let c := copiesNeeded 656 (D + 7)
  have hp : 0 < c := copies_pos _ _
  obtain ⟨hb, hu⟩ := copies_exact (by omega : 0 < D) hw
  obtain ⟨S, M, hM, hk, _, hd', hw', _, hi⟩ := achieved
  have hr (j : Fin 12) : (M j).weight ≤ throughput c (D + 7) := by
    rw [hw' j]
    exact le_trans (by split <;> decide) hu
  obtain ⟨s, hs⟩ := exists_during_tree (M := M) (a := fun _ => c) (by omega : 0 < D)
    (fun _ => hp) (fun _ => hb) (fun i => (hi i).2.trans hd) hr
  obtain ⟨g⟩ := PairClock.ceil_depth hp (a := fun _ : Fin 12 => c) (fun _ => le_rfl)
  refine ⟨S, M, s, g, hM, hk, hd', hs, tree_fanout (fun _ => hb), fun ψ i x => ?_⟩
  rw [s.late_extract g (fun _ => hp) (tree_fanout (fun _ => hb)), wires_card]
  simp [c]

/-- The common-width plan is within eleven controls of every other
pipelined schedule at the same fanout-plus-data deadline, even if
its competitor uses a different stabilizer or redundant checks. -/
theorem within_eleven {κ : Type*} [Fintype κ] {n d o T : ℕ}
    {M : κ → Pauli (Fin n)} {S : StabCode (Fin n)} {a : κ → ℕ}
    {s : Schedule M a d} (hn : n ≤ 1000) (hk : 988 ≤ S.numLogical) (hd : S.DistGE 3)
    (hM : S.IsGeneratedBy M) (ha : ∀ j, 0 < a j) (hs : s.Pipelined o)
    (ht : 15 ≤ T) (ht' : o + d ≤ T) :
    12 * copiesNeeded 656 T ≤ (∑ j, a j) + 11 := by
  classical
  obtain ⟨e, _, hw⟩ := Overlap1000.work hn hk hd hM hs
  have hsub := sum_le_univ_sum_of_nonneg (s := univ.image e) (fun j => Nat.zero_le (a j))
  rw [sum_image e.injective.injOn] at hsub
  have hcard : 12 ≤ Fintype.card κ := by
    have := only_length hn hk hd
    exact (lower ((Fintype.card_fin n).trans this) hk hd hM).1
  have hA : 12 ≤ ∑ j, a j := by
    have hh := sum_le_sum (s := univ) (f := fun _ => 1) (g := a) (fun i _ => ha i)
    simpa using hcard.trans (by simpa using hh)
  have he : 12 * copiesNeeded 656 T < (∑ j, a j) + 12 := by
    refine copies_gap (W := 7864) ?_ hA (by decide) (fun q => (hw q).trans ?_)
    · exact (show 656 ≤ 2 ^ 14 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le_sub_right ht' _)
      ((min_le_right _ _).trans hsub)) _
  omega

end Light1000

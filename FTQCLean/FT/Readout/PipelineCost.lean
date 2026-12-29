/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Staggered

/-!
# Exact control demand of pipelined direct readout

Minimize the number of physical controls for a fixed deadline. A
per-row maximum of at most `⌈log₂ w⌉` ceiling divisions is sufficient.
The bound is necessary for any interleaving. It is attained if there
are enough final ticks to cover the site degree at a feasible common
width. The correction for crossing signs is separate.
-/

open Finset

namespace PauliReadout

/-- Every check needs one seed. Each cut may increase the number
of necessary copies. A maximum over an empty range is zero. -/
def copiesNeeded (w T : ℕ) :=
  max 1 ((range (min (T - 1) (Nat.clog 2 w))).sup fun q =>
    (w - 2 ^ q) ⌈/⌉ (T - (q + 1)))

variable {w T a h D : ℕ}

theorem copies_pos (w T : ℕ) : 0 < copiesNeeded w T :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem copies_le_iff (hw : w ≤ 2 ^ (T - 1)) :
    copiesNeeded w T ≤ a ↔ 0 < a ∧ ∀ q, w ≤ 2 ^ q + (T - (q + 1)) * a := by
  rw [copiesNeeded, max_le_iff, Finset.sup_le_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro ha q
    by_cases hq : q ∈ range (min (T - 1) (Nat.clog 2 w))
    · have hl : q < T - 1 := (lt_min_iff.mp (mem_range.mp hq)).1
      have hd : 0 < T - (q + 1) := by omega
      exact Nat.sub_le_iff_le_add'.mp ((ceilDiv_le_iff_le_mul hd).mp (ha q hq))
    have he : w ≤ 2 ^ q := by
      rw [mem_range, lt_min_iff, not_and_or] at hq
      rcases hq with hh | hh
      · exact hw.trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
    exact he.trans (Nat.le_add_right _ _)
  intro ha q hq
  have hl : q < T - 1 := (lt_min_iff.mp (mem_range.mp hq)).1
  exact (ceilDiv_le_iff_le_mul (by omega : 0 < T - (q + 1))).mpr
    (Nat.sub_le_iff_le_add'.mpr (ha q))

/-- Width `2^h` has exactly `D` full ticks left. -/
theorem throughput_pow (hd : 0 < D) (h : ℕ) :
    throughput (2 ^ h) (D + h) = D * 2 ^ h := by
  rw [throughput, Nat.clog_pow _ _ (by decide), ← one_add_mul,
    show 1 + (D + h - (h + 1)) = D by omega]

theorem possible_weight (hd : 0 < D) (hw : w ≤ D * 2 ^ h) :
    w ≤ 2 ^ (D + h - 1) := by
  have ht : Nat.clog 2 (2 ^ h) < D + h := by rw [Nat.clog_pow _ _ (by decide)]; omega
  rw [← throughput_pow hd] at hw
  have hh := hw.trans (throughput_le_cut (by positivity) ht (D + h - 1))
  simpa only [Nat.sub_add_cancel (show 1 ≤ D + h by omega), Nat.sub_self, zero_mul, add_zero]
    using hh

/-- A row can use precisely its computed minimum width. -/
theorem copies_exact (hd : 0 < D) (hw : w ≤ D * 2 ^ h) :
    copiesNeeded w (D + h) ≤ 2 ^ h ∧ w ≤ throughput (copiesNeeded w (D + h)) (D + h) := by
  have he := possible_weight hd hw
  have ht : Nat.clog 2 (2 ^ h) < D + h := by rw [Nat.clog_pow _ _ (by decide)]; omega
  constructor
  · rw [← throughput_pow hd] at hw
    exact (copies_le_iff he).mpr ⟨by positivity,
      fun q => hw.trans (throughput_le_cut (by positivity) ht q)⟩
  exact ((copies_le_iff he).mp le_rfl).2 (Nat.clog 2 _)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {M : κ → Pauli ι} {A G : ℕ}

/-- Control assignment computed independently on each row. -/
def allocation (M : κ → Pauli ι) (T : ℕ) (j : κ) := copiesNeeded (M j).weight T

/-- Total number of controls, including one per check. -/
def pipelineDemand (M : κ → Pauli ι) (T : ℕ) := ∑ j, allocation M T j

/-- Row-by-row lower bound, even under arbitrary interleaving and
with arbitrary slack before the deadline. -/
theorem Schedule.Pipelined.lower {b : κ → ℕ} {d o : ℕ} {s : Schedule M b d}
    (hs : s.Pipelined o) (hb : ∀ j, 0 < b j) (ht : o + d ≤ T) (j : κ) :
    allocation M T j ≤ b j := by
  have he (q : ℕ) : (M j).weight ≤ 2 ^ q + (T - (q + 1)) * b j := by
    rw [← s.uses_sum o j]
    exact ((hs j).cut (s.uses_le o j) _ q).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right ht _)) _)
  have hw := he (T - 1)
  rw [Nat.sub_eq_zero_of_le (show T ≤ T - 1 + 1 by omega), zero_mul, add_zero] at hw
  exact (copies_le_iff hw).mpr ⟨hb j, he⟩

theorem optimal_tree (hd : 0 < D) (hw : ∀ j, (M j).weight ≤ D * 2 ^ h)
    (hi : ∀ i, #(rows M i) ≤ D) :
    (∀ j, allocation M (D + h) j ≤ 2 ^ h) ∧
      ∃ s : Schedule M (allocation M (D + h)) (D + h), s.DuringTree := by
  have ha : ∀ j, allocation M (D + h) j ≤ 2 ^ h := fun j => (copies_exact hd (hw j)).1
  exact ⟨ha, exists_during_tree hd (fun _ => copies_pos _ _) ha hi
    (fun j => (copies_exact hd (hw j)).2)⟩

/-- **Sharp total demand.** The lower bound permits arbitrary
interleavings within the growth model. A doubling tree followed by
the indicated schedule (including simultaneous gates) attains it. -/
theorem demand_iff (hd : 0 < D) (hw : ∀ j, (M j).weight ≤ D * 2 ^ h)
    (hi : ∀ i, #(rows M i) ≤ D) :
    (∃ (b : κ → ℕ) (d o : ℕ) (s : Schedule M b d),
      (∀ j, 0 < b j) ∧ ∑ j, b j ≤ A ∧ o + d ≤ D + h ∧ s.Pipelined o) ↔
      pipelineDemand M (D + h) ≤ A := by
  constructor
  · rintro ⟨b, d, o, s, hb, hA, ht, hs⟩
    exact (sum_le_sum fun j _ => hs.lower hb ht j).trans hA
  intro hA
  obtain ⟨_, s, hs⟩ := optimal_tree hd hw hi
  exact ⟨_, _, 0, s, fun _ => copies_pos _ _, hA, by simp, hs.pipelined⟩

/-- Minimal control count and minimal fanout gate count occur
together. Every extra copy costs exactly one CNOT. -/
theorem optimal_tree_gates [DecidableEq κ] (hd : 0 < D)
    (hw : ∀ j, (M j).weight ≤ D * 2 ^ h) (hi : ∀ i, #(rows M i) ≤ D) :
    (∃ (b : κ → ℕ) (d o : ℕ) (s : Schedule M b d) (L : List (Layer (Wires b))),
      (∀ j, 0 < b j) ∧ ∑ j, b j ≤ A ∧ o + d ≤ D + h ∧ s.Pipelined o ∧
      Fanout b L ∧ Layer.gates L ≤ G) ↔
      pipelineDemand M (D + h) ≤ min A (Fintype.card κ + G) := by
  constructor
  · rintro ⟨b, d, o, s, L, hb, hA, ht, hs, hL, hG⟩
    exact (sum_le_sum fun j _ => hs.lower hb ht j).trans
      (le_min hA ((hL.size hb).trans (Nat.add_le_add_left hG _)))
  intro hA
  obtain ⟨ha, s, hs⟩ := optimal_tree hd hw hi
  have hp : ∀ j, 0 < allocation M (D + h) j := fun _ => copies_pos _ _
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hA
  refine ⟨_, _, 0, s, tree _ h, hp, h₁, by simp, hs.pipelined, tree_fanout ha, ?_⟩
  rw [pipelineDemand, ← tree_gates hp ha] at h₂
  omega

end PauliReadout

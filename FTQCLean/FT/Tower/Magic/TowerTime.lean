/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.DistilledWaits

/-!
# The time of a factory

The Steane tower with all its waits has a schedule (`STower.TInj`). Here is a bound on its time.

## Main statements

* `STower.TInj.InTime.tower`: no location acts after the last locations on the outputs.
* `STower.TInj.tE_tower_le`: a tower with `k` levels takes at most `300 ^ k` times as many steps as
  its circuit.
* `STower.InjCircuit.Layers.inTime_timed`: this holds for a circuit in layers.

Source: the schedule is that of `FTQCLean.FT.Tower.Scheduling.TimedTower`. The sources do not give
the constants.
-/

open Finset

namespace STower

open CSSTower HTower ATower MTower MInj OutCircuit OutCircuit.Flags DecodingNoise

/-- A wait that is added after a location acts before a later location. -/
theorem lt_of_lt_gapAt {L Q : Type} [DecidableEq L] [DecidableEq Q] {w : ℕ} {τ : L → ℕ} {l : L}
    {q : Q} {i : ℕ} : ∀ {P : List (L × Op Q)}, i < gapAt w τ P l q → ∃ x ∈ P, τ l + 1 + i < τ x.1
  | [], h => absurd h (Nat.not_lt_zero _)
  | x :: P, h => by
    rw [gapAt] at h
    split_ifs at h with h1 h2
    · rcases ht : (times τ P q).head? with - | t
      · rw [ht] at h
        simp at h
      · rw [ht] at h
        obtain ⟨y, hy, -, rfl⟩ := mem_times (List.mem_of_head? ht)
        have h3 : i < τ y.1 - τ l - 1 := h.trans_le (min_le_right _ _)
        exact ⟨y, List.mem_cons_of_mem _ hy, by omega⟩
    · exact absurd h (Nat.not_lt_zero _)
    · obtain ⟨y, hy, h3⟩ := lt_of_lt_gapAt h
      exact ⟨y, List.mem_cons_of_mem _ hy, h3⟩

namespace TInj

variable {R I J : Type} {rJ : J → ℕ}

/-- No location acts after the last locations on the outputs. -/
def InTime (T : TInj R I rJ) : Prop := ∀ s, T.tm s ≤ T.tE

theorem InTime.pad {T : TInj R I rJ} (h : T.InTime) : T.pad.InTime := by
  rintro (s | ⟨⟨l, q⟩, i⟩)
  · exact h s
  · obtain ⟨x, -, hx⟩ := lt_of_lt_gapAt i.isLt
    exact hx.le.trans (h x.1)

variable [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]

theorem InTime.core {T : TInj R I rJ} (h : T.InTime) : T.core.InTime := by
  rintro (⟨r, i⟩ | s)
  · have h1 := h (T.X.wl r)
    change blockTime * T.tm (T.X.wl r) + i.val ≤ blockTime * (T.tE + 1) + 11 + 18
    simp only [blockTime] at *
    omega
  · change simTime (I := I) T.X.fix.prog T.tm T.tE s + 18 ≤ blockTime * (T.tE + 1) + 11 + 18
    rcases s with (⟨k, b, g⟩ | ⟨l, g⟩) | ⟨i, n⟩
    · have h1 := h k.val.1
      have h2 := idxOf_hLabels_lt g
      simp only [simTime, blockTime]
      split_ifs <;> omega
    · have h1 := h l
      have h2 := idxOf_hLabels_lt g
      simp only [simTime, blockTime]
      omega
    · simp only [simTime, blockTime]
      omega

/-- **No location of the tower acts after the last locations on the outputs.** -/
theorem InTime.tower {T : TInj R I rJ} (h : T.InTime) : ∀ k, (T.tower k).InTime
  | 0 => h
  | k + 1 => (h.tower k).core.pad

/-- **The time of the tower**: every level multiplies it by at most `300`. -/
theorem tE_tower_le (T : TInj R I rJ) : ∀ k, (T.tower k).tE + 1 ≤ 300 ^ k * (T.tE + 1)
  | 0 => (one_mul _).ge
  | k + 1 => by
    have ih := tE_tower_le T k
    change blockTime * ((T.tower k).tE + 1) + 11 + 18 + 1 ≤ _
    rw [pow_succ', mul_assoc]
    simp only [blockTime]
    omega

end TInj

/-- The schedule of a circuit in layers is in time. -/
theorem InjCircuit.Layers.inTime_timed {R I J : Type} {rJ : J → ℕ} {X : InjCircuit R I rJ}
    (Y : X.Layers) : Y.timed.InTime := fun s => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Y.fillC.complete s)
  obtain ⟨j, hy⟩ := mem_fillP.1 hy
  have h2 := fillT_slot Y.nodup hy
  have hj := j.isLt
  change fillT Y.Ls y.1 ≤ 5 * (Y.Ls.length - 1) + 4
  omega

end STower

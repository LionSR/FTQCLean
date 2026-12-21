/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionReleaseLocations

/-!
# Polylogarithmic overhead including output processing

The source volume is augmented by the number of reported symbols.
The new time and space bases depend only on the fixed code and
its fixed finite decoder.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Release

variable (P : Book G S m) (R : Reader G S m) [Nonempty S] [Nonempty B]

variable {w p : ℕ}

def volume (u : Net G J A B) := u.events.length + Fintype.card B

structure Cost (w p k : ℕ) (ε : ℝ) (r : ℕ) (u : Net G J A B) : Prop where
  once : (executed P R r u).events.Nodup
  timed : (executed P R r u).Timed
  size : ((executed P R r u).events.length : ℝ) ≤
    allowance k (volume u) ε (volume u) m
  time : ((executed P R r u).ticks : ℝ) ≤
    allowance k (volume u) ε u.ticks (w + R.body.ticks)
  space : ((executed P R r u).space : ℝ) ≤
    allowance k (volume u) ε u.space (max p R.body.space)

variable [Fintype J]

omit [Nonempty B] in
theorem volume_eq (u : Net G J A B) (h : u.Numbered) : volume u = Fintype.card (J ⊕ B) := by
  rw [volume, h.count, Fintype.card_sum]

theorem cost (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hk : 0 < k) (ε : ℝ) (u : Net G J A B) (hn : u.Numbered) (ht : u.Timed) :
    Cost P R w p k ε (depth k (volume u) ε) u := by
  let r := depth k (volume u) ε
  have h := paid u hn.once ht
  have ho := h.compile hs R r
  refine ⟨ho.once, ho.timed, ?_, ?_, ?_⟩
  · refine le_trans (Nat.cast_le.mpr (h.compile_count hs R r)) ?_
    rw [← volume_eq u hn]
    exact resource_at_depth _ hk _ _ _ hm
  · refine le_trans (Nat.cast_le.mpr (Terminal.compile_time
      (Terminal.root G (leaf J B)) (front u) hs R r)) ?_
    change (↑((front u).ticks * (w + R.body.ticks) ^ r : ℕ) : ℝ) ≤ _
    rw [front, Net.ticks_index]
    exact resource_at_depth _ hk _ _ _ (hw.trans (Nat.le_add_right _ _))
  · refine le_trans (Nat.cast_le.mpr (Terminal.compile_space
      (Terminal.root G (leaf J B)) (front u) hs R r)) ?_
    change (↑((front u).space * (max p R.body.space) ^ r : ℕ) : ℝ) ≤ _
    rw [front, Net.space_index]
    exact resource_at_depth _ hk _ _ _ (hp.trans (le_max_left _ _))

end Release

end

end FTQCLean.AharonovBenOr.LevelReduction

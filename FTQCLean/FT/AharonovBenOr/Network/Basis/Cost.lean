/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Locations

/-!
# Combined overhead for classical inputs and reports

The logical volume counts the source, incoming symbols and outgoing
symbols. The bases of the polylogarithms are independent of the
requested accuracy, source, word and physical noise.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

variable {w p : ℕ}

def volume (u : Net G J A B) := u.events.length + Fintype.card A + Fintype.card B

structure Cost (w p k : ℕ) (ε : ℝ) (r : ℕ) (u : Net G J A B) : Prop where
  once : (executed P L R r u).events.Nodup
  timed : (executed P L R r u).Timed
  size : ((executed P L R r u).events.length : ℝ) ≤
    allowance k (volume u) ε (volume u) m
  time : ((executed P L R r u).ticks : ℝ) ≤
    allowance k (volume u) ε u.ticks (L.body.ticks + (w + R.body.ticks))
  space : ((executed P L R r u).space : ℝ) ≤
    allowance k (volume u) ε u.space (max L.body.space (max p R.body.space))

variable [Fintype J]

omit [Nonempty A] [Nonempty B] in
theorem volume_eq (u : Net G J A B) (h : u.Numbered) : volume u = Fintype.card ((J ⊕ A) ⊕ B) := by
  rw [volume, h.count, Fintype.card_sum, Fintype.card_sum]

theorem cost (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hk : 0 < k) (ε : ℝ) (u : Net G J A B) (hn : u.Numbered) (ht : u.Timed) :
    Cost P L R w p k ε (depth k (volume u) ε) u := by
  let r := depth k (volume u) ε
  have h := paid u hn.once ht
  have ho := h.iterate hs L R r
  refine ⟨ho.once, ho.timed, ?_, ?_, ?_⟩
  · refine le_trans (Nat.cast_le.mpr (h.compile_count hs L R r)) ?_
    rw [← volume_eq u hn]
    exact resource_at_depth _ hk _ _ _ hm
  · refine le_trans (Nat.cast_le.mpr (compile_time
      (initial J A B) (Terminal.root G (final J A B)) (front u) hs L R r)) ?_
    change (↑((front u).ticks * (L.body.ticks + (w + R.body.ticks)) ^ r : ℕ) : ℝ) ≤ _
    rw [front, Net.ticks_index]
    exact resource_at_depth _ hk _ _ _ (hw.trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)))
  · refine le_trans (Nat.cast_le.mpr (compile_space
      (initial J A B) (Terminal.root G (final J A B)) (front u) hs L R r)) ?_
    change (↑((front u).space * (max L.body.space (max p R.body.space)) ^ r : ℕ) : ℝ) ≤ _
    rw [front, Net.space_index]
    exact resource_at_depth _ hk _ _ _ (hp.trans ((le_max_left _ _).trans (le_max_right _ _)))

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction

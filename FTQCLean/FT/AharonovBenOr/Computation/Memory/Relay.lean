/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Cadence

/-!
# Concatenating the classical memory and discharging the final vote
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SignedClock

namespace Relay

def short (x : Q) (k : Fin 3) : Relay x (k.val + 1) where
  names := .of (Fin 3)
  pins := one
  used := ⟨()⟩
  circuit := pad (idle x) k
  once := (idle_clock x k).once
  timed := (idle_clock x k).timed
  clock := (idle_clock x k).clock
  slots := le_trans (by decide : Fintype.card (Fin 3) ≤ 5) (allowance_start k)
  copies := le_trans (by decide : Fintype.card one ≤ 5) (allowance_start k)
  width := (idle_clock x k).width.trans (allowance_start k)
  bad := Finset.Nonempty
  works := by
    intro F hF d hd
    have hh (i : Fin 3) := Bool.eq_false_iff.mpr (fun hi => hF ⟨i, hd i hi⟩)
    exact padded k hh ⟨hh 0, trivial⟩

def extend (z : Relay x t) (k : Fin 3) : Relay x (t * 3 + (k.val + 1)) where
  names := .of ((z.names × Fin 55) ⊕ Fin 3)
  pins := grid z.pins Cell
  used := ⟨(z.used.some, (0 : Fin 5))⟩
  circuit := (((book x).grow z.circuit).index Sum.inl).thenDo
    ((pad (shrink x) k).index Sum.inr)
  once := separate _ _ ((schedule x).once_grow _ z.once) (shrink_clock x k).once
  timed := ⟨(Net.timed_index _ _).mpr ((schedule x).timed_grow _ z.timed),
    (Net.timed_index _ _).mpr (shrink_clock x k).timed⟩
  clock := by
    erw [Net.ticks, Net.ticks_index, Net.ticks_index, (schedule x).ticks_grow,
      z.clock, (shrink_clock x k).clock]
  slots := by
    change Fintype.card ((z.names × Fin 55) ⊕ Fin 3) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ z.slots) 3).trans
      (allowance_more t k)
  copies := by
    change Fintype.card (z.pins × Fin 5) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin]
    have := z.copies
    exact le_trans (by omega) (allowance_more t k)
  width := by
    erw [Net.space, Net.space_index, Net.space_index]
    apply max_le
    · apply ((schedule x).space_grow _).trans
      have := z.width
      exact le_trans (by omega) (allowance_more t k)
    apply (shrink_clock x k).width.trans
    unfold allowance
    exact Nat.le_mul_of_pos_right _ (by positivity)
  bad F := z.bad (promote 1 F.toLeft) ∨ F.toRight.Nonempty
  works := by
    intro F hF d hd
    erw [pass, pass_index, pass_index]
    exact end_pass z.circuit _ (z.works _ (not_or.mp hF).1 _ hd.left.up)
      k _ (hd.none (not_or.mp hF).2)

end Relay

def Plan.relay (x : Q) : {t : ℕ} → Plan t → Relay x t
  | _, .start k => Relay.short x k
  | _, .more p k => (p.relay x).extend k

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

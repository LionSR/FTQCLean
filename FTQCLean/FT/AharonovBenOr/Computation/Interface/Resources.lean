/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Deployment

/-!
# Gate synthesis, recursive protection and hardware costs on the same timeline
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

open Entrance

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {u : Net K J A B} {Z : Alphabet T}

theorem source_bill [Fintype I] {y : Net G I A B}
    (h : Translation u y w d (min ε 1)) (hε : 0 < ε)
    (hw : 1 ≤ a) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (ho : P.Overhead a p 1 (precision ε) r y) :
    (charges w d p a m 1 1 1).Holds u (P.compile r y) u.space ε := by
  constructor
  · exact ho.space.trans
      (translated_charge h hε hp (h.space.trans (Nat.mul_le_mul_left _ (width_scale _ _ _ _))))
  · exact ho.time.trans
      (translated_charge h hε hw (h.time.le.trans (Nat.mul_le_mul_left _ (period_scale _ _ _ _))))
  exact ho.volume.trans (translated_charge h hε hm (synthesized_volume h))

theorem target_bill {y : Net G I C F} {z : Net Z L X Y}
    {P : Budget} (h : P.Holds u y u.space ε) (he : 0 < ε)
    (hs : z.space ≤ y.space * s) (ht : z.ticks = y.ticks * t)
    (hv : z.events.length ≤ y.events.length * n) :
    (expandBill P s t n).Holds u z u.space ε := by
  refine ⟨(Nat.cast_le.mpr hs).trans (charge_target u.events_pos he h.space),
    ?_, (Nat.cast_le.mpr hv).trans (charge_target u.events_pos he h.size)⟩
  rw [ht]
  exact charge_target u.events_pos he h.time

theorem original_bill {U : Alphabet R} {a : Adapter R (words X Q)}
    {u : Net U J A B} {z : Net Z I C F} {P : Budget}
    (h : P.Holds (a.expand u) z (a.expand u).space ε) (he : 0 < ε) :
    (Budget.mk (enlargeBill P.space (Fintype.card X)) P.time P.size).Holds u z u.space ε := by
  obtain ⟨hs, ht, hv⟩ := h
  rw [a.events, a.space] at hs
  rw [a.events, a.ticks] at ht
  rw [a.events] at hv
  refine ⟨?_, ht, hv⟩
  simpa only [Nat.mul_one] using charge_factors (j := 1) u.events_pos he hs

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

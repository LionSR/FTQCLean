/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.Depth

/-!
# Bound the number of open physical wires as well as gates and ticks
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
    {ε : ℝ} {a p : ℕ} [Fintype I] {u : Net K J A B} {y : Net G I A B}

theorem coding_cost (h : Translation u y w d (min ε 1)) (hε : 0 < ε)
    (hw : 1 ≤ a) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (ho : P.Overhead a p 1 (precision ε) r y) :
    (charges w d p a m 1 1 1).Holds u ((P.compile r y).timeline ho.timed).net u.space ε := by
  have he := (P.compile r y).timeline_spec ho.timed
  constructor
  · exact (Nat.cast_le.mpr he.space).trans (ho.space.trans
      (translated_charge h hε hp (h.space.trans (Nat.mul_le_mul_left _ (width_scale _ _ _ _)))))
  · rw [← he.ticks]
    exact ho.time.trans
      (translated_charge h hε hw (h.time.le.trans (Nat.mul_le_mul_left _ (period_scale _ _ _ _))))
  rw [← he.events.length_eq]
  exact ho.volume.trans (translated_charge h hε hm (synthesized_volume h))

theorem open_registers (h : Translation u y w d (min (ε / 2) 1)) (hε : 0 < ε)
    (S X : Ports) [Nonempty S] :
    let r := PhysicalClock.depth 1 y.events.length (precision (ε / 2))
    (Fintype.card (region S r X) : ℝ) ≤
      Fintype.card X * (charge w d (Fintype.card S) 1).increase.cost u.events.length ε := by
  intro r
  rw [region_count]
  have hb : (Fintype.card X * Fintype.card S ^ r : ℕ) ≤
      (Fintype.card X : ℝ) * (charge w d (Fintype.card S) 1).cost u.events.length (ε / 2) :=
    (resource_at_depth _ Nat.one_pos _ _ _ Fintype.card_pos).trans
      (translated_charge h (by positivity) Fintype.card_pos (flat_bound _ _ _ _ _))
  exact hb.trans (mul_le_mul_of_nonneg_left ((charge w d (Fintype.card S) 1).half
    u.events_pos hε) (by positivity))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

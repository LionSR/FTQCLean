/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.OpenDepth
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Registers
import FTQCLean.FT.AharonovBenOr.Printer.File.Request

/-!
# Charge register widths and recursive errors at the machine-selected precision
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

open PhysicalClock Entrance CircuitCode

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {K' : Alphabet R} {u : Net K' J A B} {Z : Alphabet T}

theorem printed_radius {v : ℕ} (x : Precision k ε)
    (q : ℕ) (j : ℕ)
    (hr : r = PhysicalClock.depth 1 v (precision (reserve q k j))) :
    2 * amount m 1 r v + reserve q k j ≤ ε := by
  rw [hr]
  linarith [amount_at_depth m 1 v (reserve_pos q k j), x.local q j, x.positive]

theorem printed_width [Nonempty S] [Fintype I] {y : Net G I (grid A Y) (grid B Y)}
    {a : Adapter R (words Y Q)} {q : ℕ}
    (h : Translation (a.expand u) y w d (min (reserve q k u.events.length) 1))
    (x : Precision k ε)
    (hr : r = PhysicalClock.depth 1 y.events.length (precision (reserve q k u.events.length)))
    (X U : Ports) :
    (Fintype.card (grid (region S r (grid U Y)) X) : ℝ) ≤
      Fintype.card U * (raiseCharge q (enlargeBill (charge w d (Fintype.card S) 1)
        (Fintype.card Y * Fintype.card X))).cost u.events.length ε := by
  let e := reserve q k u.events.length
  have he : 0 < e := reserve_pos _ _ _
  have hw (V : Ports) : (Fintype.card (region S r V) : ℝ) ≤
      Fintype.card V * (charge w d (Fintype.card S) 1).cost (a.expand u).events.length e := by
    rw [hr, region_count]
    exact (resource_at_depth _ Nat.one_pos _ _ _ Fintype.card_pos).trans
      (translated_charge h he Fintype.card_pos (flat_bound _ _ _ _ _))
  exact (register_bill (u := u) (a := a) X hw he U).trans
    (mul_le_mul_of_nonneg_left (charge_bound q _ u.events_pos x.positive x.efficient)
      (by positivity))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

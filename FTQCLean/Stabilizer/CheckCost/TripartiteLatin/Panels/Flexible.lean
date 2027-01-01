/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Partial
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Exchange

/-!
# A panel with partial cyclic shifts

The number of internal triangles can be any multiple of four
up to the capacity of the smaller rectangle. Each step of four
reduces the required number of external positions by six per side.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

open Shifts

private theorem positions {l z m c a d q : ℕ} (hl : z + m = l)
    (ha : z + c = a) (hd : q + d = l * z) :
    Fintype.card (Rest l m c ⊕ Returned d) =
      2 * l * (l + 2 * a + 1) - 6 * q := by
  simp only [Rest, Returned, Split.Even, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  suffices 2 * l * m + (2 * (2 * l * c) + 2 * l) + d * (3 * 2) + 6 * q =
      2 * l * (l + 2 * a + 1) by omega
  nlinarith only [hd, congrArg (l * ·) hl, congrArg (l * ·) ha]

/-- Select `q` pairs of indices anywhere in the shift table.
In particular `q` need not be divisible by `l`. -/
theorem Component.flexible {q l a : ℕ} (hl : 2 ≤ l) (hq : q ≤ l * min l a) :
    Component (2 * a + 1) (2 * l) (2 * l * (l + 2 * a + 1) - 6 * q)
      1 (4 * q) (4 * l + 2 * a + 1) := by
  let z := min l a
  let m := l - z
  let c := a - z
  let d := l * z - q
  have hm : z + m = l := Nat.add_sub_of_le (min_le_left _ _)
  have hc : z + c = a := Nat.add_sub_of_le (min_le_right _ _)
  have hd : q + d = l * z := Nat.add_sub_of_le hq
  let : NeZero l := ⟨by omega⟩
  let e : Fin z ⊕ Fin m ≃ Fin l := Fintype.equivOfCardEq (by simp [hm])
  let k : Fin z ⊕ Fin c ≃ Fin a := Fintype.equivOfCardEq (by simp [hc])
  let p : Fin q ⊕ Fin d ≃ Fin l × Fin z := Fintype.equivOfCardEq (by simp [hd])
  let L := (Shifts.layout e k hl).exchange (restore p) (keep p) (distribute_bij p)
    (balanced p e k)
  refine ⟨Split.Odd a, Split.Even l, Rest l m c ⊕ Returned d, Unit, Kept q,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, L, ?_, ?_, positions hm hc hd, rfl, ?_, ?_⟩
  · simp [Split.Odd, Split.Even]
  · simp [Split.Even]
  · simp only [Kept, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  exact (Split.price (a := a) hl).le

end Symp.Checks.TripartiteLatin

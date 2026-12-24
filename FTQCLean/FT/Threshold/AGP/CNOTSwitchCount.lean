/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTSwitchMasks

/-!
# The malignant pairs of the `CNOT` exRec with switch locations

The count certificate of the `CNOT` exRec with switch locations (`AGP.OneBlock.cnotSSpec`),
assembled from its pieces (`AGP.OneBlock.Spec.check_of`): the rows, the sweeps and the masks
of the modules before this one, and the count of the pairs passing the mask test, checked here
by the first location of the pair. The count rises from AGP's `35 235`
(`AGP.card_malignantPairs`) to `45 701`: the `56` switch locations add pairs as the rests before
them do.

**Scope restriction (switch location):** this is the `CNOT` exRec of AGP's gadgets with a switch
location after every verification, not AGP's circuit.

## Main statements

* `AGP.OneBlock.card_cnotS`: **the `CNOT` exRec with switch locations has `45 701` malignant
  pairs**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open FrameCircuit MaskCount

namespace OneBlock

namespace CNOTS

/-- The malignant pairs with their first location from `0` (kernel computation). -/
theorem pairs_0 : headCount maskTest 59 (masks.drop 0) = 7124 := by
  decide +kernel

/-- The malignant pairs with their first location from `59` (kernel computation). -/
theorem pairs_59 : headCount maskTest 65 (masks.drop 59) = 9772 := by
  decide +kernel

/-- The malignant pairs with their first location from `124` (kernel computation). -/
theorem pairs_124 : headCount maskTest 75 (masks.drop 124) = 10584 := by
  decide +kernel

/-- The malignant pairs with their first location from `199` (kernel computation). -/
theorem pairs_199 : headCount maskTest 91 (masks.drop 199) = 6794 := by
  decide +kernel

/-- The malignant pairs with their first location from `290` (kernel computation). -/
theorem pairs_290 : headCount maskTest 127 (masks.drop 290) = 6751 := by
  decide +kernel

/-- The malignant pairs with their first location from `417` (kernel computation). -/
theorem pairs_417 : pairCount maskTest (masks.drop 417) = 4676 := by
  decide +kernel

/-- **The number of malignant pairs**. -/
theorem pairs_eq : pairCount maskTest masks = 45701 := by
  have h :=
    pairCount_drop_chain (a := 0) (m := 59) (pairCount_drop_chain (a := 59) (m := 65)
      (pairCount_drop_chain (a := 124) (m := 75) (pairCount_drop_chain (a := 199) (m := 91)
      (pairCount_drop_chain (a := 290) (m := 127) (pairs_417) pairs_290) pairs_199) pairs_124)
      pairs_59) pairs_0
  simp only [List.drop_zero] at h
  exact h

end CNOTS

/-- **The count certificate of the `CNOT` exRec with switch locations**, from its pieces. -/
theorem check_cnotS : cnotSSpec.check cnotSSigsX cnotSSigsZ 45701 = true :=
  Spec.check_of CNOTS.rowsX_eq CNOTS.rowsZ_eq CNOTS.sweepX_eq CNOTS.sweepZ_eq CNOTS.inX CNOTS.inZ
    CNOTS.flX CNOTS.flZ CNOTS.memX_eq CNOTS.memZ_eq CNOTS.masks_eq CNOTS.singles CNOTS.pairs_eq

open scoped Classical in
/-- **The `CNOT` exRec with switch locations has `45 701` malignant pairs** of locations among its
`631` (AGP §8.3 count `35 235` for the exRec without switch locations). -/
theorem card_cnotS :
    ((Finset.range 631 ×ˢ Finset.range 631).filter fun q =>
      q.1 < q.2 ∧ cnotSSpec.IsMalignant {q.1, q.2}).card = 45701 := by
  have h := Spec.card_malignantPairs struct_cnotS check_cnotS
  rwa [n_cnotSSpec] at h

end OneBlock

end AGP

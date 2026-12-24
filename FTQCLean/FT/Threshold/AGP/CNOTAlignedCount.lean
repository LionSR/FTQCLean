/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTAlignedMasks

/-!
# The malignant pairs of the aligned `CNOT` exRec

The count certificate of the aligned `CNOT` exRec (`AGP.OneBlock.cnotASpec`),
assembled from its pieces (`AGP.OneBlock.Spec.check_of`): the rows, the sweeps and the masks
of the modules before this one, and the count of the pairs passing the mask test, checked here
by the first location of the pair. The count exceeds the `45 701` of the exRec whose target block
has the mirrored order (`AGP.OneBlock.card_cnotS`).

**Scope restriction (switch location):** this is the `CNOT` exRec of AGP's gadgets with a switch
location after every verification, not AGP's circuit.

## Main statements

* `AGP.OneBlock.card_cnotA`: **the aligned `CNOT` exRec has `49 477` malignant pairs**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open FrameCircuit MaskCount

namespace OneBlock

namespace CNOTA

/-- The malignant pairs with their first location from `0` (kernel computation). -/
theorem pairs_0 : headCount maskTest 59 (masks.drop 0) = 7836 := by
  decide +kernel

/-- The malignant pairs with their first location from `59` (kernel computation). -/
theorem pairs_59 : headCount maskTest 65 (masks.drop 59) = 10684 := by
  decide +kernel

/-- The malignant pairs with their first location from `124` (kernel computation). -/
theorem pairs_124 : headCount maskTest 75 (masks.drop 124) = 10568 := by
  decide +kernel

/-- The malignant pairs with their first location from `199` (kernel computation). -/
theorem pairs_199 : headCount maskTest 91 (masks.drop 199) = 8904 := by
  decide +kernel

/-- The malignant pairs with their first location from `290` (kernel computation). -/
theorem pairs_290 : headCount maskTest 127 (masks.drop 290) = 6809 := by
  decide +kernel

/-- The malignant pairs with their first location from `417` (kernel computation). -/
theorem pairs_417 : pairCount maskTest (masks.drop 417) = 4676 := by
  decide +kernel

/-- **The number of malignant pairs**. -/
theorem pairs_eq : pairCount maskTest masks = 49477 := by
  have h :=
    pairCount_drop_chain (a := 0) (m := 59) (pairCount_drop_chain (a := 59) (m := 65)
      (pairCount_drop_chain (a := 124) (m := 75) (pairCount_drop_chain (a := 199) (m := 91)
      (pairCount_drop_chain (a := 290) (m := 127) (pairs_417) pairs_290) pairs_199) pairs_124)
      pairs_59) pairs_0
  simp only [List.drop_zero] at h
  exact h

end CNOTA

/-- **The count certificate of the aligned `CNOT` exRec**, from its pieces. -/
theorem check_cnotA : cnotASpec.check cnotASigsX cnotASigsZ 49477 = true :=
  Spec.check_of CNOTA.rowsX_eq CNOTA.rowsZ_eq CNOTA.sweepX_eq CNOTA.sweepZ_eq CNOTA.inX CNOTA.inZ
    CNOTA.flX CNOTA.flZ CNOTA.memX_eq CNOTA.memZ_eq CNOTA.masks_eq CNOTA.singles CNOTA.pairs_eq

open scoped Classical in
/-- **The aligned `CNOT` exRec has `49 477` malignant pairs** of locations among its `631`. -/
theorem card_cnotA :
    ((Finset.range 631 ×ˢ Finset.range 631).filter fun q =>
      q.1 < q.2 ∧ cnotASpec.IsMalignant {q.1, q.2}).card = 49477 := by
  have h := Spec.card_malignantPairs struct_cnotA check_cnotA
  rwa [n_cnotASpec] at h

end OneBlock

end AGP

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.CNOTAlignedMasks

/-!
# The malignant pairs of the aligned `CNOT` exRec

The count certificate of the aligned `CNOT` exRec (`AGP.OneBlock.cnotASpec`),
assembled from its pieces (`AGP.OneBlock.Spec.check_of`): the rows, the sweeps and the masks
of the modules before this one, and the count of the pairs passing the mask test, checked here
by the first location of the pair. The count exceeds the `35 235` of AGP's `CNOT` exRec
(`AGP.card_malignantPairs`), whose target block has the mirrored order (Fig. 11).

## Main statements

* `AGP.OneBlock.card_cnotA`: **the aligned `CNOT` exRec has `37 689` malignant pairs**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open FrameCircuit MaskCount

namespace OneBlock

namespace CNOTA

/-- The malignant pairs with their first location from `0` (kernel computation). -/
theorem pairs_0 : headCount maskTest 65 (masks.drop 0) = 7487 := by
  decide +kernel

/-- The malignant pairs with their first location from `65` (kernel computation). -/
theorem pairs_65 : headCount maskTest 75 (masks.drop 65) = 11527 := by
  decide +kernel

/-- The malignant pairs with their first location from `140` (kernel computation). -/
theorem pairs_140 : headCount maskTest 91 (masks.drop 140) = 7282 := by
  decide +kernel

/-- The malignant pairs with their first location from `231` (kernel computation). -/
theorem pairs_231 : headCount maskTest 126 (masks.drop 231) = 7585 := by
  decide +kernel

/-- The malignant pairs with their first location from `357` (kernel computation). -/
theorem pairs_357 : pairCount maskTest (masks.drop 357) = 3808 := by
  decide +kernel

/-- **The number of malignant pairs**. -/
theorem pairs_eq : pairCount maskTest masks = 37689 := by
  have h :=
    pairCount_drop_chain (a := 0) (m := 65) (pairCount_drop_chain (a := 65) (m := 75)
      (pairCount_drop_chain (a := 140) (m := 91) (pairCount_drop_chain (a := 231) (m := 126)
      (pairs_357) pairs_231) pairs_140) pairs_65) pairs_0
  simp only [List.drop_zero] at h
  exact h

end CNOTA

/-- **The count certificate of the aligned `CNOT` exRec**, from its pieces. -/
theorem check_cnotA : cnotASpec.check cnotASigsX cnotASigsZ 37689 = true :=
  Spec.check_of CNOTA.rowsX_eq CNOTA.rowsZ_eq CNOTA.sweepX_eq CNOTA.sweepZ_eq CNOTA.inX CNOTA.inZ
    CNOTA.flX CNOTA.flZ CNOTA.memX_eq CNOTA.memZ_eq CNOTA.masks_eq CNOTA.singles CNOTA.pairs_eq

open scoped Classical in
/-- **The aligned `CNOT` exRec has `37 689` malignant pairs** of locations among its
`575`. -/
theorem card_cnotA :
    ((Finset.range 575 ×ˢ Finset.range 575).filter fun q =>
      q.1 < q.2 ∧ cnotASpec.IsMalignant {q.1, q.2}).card = 37689 := by
  have h := Spec.card_malignantPairs struct_cnotA check_cnotA
  rwa [n_cnotASpec] at h

end OneBlock

end AGP

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.MaskDataB

/-!
# The certificate of the count of malignant pairs of the AGP `CNOT` exRec

The kernel evaluates the certificate `AGP.check` in pieces: the sweeps of the two pictures
(`FTQCLean.FT.Threshold.AGP.Malignant.SweepX`, `FTQCLean.FT.Threshold.AGP.Malignant.SweepZ`), the
masks of the locations in segments of `60` (`MaskCount.map_drop_chain`), and the pairs passing
the mask test in segments by their first location (`MaskCount.pairCount_drop_chain`). Each piece
is one kernel computation on written-out data, so that no single check holds the whole
computation.

## Main statements

* `AGP.check_eq_true`: the certificate holds: no single location passes the mask test and
  exactly `35 235` pairs of locations do.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open FrameCircuit MaskCount

namespace CNOTCert

/-- The masks of the locations from `0` (kernel computation). -/
theorem masks_0 :
    (((tabX.zip tabZ).drop 0).take 60).map (fun e => masks e.1.2 e.2.2) =
      (maskData.drop 0).take 60 := by
  decide +kernel

/-- The masks of the locations from `60` (kernel computation). -/
theorem masks_60 :
    (((tabX.zip tabZ).drop 60).take 60).map (fun e => masks e.1.2 e.2.2) =
      (maskData.drop 60).take 60 := by
  decide +kernel

/-- The masks of the locations from `120` (kernel computation). -/
theorem masks_120 :
    (((tabX.zip tabZ).drop 120).take 60).map (fun e => masks e.1.2 e.2.2) =
      (maskData.drop 120).take 60 := by
  decide +kernel

/-- The masks of the locations from `180` (kernel computation). -/
theorem masks_180 :
    (((tabX.zip tabZ).drop 180).take 60).map (fun e => masks e.1.2 e.2.2) =
      (maskData.drop 180).take 60 := by
  decide +kernel

/-- The masks of the locations from `240` (kernel computation). -/
theorem masks_240 :
    (((tabX.zip tabZ).drop 240).take 60).map (fun e => masks e.1.2 e.2.2) =
      (maskData.drop 240).take 60 := by
  decide +kernel

/-- The masks of the locations from `300` (kernel computation). -/
theorem masks_300 :
    (((tabX.zip tabZ).drop 300).take 60).map (fun e => masks e.1.2 e.2.2) =
      (maskData.drop 300).take 60 := by
  decide +kernel

/-- The masks of the locations from `360` (kernel computation). -/
theorem masks_360 :
    (((tabX.zip tabZ).drop 360).take 60).map (fun e => masks e.1.2 e.2.2) =
      (maskData.drop 360).take 60 := by
  decide +kernel

/-- The masks of the locations from `420` (kernel computation). -/
theorem masks_420 :
    (((tabX.zip tabZ).drop 420).take 60).map (fun e => masks e.1.2 e.2.2) =
      (maskData.drop 420).take 60 := by
  decide +kernel

/-- The masks of the locations from `480` (kernel computation). -/
theorem masks_480 :
    (((tabX.zip tabZ).drop 480).take 60).map (fun e => masks e.1.2 e.2.2) =
      (maskData.drop 480).take 60 := by
  decide +kernel

/-- The masks of the locations from `540` (kernel computation). -/
theorem masks_540 :
    ((tabX.zip tabZ).drop 540).map (fun e => masks e.1.2 e.2.2) = maskData.drop 540 := by
  decide +kernel

/-- **The masks of the locations**. -/
theorem maskList_eq : maskList = maskData := by
  have h :=
    map_drop_chain (a := 0) (m := 60) (map_drop_chain (a := 60) (m := 60) (map_drop_chain (a :=
      120) (m := 60) (map_drop_chain (a := 180) (m := 60) (map_drop_chain (a := 240) (m := 60)
      (map_drop_chain (a := 300) (m := 60) (map_drop_chain (a := 360) (m := 60) (map_drop_chain (a
      := 420) (m := 60) (map_drop_chain (a := 480) (m := 60) (masks_540) masks_480) masks_420)
      masks_360) masks_300) masks_240) masks_180) masks_120) masks_60) masks_0
  simp only [List.drop_zero] at h
  rw [maskList, sweepX_eq, sweepZ_eq]
  exact h

/-- No single location passes the mask test (kernel computation). -/
theorem singles : (maskData.all fun x => !maskTest x x) = true := by
  decide +kernel

/-- The pairs passing the mask test with their first location from `0` (kernel
computation). -/
theorem pairs_0 : headCount maskTest 65 (maskData.drop 0) = 6953 := by
  decide +kernel

/-- The pairs passing the mask test with their first location from `65` (kernel
computation). -/
theorem pairs_65 : headCount maskTest 75 (maskData.drop 65) = 10645 := by
  decide +kernel

/-- The pairs passing the mask test with their first location from `140` (kernel
computation). -/
theorem pairs_140 : headCount maskTest 90 (maskData.drop 140) = 6936 := by
  decide +kernel

/-- The pairs passing the mask test with their first location from `230` (kernel
computation). -/
theorem pairs_230 : headCount maskTest 124 (maskData.drop 230) = 6841 := by
  decide +kernel

/-- The pairs passing the mask test with their first location from `354` (kernel
computation). -/
theorem pairs_354 : pairCount maskTest (maskData.drop 354) = 3860 := by
  decide +kernel

/-- **The number of pairs passing the mask test**. -/
theorem pairs_eq : pairCount maskTest maskData = 35235 := by
  have h :=
    pairCount_drop_chain (a := 0) (m := 65) (pairCount_drop_chain (a := 65) (m := 75)
      (pairCount_drop_chain (a := 140) (m := 90) (pairCount_drop_chain (a := 230) (m := 124)
      (pairs_354) pairs_230) pairs_140) pairs_65) pairs_0
  simp only [List.drop_zero] at h
  exact h

end CNOTCert

open CNOTCert in
/-- **The certificate of the count of malignant pairs of the AGP `CNOT` exRec holds.** -/
theorem check_eq_true : check = true := by
  simp only [check, inputsOK, membersOK, sigsOf, sweepX_eq, sweepZ_eq, maskList_eq, inX, inZ,
    memX_eq, memZ_eq, singles, pairs_eq, Bool.and_self, beq_self_eq_true]

end AGP

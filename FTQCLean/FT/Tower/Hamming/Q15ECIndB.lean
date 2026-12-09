/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.Q15ECIndA

/-!
# The encoded input of error correction of `Q_4`, second half

The generators `64` to `111` of the initial tableau `Q15.ecT0` of error correction of the
`[[15, 7, 3]]` quantum Hamming code `Q_4` fix the encoded input, decided by the kernel on three
slices; with `FTQCLean.FT.Tower.Hamming.Q15ECIndA` the whole tableau does (`Q15.indOK_ec`;
Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.4).

## Main statements

* `FTQCLean.Tower.Hamming.Q15.indOK_ec`: the initial tableau fixes the encoded input.
-/

set_option Elab.async false

namespace FTQCLean.Tower.Hamming.Q15

open Reflect CSS.Numbering _root_.FTQCLean.Tower.Hamming.Gadgets

set_option maxRecDepth 100000 in
/-- The generators `64` to `79` of the initial tableau fix the input. -/
theorem ind4 : indOK (wnum.eposR 7) ecH ((ecT0.drop 64).take 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The generators `80` to `95` of the initial tableau fix the input. -/
theorem ind5 : indOK (wnum.eposR 7) ecH ((ecT0.drop 80).take 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The generators `96` to `111` of the initial tableau fix the input. -/
theorem ind6 : indOK (wnum.eposR 7) ecH (ecT0.drop 96) = true := by
  decide +kernel

/-- **The initial tableau of error correction fixes the encoded input.** -/
theorem indOK_ec : indOK (wnum.eposR 7) ecH ecT0 = true := by
  show (ecT0.drop 0).all (fun m => indCheck (wnum.eposR 7) ecH m (indSearch ecH m)) = true
  refine all_drop_step _ _ (n := 16) ind0 ?_
  refine all_drop_step _ _ (n := 16) ind1 ?_
  refine all_drop_step _ _ (n := 16) ind2 ?_
  refine all_drop_step _ _ (n := 16) ind3 ?_
  refine all_drop_step _ _ (n := 16) ind4 ?_
  refine all_drop_step _ _ (n := 16) ind5 ?_
  exact ind6

end FTQCLean.Tower.Hamming.Q15

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.OneBlockExRecs

/-!
# The count certificates of the measurement exRecs

The certificates `AGP.OneBlock.Spec.check` of the `Z`-measurement and `X`-measurement exRecs
(`AGP.OneBlock.measSpec`), each evaluated by the kernel in one computation, and the counts of
malignant pairs that they give.

## Main statements

* `AGP.OneBlock.card_measZ`, `AGP.OneBlock.card_measX`: the counts of malignant pairs.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open Finset

namespace OneBlock

/-- The count certificate of the `Z`-measurement exRec (kernel computation). -/
theorem check_measZ : (measSpec false).check measZSigsX measZSigsZ 367 = true := by
  decide +kernel

/-- The count certificate of the `X`-measurement exRec (kernel computation). -/
theorem check_measX : (measSpec true).check measXSigsX measXSigsZ 493 = true := by
  decide +kernel

open scoped Classical in
/-- **The `Z`-measurement exRec has `367` malignant pairs** of locations among its `149`. -/
theorem card_measZ :
    ((range 149 ×ˢ range 149).filter fun q =>
      q.1 < q.2 ∧ (measSpec false).IsMalignant {q.1, q.2}).card = 367 := by
  have h := Spec.card_malignantPairs (struct_meas false) check_measZ
  rwa [n_measSpec] at h

open scoped Classical in
/-- **The `X`-measurement exRec has `493` malignant pairs** of locations among its `149`. -/
theorem card_measX :
    ((range 149 ×ˢ range 149).filter fun q =>
      q.1 < q.2 ∧ (measSpec true).IsMalignant {q.1, q.2}).card = 493 := by
  have h := Spec.card_malignantPairs (struct_meas true) check_measX
  rwa [n_measSpec] at h

end OneBlock

end AGP

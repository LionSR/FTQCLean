/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.OneBlockExRecs

/-!
# The count certificates of the preparation exRecs

The certificates `AGP.OneBlock.Spec.check` of the `|0̄⟩`-preparation and `|+̄⟩`-preparation exRecs
(`AGP.OneBlock.prepSpec`), each evaluated by the kernel in one computation, and the counts of
malignant pairs that they give.

## Main statements

* `AGP.OneBlock.card_prep0`, `AGP.OneBlock.card_prepP`: the counts of malignant pairs.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open Finset

namespace OneBlock

/-- The count certificate of the `|0̄⟩`-preparation exRec (kernel computation). -/
theorem check_prep0 : (prepSpec false).check prep0SigsX prep0SigsZ 2620 = true := by
  decide +kernel

/-- The count certificate of the `|+̄⟩`-preparation exRec (kernel computation). -/
theorem check_prepP : (prepSpec true).check prepPSigsX prepPSigsZ 2368 = true := by
  decide +kernel

open scoped Classical in
/-- **The `|0̄⟩`-preparation exRec has `2 620` malignant pairs** of locations among its `199`. -/
theorem card_prep0 :
    ((range 199 ×ˢ range 199).filter fun q =>
      q.1 < q.2 ∧ (prepSpec false).IsMalignant {q.1, q.2}).card = 2620 := by
  have h := Spec.card_malignantPairs (struct_prep false) check_prep0
  rwa [n_prepSpec] at h

open scoped Classical in
/-- **The `|+̄⟩`-preparation exRec has `2 368` malignant pairs** of locations among its `199`. -/
theorem card_prepP :
    ((range 199 ×ˢ range 199).filter fun q =>
      q.1 < q.2 ∧ (prepSpec true).IsMalignant {q.1, q.2}).card = 2368 := by
  have h := Spec.card_malignantPairs (struct_prep true) check_prepP
  rwa [n_prepSpec] at h

end OneBlock

end AGP

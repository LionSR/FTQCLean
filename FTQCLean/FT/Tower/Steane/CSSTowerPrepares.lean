/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.UnencodePrepares
import FTQCLean.FT.Tower.CSSStateVector

/-!
# The Steane tower of a CSS state prepares the CSS state

The tower of preparation and unencoding with the Steane gadgets on the preparation `cssState V` of
the CSS state of a binary code `V` prepares, at every level, the CSS state `CSSInput.cssRho V`
with the tracking rule of the majority rules (Gottesman, `arXiv:1310.2984v3`, Section 6,
lines 449–502; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, Lemma 5). This is
`Steane.steane_prepares_lev` at the logical circuit `cssState V`, which prepares `cssRho V` with
no correction (`cssState_prepares`).

## Main statements

* `FTQCLean.Tower.Steane.steane_cssState_prepares_lev`: the preparation property at every level.
-/

namespace FTQCLean.Tower.Steane

/-- **The Steane tower of a CSS state prepares the CSS state** (Gottesman `1310.2984v3`,
Section 6, lines 449–502; FGL `1808.03821`, Lemma 5): for every binary code `V` and every level
`ℓ`, preparation and unencoding with the Steane gadgets on the preparation `cssState V` prepares
the CSS state `cssRho V` with the tracking rule `frLev ℓ` of the majority rules `decTrX`,
`decTrZ`. -/
theorem steane_cssState_prepares_lev {R : Type} [Fintype R] [DecidableEq R]
    (V : LinearCode F2 R) (ℓ : ℕ) :
    (steaneUnenc.lev (cssState V) ℓ).Prepares
      (steaneUnenc.frLev (cssState V) decTrX decTrZ ℓ) (CSSInput.cssRho V) :=
  steane_prepares_lev (cssState_wellFormed V) (cssState_out_mem V) (cssState_not_isMeas V)
    (cssState_prepares V) ℓ

end FTQCLean.Tower.Steane

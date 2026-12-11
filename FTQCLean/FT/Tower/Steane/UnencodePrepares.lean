/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodePreparesStep
import FTQCLean.FT.Tower.Steane.UnencodeDecodeState

/-!
# The Steane tower prepares the state of its logical circuit

Preparation and unencoding with the Steane gadgets, the Steane decoding gadget
`Steane.steaneUnenc` and its majority rules prepares, at every level, the state that the logical
circuit prepares (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502 and Figure
`fig:FTprep`; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, Lemma 5): at every record of the
fault-free circuit of level `n`, the state of the output qubits corrected by the tracking rule
`frLev n` is the probability of the record times that state. This is
`Gadgets.Unenc.prepares_lev` with every certificate of the Steane gadgets discharged.

## Main statements

* `FTQCLean.Tower.Steane.steane_prepares_lev`: the preparation property at every level.
-/

namespace FTQCLean.Tower.Steane

/-- **The Steane tower prepares the state of its logical circuit** (Gottesman
`1310.2984v3`, Section 6, lines 449–502; FGL `1808.03821`, Lemma 5): if the logical circuit `X`,
well formed with output qubits that are acted on and never measured, prepares `ρ` with no
correction, then at every level `n` preparation and unencoding with the Steane gadgets and the
decoding gadget `steaneUnenc` prepares `ρ` with the tracking rule `frLev n` of the majority rules
`decTrX`, `decTrZ`. -/
theorem steane_prepares_lev {Out O : Type} [Fintype O] [DecidableEq O] {X : OutCirc Out O}
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h0 : X.Prepares 0 ρ) (n : ℕ) :
    (steaneUnenc.lev X n).Prepares (steaneUnenc.frLev X decTrX decTrZ n) ρ :=
  steaneUnenc.prepares_lev steaneLogical steaneUnenc_isLogicalDecoding_steaneLogical
    steaneCertificate.wellFormed steaneUnenc_isWellFormed X hX hXout hmeas h0 n

end FTQCLean.Tower.Steane

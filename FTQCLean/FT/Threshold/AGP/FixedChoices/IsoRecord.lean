/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.IsoMap
import FTQCLean.FT.Threshold.AGP.FixedChoices.IsoProg
import FTQCLean.FT.Threshold.AGP.FixedChoices.IsoShape

/-!
# The simulation at encoded choices is the simulation at fixed choices: the records

At encoded choices `c'` agreeing with fixed choices `c` of a circuit `D` with selected attempts
(`AGP.Compile.EncCompat`), the record of the simulation `FT(D)` with encoded choices
(`AGP.Compile.ftS`) is the record of the simulation `FT(D^c)` of the circuit `D^c` at the choices
`c` (P. Aliferis, D. Gottesman and J. Preskill, §8.3): the encoded choices have the shape of the
moves, so the record at the choices `c'` is that of `FT(D)` at `c'` without choices
(`CSSTower.SelectCircuit.recordWith_eq_fix`), which is `FT(D^c)` with its sites and qubits
relabelled (`AGP.Compile.ftProg_fix`).

## Main statements

* `AGP.Compile.recordWith_ftS`: **the record of `FT(D)` at the encoded choices is that of
  `FT(D^c)`**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Select Choice)

variable {Out : Type} {D : SelectCircuit Out} {c : Choice D.Q D.L} (hS : D.IsSwitched)
  (hG : D.ChoiceGap) (zf : Lnk D.prog → Bool) {c' : Choice (FQ D.prog) (Site D.prog)}

/-- **The record of `FT(D)` at the encoded choices `c'` is that of `FT(D^c)`**, at the
corresponding site, for the faults and the tape moved along the sites. -/
theorem recordWith_ftS (hc : EncCompat c zf c') (F : Site D.prog → CSSTower.Fault)
    (ω : Site D.prog → Bool) (s : Site D.prog) :
    (ftS D zf).recordWith c' F ω s =
      (ft (D.fix c) (zf ∘ (SelectCircuit.fixLink c hS hG).symm)).record
        (F ∘ (fixSiteEquiv c hS hG).symm) (ω ∘ (fixSiteEquiv c hS hG).symm)
        (fixSiteEquiv c hS hG s) :=
  (congrFun (SelectCircuit.recordWith_eq_fix (ftS D zf) c' (moveShape_ftS zf hS hG) F ω) s).trans
    (CSSTower.Circuit.record_map_symm (C₁ := (ftS D zf).fix c')
      (C₂ := ft (D.fix c) (zf ∘ (SelectCircuit.fixLink c hS hG).symm)) (fixSiteEquiv c hS hG)
      (fixQEquiv c hS hG).injective (ftProg_fix c hS hG zf hc).symm
      (fun t => congrArg (fun o => o.basis) (siteOp_fix c hS hG zf t)) F ω s)

end Compile

end AGP

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTSwitch

/-!
# The aligned `CNOT` exRec of AGP's gadgets with switch locations

The `CNOT` exRec with switch locations (`AGP.OneBlock.cnotSSpec`) in which the EC gadgets of the
target block run in the order of those of the control block: each EC gadget couples its data block
first to the ancilla prepared in `|0̄⟩`, then to the ancilla prepared in `|+̄⟩` (`AGP.ecS` with
`zFirst = true`). AGP draw the EC gadgets of the target block in the mirrored order
(arXiv:quant-ph/0504218, Fig. 11); with the aligned exRec every exRec of a simulation uses EC
gadgets of one order, so that the trailing EC gadget of one exRec is the leading EC gadget of the
next one whatever location follows. It has the features and decisions of `AGP.OneBlock.cnotSSpec`,
so the ancillas are accepted exactly when `AGP.Accepts` holds (`AGP.OneBlock.cnotA_accepts_iff`)
and the rectangle is incorrect exactly when `AGP.Fails` holds (`AGP.OneBlock.cnotA_fails_iff`).

The count of malignant pairs, `49 477` (`AGP.OneBlock.card_cnotA`), is certified in pieces in the
modules `AGP/CNOTAlignedRowsX` to `AGP/CNOTAlignedCount`.

**Scope restriction (switch location):** this is the `CNOT` exRec of AGP's gadgets with a switch
location after every verification, not AGP's circuit.

## Main statements

* `AGP.OneBlock.cnotASpec`: the aligned `CNOT` exRec.
* `AGP.OneBlock.cnotA_fails_iff`, `AGP.OneBlock.cnotA_accepts_iff`: the decisions are AGP's.
* `AGP.OneBlock.struct_cnotA`: the structural facts of its frame circuit.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§7.2.2, 8.1–8.3,
Figs. 7, 11, 12; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.7, §14.7.4.
-/

namespace AGP

namespace OneBlock

/-- **The aligned `CNOT` exRec**: the `CNOT` exRec with switch locations
(`AGP.OneBlock.cnotSSpec`) whose four EC gadgets all couple their data block to the `|0̄⟩` ancilla
first. -/
def cnotASpec : Spec :=
  { cnotSSpec with
    pre := ecS 0 0 true ++ ecS 7 1 true
    post := tr (fun i => Op.cnot i (7 + i)) ++ ecS 0 2 true ++ ecS 7 3 true }

/-- The aligned `CNOT` exRec has `631` locations. -/
theorem n_cnotASpec : cnotASpec.n = 631 := by
  decide +kernel

/-- **The aligned `CNOT` rectangle is incorrect** exactly when AGP's `CNOT` rectangle is incorrect
(`AGP.Fails`): the decoded outputs are not the `CNOT` of the decoded inputs. -/
theorem cnotA_fails_iff (p : Pic) (s : ℕ) : cnotASpec.Fails p s ↔ AGP.Fails p s :=
  cnotS_fails_iff p s

/-- **The ancillas of the aligned `CNOT` exRec are accepted** exactly when AGP's acceptance holds
(`AGP.Accepts`): the four verifier words lie in the simplex code. -/
theorem cnotA_accepts_iff (p : Pic) (s : ℕ) : cnotASpec.Accepts p s ↔ AGP.Accepts p s :=
  cnotS_accepts_iff p s

/-! ### Signatures and structure -/

/-- The signatures of the `X` picture of the aligned `CNOT` exRec. -/
def cnotASigsX : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15, 16, 96, 144, 160, 176, 192, 208, 224, 240, 256, 1536, 2304,
    2560, 2816, 3072, 3328, 3584, 3840, 4096, 24576, 36864, 40960, 45056, 49152, 53248, 57344,
    61440, 131328, 196608, 198912, 327680, 330240, 458752, 461568, 589824, 592896, 720896, 724224,
    787968, 851968, 855552, 983040, 986880, 1114112, 1179648, 2162688, 2359296, 3211264, 3538944,
    4259840, 4718592, 5308416, 5898240, 6356992, 7077888, 7405568, 8257536, 134221824, 142737408,
    201326592, 201363456, 201523200, 285474816, 335544320, 335585280, 335872000, 428212224,
    469762048, 469807104, 470220800, 570949632, 603979776, 604028928, 604569600, 713687040,
    738197504, 738250752, 738918400, 805330944, 856424448, 872415232, 872472576, 873267200,
    999161856, 1006632960, 1006694400, 1007616000, 1140850688, 1207959552, 2214592512, 2415919104,
    3288334336, 3623878656, 4362076160, 4831838208, 5435817984, 6039797760, 6509559808,
    7247757312, 7583301632, 8455716864, 8724152320, 17448304640, 26172456960, 34896609280,
    43620761600, 52344913920, 61069066240]

/-- The signatures of the `Z` picture of the aligned `CNOT` exRec. -/
def cnotASigsZ : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15, 16, 96, 144, 160, 176, 192, 208, 224, 240, 256, 1536, 2304,
    2560, 2816, 3072, 3328, 3584, 3840, 4096, 24576, 36864, 40960, 45056, 49152, 53248, 57344,
    61440, 196608, 327680, 458752, 589824, 720896, 851968, 983040, 1052672, 1114112, 1150976,
    1179648, 2162688, 2203648, 2359296, 3211264, 3256320, 3538944, 4259840, 4308992, 4718592,
    5308416, 5361664, 5898240, 6316032, 6356992, 6414336, 7077888, 7405568, 7467008, 8257536,
    142737408, 142737424, 142737552, 201326592, 201523200, 285474816, 285474976, 335544320,
    335872000, 428212224, 428212400, 469762048, 470220800, 570949632, 570949824, 603979776,
    604569600, 713687040, 713687248, 738197504, 738918400, 856424448, 856424544, 856424672,
    872415232, 873267200, 999161856, 999162096, 1006632960, 1007616000, 1073742080, 1140850688,
    1140852992, 1207959552, 2214592512, 2214595072, 2415919104, 3288334336, 3288337152,
    3623878656, 4362076160, 4362079232, 4831838208, 5435817984, 5435821312, 6039797760,
    6442452480, 6509559808, 6509563392, 7247757312, 7583301632, 7583305472, 8455716864,
    8724152320, 8724152321, 8724152329, 17448304640, 17448304650, 26172456960, 26172456971,
    34896609280, 34896609292, 43620761600, 43620761613, 52344913920, 52344913926, 52344913934,
    61069066240, 61069066255]

/-- The structural facts of the aligned `CNOT` exRec (kernel computation). -/
theorem struct_cnotA : cnotASpec.Struct := by
  decide +kernel

end OneBlock

end AGP

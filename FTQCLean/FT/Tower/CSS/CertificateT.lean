/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Certificate

/-!
# The certificate for `t` errors of the gadgets of a self-dual CSS code

A certificate for `t` errors (`Gadgets.CertificateT t`) of the gadgets of a self-dual CSS code
`C` of distance at least `2 t + 1` (`CSS.certificateT`) from the code-specific checks
`CSS.ChecksT t`. As for `t = 1` (`CSS.certificate`), everything that does not depend on the
preparation and error-correction fragments is proved once, now for every `t`: the transversal
gates (`Gadgets.isBlockGPP_GCP_of_transversal`), the transversal measurements with decoders
correcting `t` errors (`Gadgets.meas_of_decoder`), well-formedness, the logical action, tracking
and the certificate of the fault-free fragments (the fields of `CSS.ChecksCore`, shared with
`CSS.Checks`), and PPP and PCP of the preparations from their fault sets of at most `t`
locations (`Gadgets.isPPP_PCP_of_faultSets`).

What an instance supplies beyond `CSS.ChecksCore`: the distance `2 t + 1`, the decoders
correcting `t` errors on a logical string, ECRP and ECCP of error correction for `t` errors
(proved by `Frag.isFTEC_of_faultSets` or, for syndrome-linear error correction, by
`Frag.isFTEC_of_sigs`), and the fault-set checks of the two preparations.

**Scope restriction:** self-dual CSS codes, as for `CSS.gadgets`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3, Definitions 10.8–10.18, Sections 5.1, 6.4 and 13.1;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9.

## Main definitions

* `FTQCLean.Tower.CSS.ChecksT`: the code-specific part of a certificate for `t` errors.
* `FTQCLean.Tower.CSS.certificateT`: the certificate for `t` errors of the gadgets.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace CSS

open Frag

/-- **The code-specific part of a certificate for `t` errors of the gadgets of a CSS code `C`**:
the checks of `CSS.ChecksCore`, the distance `2 t + 1`, the decoders correcting `t` errors, error
correction for `t` errors, and the fault sets of at most `t` locations of the preparations. -/
structure ChecksT (D : Data) (C : CSSCode D.B) (t : ℕ) extends ChecksCore D C where
  /-- The code has distance at least `2 t + 1`. -/
  dist : C.toStabCode.DistGE (2 * t + 1)
  /-- The decoder of `Z` corrects `t` errors on a logical string. -/
  decZ_dual : ∀ l ∈ C.C_Z.dual, ∀ d : D.B → F2, hammingNorm d ≤ t → D.decZ (l + d) = D.decZ l
  /-- The decoder of `X` corrects `t` errors on a logical string. -/
  decX_dual : ∀ l ∈ C.C_X.dual, ∀ d : D.B → F2, hammingNorm d ≤ t → D.decX (l + d) = D.decX l
  /-- ECRP and ECCP of error correction for `t` errors (`Frag.isFTEC_of_faultSets`,
  `Frag.isFTEC_of_sigs`). -/
  ec : (gadgets D).ecGadget.IsFTEC C.toStabCode.hat t
  /-- A set `S` of at most `t` faults of the preparation of `|0̄⟩` leaves an output that passes the
  `#S`-filter and decodes with `t` errors to the stabilizer space of `|0̄⟩`. -/
  prepZero_faultSets : ∀ S : Finset ((gadgets D).gate .prep0).Loc, #S ≤ t →
    ∀ p, ((gadgets D).gate .prep0).IsFaultSet S p →
      PassesFilter (blockHat 1 C.toStabCode.hat) #S
          ((gadgets D).faultOut .prep0 (((gadgets D).gate .prep0).faultSet S p)) ∧
        Decodes (blockHat 1 (zeroSpace C)) t
          ((gadgets D).faultOut .prep0 (((gadgets D).gate .prep0).faultSet S p)) 0
  /-- A set `S` of at most `t` faults of the preparation of `|+̄⟩` leaves an output that passes the
  `#S`-filter and decodes with `t` errors to the stabilizer space of `|+̄⟩`. -/
  prepPlus_faultSets : ∀ S : Finset ((gadgets D).gate .prepPlus).Loc, #S ≤ t →
    ∀ p, ((gadgets D).gate .prepPlus).IsFaultSet S p →
      PassesFilter (blockHat 1 C.toStabCode.hat) #S
          ((gadgets D).faultOut .prepPlus (((gadgets D).gate .prepPlus).faultSet S p)) ∧
        Decodes (blockHat 1 (plusSpace C)) t
          ((gadgets D).faultOut .prepPlus (((gadgets D).gate .prepPlus).faultSet S p)) 0

/-- The decoders of the measurements correct `t` errors on the normalizer. -/
theorem dec_dualT {D : Data} {C : CSSCode D.B} {t : ℕ} (k : Kind) (hk : k.IsMeas)
    (hZ : ∀ l ∈ C.C_Z.dual, ∀ d : D.B → F2, hammingNorm d ≤ t → D.decZ (l + d) = D.decZ l)
    (hX : ∀ l ∈ C.C_X.dual, ∀ d : D.B → F2, hammingNorm d ≤ t → D.decX (l + d) = D.decX l)
    (l : Symp D.B F2) (hl : l ∈ Symp.dual C.toStabCode.hat) (d : D.B → F2)
    (hd : hammingNorm d ≤ t) : D.dec k (D.part k l + d) = D.dec k (D.part k l) := by
  have hl' := CSSCode.mem_dual_hat_toStabCode.1 hl
  cases k <;> try exact absurd hk id
  · exact hZ _ hl'.1 d hd
  · exact hX _ hl'.2 d hd

namespace ChecksT

variable {D : Data} {C : CSSCode D.B} {t : ℕ} (X : ChecksT D C t)

include X in
/-- **PPP and PCP of the preparations for `t` errors** with the targets `CSS.prepT C`, from their
fault sets (`Gadgets.isPPP_PCP_of_faultSets`). -/
theorem prep (k : Kind) (hk : k.IsPrep) :
    ((gadgets D).prepGadget k).IsPPP (blockHat k.arity C.toStabCode.hat) t ∧
      ((gadgets D).prepGadget k).IsPCP (prepT C k) t := by
  cases k
  case prep0 => exact (gadgets D).isPPP_PCP_of_faultSets _ _ _ t X.prepZero_faultSets
  case prepPlus => exact (gadgets D).isPPP_PCP_of_faultSets _ _ _ t X.prepPlus_faultSets
  all_goals exact absurd hk id

end ChecksT

/-- **The certificate for `t` errors of the gadgets of a self-dual CSS code** (Gottesman,
Theorem 10.4 with Sections 5.1, 6.4 and 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§9): every field on the transversal gates, the measurements, the logical action, tracking and the
preparations is proved generically, for every `t`; the rest comes from the code-specific checks.

**Scope restriction:** self-dual CSS codes. -/
noncomputable def certificateT {D : Data} {C : CSSCode D.B} {t : ℕ} (hC : C.IsSelfDual)
    (X : ChecksT D C t) : (gadgets D).CertificateT t where
  V := C.toStabCode.hat
  w k := colAct (colCircuit D.sPow k)
  T := prepT C
  lx := lxOf X.L
  lz := lzOf X.L
  R := X.R
  Rec := X.Rec
  wellFormed := isWellFormed D X.prepZeroWF X.prepPlusWF X.ecWF
  iso := C.toStabCode.hat_le_dual
  dist := StabCode.distGE_iff_frame.1 X.dist
  ec := X.ec
  gate_transversal := gate_transversal D
  gate_track := gate_track D
  gate_action := gate_action D
  w_V k _ _ e he j := colAct_mem_hat C hC D.sPow k e he j
  w_dual k _ _ e he j := colAct_mem_dual_hat C hC D.sPow k e he j
  prep := X.prep
  str := D.str
  part := D.part
  dec := D.dec
  meas_read := meas_read D
  meas_flip := meas_flip D
  part_le k _ := part_le D k
  dec_V k hk := dec_V D C k hk X.decZ_V X.decX_V
  dec_dual k hk := dec_dualT k hk X.decZ_dual X.decX_dual
  meas_single := meas_single D
  frameLogical := isFrameLogical hC X.L X.L_mem X.sPow_odd X.decZ_logical X.decX_logical
  tracked := X.tracked
  cert := X.cert hC
  cert_R := X.cert_R hC
  cert_Rec := X.cert_Rec hC

end CSS

end FTQCLean.Tower

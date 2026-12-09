/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.CertificateW
import FTQCLean.FT.Tower.Post.PairCheck

/-!
# Postselected certificates of CSS codes from wide checks

The postselected analogue of `CSS.certificateTW`: a CSS code with the gadgets `CSS.gadgets D`,
whose preparation fragments are verified with rejection (Gottesman, Section 13.1;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7), gets a postselected certificate for `t`
errors (`Gadgets.CertificateP`) from

* the wide checks `CSS.ChecksCoreW` (well-formedness, rules, tableau certificates);
* the distance, the decoders, and fault tolerance of error correction, as in `CSS.ChecksTW`;
* an acceptance rule of the preparations that accepts the fault-free branch, and the fault-set
  conditions of the two preparations on their *accepted* fault sets of at most `t` locations.

## Main definitions

* `CSS.ChecksPW D C t`: these data.
* `CSS.certificatePW`: the postselected certificate for `t` errors.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Section 14.5.2, Definitions 10.13 and 10.14; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace CSS

open Frag

/-- **The checks of a postselected certificate of a CSS code for `t` errors** (Gottesman,
Section 13.1 with Definitions 10.13 and 10.14): the wide checks, the distance, the decoders,
fault tolerance of error correction, an acceptance rule of the preparations that accepts the
fault-free branch, and the fault-set conditions of the two preparations on accepted fault sets. -/
structure ChecksPW (D : Data) (C : CSSCode D.B) (t : ℕ) extends ChecksCoreW D C where
  /-- The code has distance at least `2 t + 1`. -/
  dist : C.toStabCode.DistGE (2 * t + 1)
  /-- The decoder of `Z` corrects `t` errors on a logical string. -/
  decZ_dual : ∀ l ∈ C.C_Z.dual, ∀ d : D.B → F2, hammingNorm d ≤ t → D.decZ (l + d) = D.decZ l
  /-- The decoder of `X` corrects `t` errors on a logical string. -/
  decX_dual : ∀ l ∈ C.C_X.dual, ∀ d : D.B → F2, hammingNorm d ≤ t → D.decX (l + d) = D.decX l
  /-- ECRP and ECCP of error correction for `t` errors. -/
  ec : (gadgets D).ecGadget.IsFTEC C.toStabCode.hat t
  /-- The acceptance rule of a preparation, on the flip of its record (Gottesman, Section 13.1). -/
  acc : (k : Kind) → (((gadgets D).gate k).Loc → F2) → Bool
  /-- The fault-free preparation is accepted (Gottesman, Section 14.5.2). -/
  acc_zero : ∀ k, k.IsPrep → acc k 0 = true
  /-- An accepted set `S` of at most `t` faults of the preparation of `|0̄⟩` leaves an output that
  passes the `#S`-filter and decodes with `t` errors to the stabilizer space of `|0̄⟩`. -/
  prepZero_faultSetsPost : ∀ S : Finset ((gadgets D).gate .prep0).Loc, #S ≤ t →
    ∀ p, ((gadgets D).gate .prep0).IsFaultSet S p →
      acc .prep0 (((gadgets D).gate .prep0).flipIn 0 (((gadgets D).gate .prep0).faultSet S p)) =
        true →
      PassesFilter (blockHat 1 C.toStabCode.hat) #S
          ((gadgets D).faultOut .prep0 (((gadgets D).gate .prep0).faultSet S p)) ∧
        Decodes (blockHat 1 (zeroSpace C)) t
          ((gadgets D).faultOut .prep0 (((gadgets D).gate .prep0).faultSet S p)) 0
  /-- An accepted set `S` of at most `t` faults of the preparation of `|+̄⟩` leaves an output that
  passes the `#S`-filter and decodes with `t` errors to the stabilizer space of `|+̄⟩`. -/
  prepPlus_faultSetsPost : ∀ S : Finset ((gadgets D).gate .prepPlus).Loc, #S ≤ t →
    ∀ p, ((gadgets D).gate .prepPlus).IsFaultSet S p →
      acc .prepPlus (((gadgets D).gate .prepPlus).flipIn 0
          (((gadgets D).gate .prepPlus).faultSet S p)) = true →
      PassesFilter (blockHat 1 C.toStabCode.hat) #S
          ((gadgets D).faultOut .prepPlus (((gadgets D).gate .prepPlus).faultSet S p)) ∧
        Decodes (blockHat 1 (plusSpace C)) t
          ((gadgets D).faultOut .prepPlus (((gadgets D).gate .prepPlus).faultSet S p)) 0

namespace ChecksPW

variable {D : Data} {C : CSSCode D.B} {t : ℕ} (X : ChecksPW D C t)

/-- **Postselected PPP and PCP of the preparations for `t` errors** with the targets `CSS.prepT C`,
from their accepted fault sets (`Gadgets.isPPPPost_PCPPost_of_faultSets`). -/
theorem prepPost (k : Kind) (hk : k.IsPrep) :
    ((gadgets D).prepGadget k).IsPPPPost ((gadgets D).BranchAcc X.acc k)
        (blockHat k.arity C.toStabCode.hat) t ∧
      ((gadgets D).prepGadget k).IsPCPPost ((gadgets D).BranchAcc X.acc k) (prepT C k) t := by
  cases k
  case prep0 =>
    exact (gadgets D).isPPPPost_PCPPost_of_faultSets X.acc _ _ _ t X.prepZero_faultSetsPost
  case prepPlus =>
    exact (gadgets D).isPPPPost_PCPPost_of_faultSets X.acc _ _ _ t X.prepPlus_faultSetsPost
  all_goals exact absurd hk id

end ChecksPW

/-- **The postselected certificate of a self-dual CSS code for `t` errors from wide checks**
(Gottesman, Section 13.1 and Section 14.5.2 with Definitions 10.13 and 10.14; the postselected
analogue of `CSS.certificateTW`). -/
noncomputable def certificatePW {D : Data} {C : CSSCode D.B} {t : ℕ} (hC : C.IsSelfDual)
    (X : ChecksPW D C t) : (gadgets D).CertificateP t where
  V := C.toStabCode.hat
  w k := colAct (colCircuit D.sPow k)
  T := prepT C
  lx := lxOf X.L
  lz := lzOf X.L
  R := X.R
  Rec := X.Rec
  acc := X.acc
  acc_zero := X.acc_zero
  wellFormed := isWellFormed D X.prepZeroWF X.prepPlusWF X.ecWF
  iso := C.toStabCode.hat_le_dual
  dist := StabCode.distGE_iff_frame.1 X.dist
  ec := X.ec
  gate_transversal := gate_transversal D
  gate_track := gate_track D
  gate_action := gate_action D
  w_V k _ _ e he j := colAct_mem_hat C hC D.sPow k e he j
  w_dual k _ _ e he j := colAct_mem_dual_hat C hC D.sPow k e he j
  prepPost := X.prepPost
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

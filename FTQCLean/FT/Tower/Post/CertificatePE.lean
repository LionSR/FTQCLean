/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.CertificatePW
import FTQCLean.FT.Tower.Post.FrameEC
import FTQCLean.FT.Tower.Post.Select

/-!
# Certificates with postselected preparations and postselected error correction

Steane error correction with verified ancillas (Gottesman, Section 13.1;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7) prepares its ancillas inside the
error-correction fragment, and satisfies ECRP and ECCP only when these ancillas are accepted.
`Gadgets.CertificatePE t` is `Gadgets.CertificateP t` with the field `ec` replaced by the
postselected property: a set `ecSel` of locations of the error-correction fragment (the verified
ancilla preparations), an acceptance rule `ecAcc` on their faults that accepts the fault-free
ancillas, and ECRP and ECCP on the accepted branches.

* `Gadgets.CertificatePE.isFTPostE`: the gadgets are fault tolerant with postselected
  preparations and postselected error correction (`Gadgets.IsFTPostE`).
* `CSS.ChecksPWE`, `CSS.certificatePWE`: the postselected certificate of a self-dual CSS code
  from wide checks, as `CSS.ChecksPW`, `CSS.certificatePW`, with postselected error correction.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Section 14.5.2, Theorem 10.4, Definitions 10.10–10.18; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 and §9.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets)

/-- **A certificate of a family of gadgets for `t` errors with postselected preparations and
postselected error correction** (Gottesman, Theorem 10.4 with Section 13.1;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9): the fields of
`Gadgets.CertificateP`, with ECRP and ECCP of error correction required only on the branches
whose verified ancillas are accepted.

**Scope restriction:** measurements read by one decoder of the string of the outcomes; gates
that neither prepare nor measure are transversal (as in `Gadgets.CertificateT`). -/
structure CertificatePE (t : ℕ) where
  /-- The stabilizer space of the code (as a space of Pauli frames). -/
  V : Submodule F2 (Symp G.B F2)
  /-- The fault-free action of the gates on the frames of their blocks. -/
  w : (k : Kind) → Symp (Fin k.arity × G.B) F2 →+ Symp (Fin k.arity × G.B) F2
  /-- The frames left by a preparation without faults. -/
  T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)
  /-- The logical `X` operator, as a functional on frames. -/
  lx : Symp G.B F2 →ₗ[F2] F2
  /-- The logical `Z` operator, as a functional on frames. -/
  lz : Symp G.B F2 →ₗ[F2] F2
  /-- The records of the gate fragments on which the rules are additive. -/
  R : (k : Kind) → Set ((G.gate k).Loc → F2)
  /-- The records of the error-correction fragment on which its rule is additive. -/
  Rec : Set (G.ec.Loc → F2)
  /-- The acceptance rule of a preparation fragment, on the flip of its record (Gottesman,
  Section 13.1: trivial syndromes and logical outcomes of the verification). -/
  acc : (k : Kind) → ((G.gate k).Loc → F2) → Bool
  /-- The fault-free preparation is accepted (Gottesman, Section 14.5.2: "the ancilla
  preparation gadget always succeeds when there are no faults in it"). -/
  acc_zero : ∀ k, k.IsPrep → acc k 0 = true
  /-- The gadgets are well formed (`Gadgets.IsWellFormed`). -/
  wellFormed : G.IsWellFormed
  /-- The code is isotropic. -/
  iso : V ≤ Symp.dual V
  /-- The code has distance at least `2 t + 1`. -/
  dist : DistGE V (2 * t + 1)
  /-- The locations of the verified ancilla preparations inside the error-correction fragment
  (Gottesman, Section 13.1). -/
  ecSel : G.ec.Loc → Prop
  /-- The acceptance rule of the verified ancillas of error correction, on their faults
  (Gottesman, Section 13.1: trivial syndromes of the verifications). -/
  ecAcc : ({e // ecSel e} → Symp (G.B ⊕ G.EAnc) F2) → Bool
  /-- The fault-free ancillas are accepted (Gottesman, Section 14.5.2). -/
  ecAcc_zero : ecAcc 0 = true
  /-- **Postselected ECRP and ECCP** of error correction for `t` errors: on the branches whose
  verified ancillas are accepted (Gottesman, Definitions 10.16–10.18 with Section 13.1). -/
  ec : (G.ecGadget.restrict fun φ => ecAcc fun a => φ.val a.val).IsFTEC V t
  /-- The gate fragments are transversal. -/
  gate_transversal : ∀ k, ¬k.IsMeas → ¬k.IsPrep → (G.gate k).IsTransversal
  /-- The rules of the gates track no frame from a record. -/
  gate_track : ∀ k, ¬k.IsMeas → ¬k.IsPrep → ∀ r, G.track k 0 r = 0
  /-- The fault-free action of the gate fragments on frames. -/
  gate_action : ∀ k, ¬k.IsMeas → ¬k.IsPrep →
    ∀ e, restrictInl ((G.gate k).outFrame (extendInl e) 0) = w k e
  /-- The action keeps the stabilizer space of every block. -/
  w_V : ∀ k, ¬k.IsMeas → ¬k.IsPrep →
    ∀ e, (∀ j, blockFrame e j ∈ V) → ∀ j, blockFrame (w k e) j ∈ V
  /-- The action keeps the normalizer of every block. -/
  w_dual : ∀ k, ¬k.IsMeas → ¬k.IsPrep →
    ∀ e, (∀ j, blockFrame e j ∈ Symp.dual V) → ∀ j, blockFrame (w k e) j ∈ Symp.dual V
  /-- **Postselected PPP and PCP** of the preparations for `t` errors (Gottesman, Definitions
  10.13–10.14 on the branches accepted by the verification, Section 13.1). -/
  prepPost : ∀ k, k.IsPrep →
    (G.prepGadget k).IsPPPPost (G.BranchAcc acc k) (blockHat k.arity V) t ∧
      (G.prepGadget k).IsPCPPost (G.BranchAcc acc k) (T k) t
  /-- The string of outcomes of a measurement fragment. -/
  str : (k : Kind) → ((G.gate k).Loc → F2) →+ (G.B → F2)
  /-- The measured part of a frame. -/
  part : Kind → Symp G.B F2 →+ (G.B → F2)
  /-- The decoder of a measurement. -/
  dec : Kind → (G.B → F2) → F2
  /-- The readout decodes the string plus the measured part of the tracked frame. -/
  meas_read : ∀ k, k.IsMeas →
    ∀ f ρ, G.readout k f ρ = dec k (str k ρ + part k (blockFrame f ⟨0, k.arity_pos⟩))
  /-- The fault-free fragment reads the measured part of its input error. -/
  meas_flip : ∀ k, k.IsMeas →
    ∀ e, str k ((G.gate k).flipIn (extendInl e) 0) = part k (blockFrame e ⟨0, k.arity_pos⟩)
  /-- The measured part has weight at most the weight of the frame. -/
  part_le : ∀ k, k.IsMeas → ∀ v, hammingNorm (part k v) ≤ Symp.weight v
  /-- The decoder does not see the stabilizer space. -/
  dec_V : ∀ k, k.IsMeas → ∀ n ∈ V, ∀ u, dec k (part k n + u) = dec k u
  /-- The decoder corrects `t` errors on a logical frame. -/
  dec_dual : ∀ k, k.IsMeas → ∀ l ∈ Symp.dual V, ∀ d, hammingNorm d ≤ t →
    dec k (part k l + d) = dec k (part k l)
  /-- A single fault flips at most one outcome of the string. -/
  meas_single : ∀ k, k.IsMeas → ∀ l p, p ≠ 0 → Symp.support p ⊆ ((G.gate k).op l).support →
    hammingNorm (str k ((G.gate k).flipIn 0 (Pi.single l p))) ≤ 1
  /-- The logical action of the gadgets (`Gadgets.IsFrameLogical`). -/
  frameLogical : G.IsFrameLogical V (fun k => ⇑(w k)) T (fun k ρ l => G.readout k l ρ) lx lz
  /-- The rules track Pauli frames on the records `R` and `Rec` (`Gadgets.IsTracked`). -/
  tracked : G.IsTracked R Rec
  /-- The certificates of the fault-free fragments at frame `0`. -/
  cert : G.TableauCert0
  /-- The detector-consistent records of the gate fragments lie in `R`. -/
  cert_R : ∀ k, cert.R k ⊆ R k
  /-- The detector-consistent records of the error-correction fragment lie in `Rec`. -/
  cert_Rec : cert.Rec ⊆ Rec

namespace CertificatePE

variable {G} {t : ℕ} (Γ : G.CertificatePE t)

/-- The accepted branches of error correction: those whose verified ancillas are accepted. -/
def AccE (φ : G.ec.Branch) : Prop := Γ.ecAcc (fun a => φ.val a.val) = true

/-- The gadgets of a postselected certificate are fault tolerant with postselected preparations
and postselected error correction (Gottesman, Definitions 10.10–10.18 with Section 13.1). -/
theorem isFTPostE :
    G.IsFTPostE t Γ.V (fun k => ⇑(Γ.w k)) Γ.T (fun k ρ l => G.readout k l ρ)
      (G.BranchAcc Γ.acc) Γ.AccE where
  ec := Γ.ec
  gate k hm hp := G.isBlockGPP_GCP_of_transversal k Γ.V t (Γ.gate_transversal k hm hp)
    (Γ.gate_track k hm hp) (Γ.w k) (Γ.gate_action k hm hp) (Γ.w_V k hm hp) (Γ.w_dual k hm hp)
  prepPost := Γ.prepPost
  meas k hk := G.meas_of_decoder Γ.V t k (Γ.str k) (Γ.part k) (Γ.dec k) (Γ.meas_read k hk)
    (Γ.meas_flip k hk) (Γ.part_le k hk) (Γ.dec_V k hk) (Γ.dec_dual k hk) (Γ.meas_single k hk)

end CertificatePE

end Gadgets

namespace CSS

open Frag

/-- **The checks of a postselected certificate of a CSS code for `t` errors with postselected
error correction** (Gottesman, Section 13.1 with Definitions 10.13–10.18): the fields of
`CSS.ChecksPW`, with ECRP and ECCP of error correction on the branches whose verified ancillas,
at the locations `ecSel`, are accepted by `ecAcc`. -/
structure ChecksPWE (D : Data) (C : CSSCode D.B) (t : ℕ) extends ChecksCoreW D C where
  /-- The code has distance at least `2 t + 1`. -/
  dist : C.toStabCode.DistGE (2 * t + 1)
  /-- The decoder of `Z` corrects `t` errors on a logical string. -/
  decZ_dual : ∀ l ∈ C.C_Z.dual, ∀ d : D.B → F2, hammingNorm d ≤ t → D.decZ (l + d) = D.decZ l
  /-- The decoder of `X` corrects `t` errors on a logical string. -/
  decX_dual : ∀ l ∈ C.C_X.dual, ∀ d : D.B → F2, hammingNorm d ≤ t → D.decX (l + d) = D.decX l
  /-- The locations of the verified ancilla preparations of error correction. -/
  ecSel : D.ec.Loc → Prop
  /-- The acceptance rule of the verified ancillas of error correction. -/
  ecAcc : ({e // ecSel e} → Symp (D.B ⊕ D.EAnc) F2) → Bool
  /-- The fault-free ancillas are accepted. -/
  ecAcc_zero : ecAcc 0 = true
  /-- ECRP and ECCP of error correction for `t` errors on the accepted branches. -/
  ec : ((gadgets D).ecGadget.restrict fun φ => ecAcc fun a => φ.val a.val).IsFTEC
    C.toStabCode.hat t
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

namespace ChecksPWE

variable {D : Data} {C : CSSCode D.B} {t : ℕ} (X : ChecksPWE D C t)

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

end ChecksPWE

/-- **The postselected certificate of a self-dual CSS code for `t` errors with postselected error
correction, from wide checks** (Gottesman, Section 13.1 and Section 14.5.2 with
Definitions 10.13–10.18; `CSS.certificatePW` with postselected error correction). -/
noncomputable def certificatePWE {D : Data} {C : CSSCode D.B} {t : ℕ} (hC : C.IsSelfDual)
    (X : ChecksPWE D C t) : (gadgets D).CertificatePE t where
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
  ecSel := X.ecSel
  ecAcc := X.ecAcc
  ecAcc_zero := X.ecAcc_zero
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

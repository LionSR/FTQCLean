/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CertificateT

/-!
# Certificates of concatenated gadgets

A certificate of a family of gadgets (`Gadgets.Certificate`) bundles the data of the threshold
theorem for concatenated gadgets (the stabilizer space `V` of the code, the fault-free action of
the gates, the logical operators, the records on which the frame rules are additive) with the
checks the generic layer reduces the hypotheses to:

* error correction: the single-fault reduction of ECRP and ECCP (`Frag.isFTEC_of_single`), with a
  set of syndrome representatives;
* gates that neither prepare nor measure: transversality, a rule that tracks no frame from a
  record, and the fault-free action keeping the stabilizer space and the normalizer
  (`Gadgets.isBlockGPP_GCP_of_transversal`);
* measurements: a decoder correcting one error that reads a string of outcomes plus the measured
  part of the tracked frame, and single faults flipping at most one outcome of the string
  (`Gadgets.meas_of_decoder`);
* the fault-free fragments: certificates at frame `0` (`Gadgets.TableauCert0`).

From a certificate, the gadgets are fault tolerant (`Gadgets.Certificate.isFT`) and the tower of
concatenated circuits tolerates every rate below `1 / C(A, 2)`, with `A` the size of the largest
extended rectangle (`Gadgets.Certificate.toleratesRate`). The certificate is the front end for
`t = 1` of the certificate for `t` errors (`Gadgets.CertificateT`): it produces a
`CertificateT 1` (`Gadgets.Certificate.toCertificateT`), with error correction from single faults
in place of fault sets, and its theorems are those of `CertificateT` at `t = 1`.

The fields `wellFormed`, `prep`, `frameLogical` and `tracked` are the hypotheses
`Gadgets.IsWellFormed`, the field `Gadgets.IsFT.prep`, `Gadgets.IsFrameLogical` and
`Gadgets.IsTracked` unchanged. Well-formedness is decidable for given fragments and is discharged
by a kernel check in an instance; the other three quantify over all errors, frames or records of
an unbounded parameter type and are not decidable as stated; an instance proves them through the
generic reductions (`Gadgets.isPPP_PCP_of_single`, `Gadgets.isTracked_synRecords`) and finite
checks. The remaining fields quantify over all faults or all errors on a block and are proved in
an instance by finite checks.

**Scope restriction:** `t = 1` (a code correcting one error, extended rectangles with at most two
faults), measurements of a single block read through one decoder, and gates other than
preparations and measurements that are transversal.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3, Definitions 10.10–10.18 (the properties of the gadgets) and Section 13.1;
Aliferis–Gottesman–Preskill, quant-ph/0504218, §3–§5.

## Main definitions

* `FTQCLean.Tower.Gadgets.Certificate`: a certificate of a family of gadgets.
* `FTQCLean.Tower.Gadgets.Certificate.toCertificateT`: the certificate for `t = 1` errors.

## Main statements

* `FTQCLean.Tower.Gadgets.Certificate.isFT`: the gadgets are fault tolerant.
* `FTQCLean.Tower.Gadgets.Certificate.toleratesRate`: the threshold theorem.
* `FTQCLean.Tower.Gadgets.Certificate.totalVariationDistance_out_ideal_le`: the accuracy at
  level `l`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Gadgets

/-- **A certificate of a family of gadgets** for the threshold theorem with `t = 1` (Gottesman,
Theorem 10.4): the data of `Gadgets.toleratesRate_iterate_of_tableauCert0` and the reduced checks
of fault tolerance. The ideal outcome of a measurement is the readout of the logical frame on
the record `0`.

**Scope restriction:** `t = 1`; measurements read by one decoder of the string of the outcomes;
gates that neither prepare nor measure are transversal. -/
structure Certificate (G : Gadgets) where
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
  /-- The gadgets are well formed (`Gadgets.IsWellFormed`). -/
  wellFormed : G.IsWellFormed
  /-- The code is isotropic. -/
  iso : V ≤ Symp.dual V
  /-- The code has distance at least three. -/
  dist : DistGE V 3
  /-- The error-correction fragment leaves its input unchanged without faults. -/
  ec_in : ∀ e, restrictInl (G.ec.outFrame (extendInl e) 0) = e
  /-- The rule of error correction does not see the flip of an element of the normalizer. -/
  ec_shift : ∀ n ∈ Symp.dual V, ∀ ρ, G.ecTrack 0 (G.ec.flipIn (extendInl n) 0 + ρ) = G.ecTrack 0 ρ
  /-- The index type of the syndrome representatives. -/
  S : Type
  /-- The syndrome representatives. -/
  rep : S → Symp G.B F2
  /-- Every error is a representative up to the normalizer. -/
  rep_spec : ∀ e, ∃ s, e + rep s ∈ Symp.dual V
  /-- ECRP without fault, on the representatives. -/
  ec_rp0 : ∀ s, PassesFilter V 0 (G.ec.ecOut (G.ecTrack 0) (rep s) 0)
  /-- ECRP with one fault, on the representatives. -/
  ec_rp1 : ∀ s l p, p ≠ 0 → Symp.support p ⊆ (G.ec.op l).support →
    PassesFilter V 1 (G.ec.ecOut (G.ecTrack 0) (rep s) (Pi.single l p))
  /-- ECCP without fault, on the errors of weight at most one. -/
  ec_cp0 : ∀ f, Symp.weight f ≤ 1 →
    ∃ g, Symp.weight g ≤ 1 ∧ G.ec.ecOut (G.ecTrack 0) f 0 + g ∈ V
  /-- ECCP with one fault and no input error. -/
  ec_cp1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ (G.ec.op l).support →
    ∃ g, Symp.weight g ≤ 1 ∧ G.ec.ecOut (G.ecTrack 0) 0 (Pi.single l p) + g ∈ V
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
  /-- PPP and PCP of the preparations (`Gadgets.IsFT.prep`). -/
  prep : ∀ k, k.IsPrep →
    (G.prepGadget k).IsPPP (blockHat k.arity V) 1 ∧ (G.prepGadget k).IsPCP (T k) 1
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
  /-- The decoder corrects one error on a logical frame. -/
  dec_dual : ∀ k, k.IsMeas → ∀ l ∈ Symp.dual V, ∀ d, hammingNorm d ≤ 1 →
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

namespace Certificate

variable {G : Gadgets} (Γ : G.Certificate)
include Γ

/-- **The certificate for `t = 1` errors of a certificate** (`Gadgets.CertificateT 1`): error
correction from single faults (`Frag.isFTEC_of_single`, the case `t = 1` of
`Frag.isFTEC_of_faultSets`); every other field is a field of `Γ`. -/
def toCertificateT : G.CertificateT 1 where
  V := Γ.V
  w := Γ.w
  T := Γ.T
  lx := Γ.lx
  lz := Γ.lz
  R := Γ.R
  Rec := Γ.Rec
  wellFormed := Γ.wellFormed
  iso := Γ.iso
  dist := Γ.dist
  ec := Frag.isFTEC_of_single Γ.iso Γ.ec_in Γ.ec_shift Γ.rep Γ.rep_spec Γ.ec_rp0 Γ.ec_rp1
    Γ.ec_cp0 Γ.ec_cp1
  gate_transversal := Γ.gate_transversal
  gate_track := Γ.gate_track
  gate_action := Γ.gate_action
  w_V := Γ.w_V
  w_dual := Γ.w_dual
  prep := Γ.prep
  str := Γ.str
  part := Γ.part
  dec := Γ.dec
  meas_read := Γ.meas_read
  meas_flip := Γ.meas_flip
  part_le := Γ.part_le
  dec_V := Γ.dec_V
  dec_dual := Γ.dec_dual
  meas_single := Γ.meas_single
  frameLogical := Γ.frameLogical
  tracked := Γ.tracked
  cert := Γ.cert
  cert_R := Γ.cert_R
  cert_Rec := Γ.cert_Rec

/-- **The gadgets of a certificate are fault tolerant** (Gottesman, Definitions 10.10–10.18,
`t = 1`): `Gadgets.CertificateT.isFT` of `Gadgets.Certificate.toCertificateT`. -/
theorem isFT : G.IsFT 1 Γ.V (fun k => ⇑(Γ.w k)) Γ.T (fun k ρ l => G.readout k l ρ) :=
  Γ.toCertificateT.isFT

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The threshold theorem from a certificate** (Gottesman, Theorem 10.4, `t = 1`): for every
well-formed circuit `C₀`, the tower `k ↦ pauliModel (G.compile^[k] C₀)` tolerates every rate
`0 ≤ p < 1 / C(A, 2)` of adversarial local stochastic Pauli noise, with `A` the size of the
largest extended rectangle (`Gadgets.exRecBound`).

This is `Gadgets.CertificateT.toleratesRate` at `t = 1`.

**Scope restriction:** `t = 1`, as for `Gadgets.Certificate`. -/
theorem toleratesRate (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose 2 : ℝ) * p < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  Γ.toCertificateT.toleratesRate C₀ hC₀ hp (by simpa using hθ)

/-- **The accuracy of the level `l` of the tower from a certificate** (Gottesman, Theorem 10.4
and eq. (14.57), `t = 1`): for `0 ≤ p` with `C(A, 2) p ≤ 1`, any adversarial local stochastic
Pauli noise of rates at most `p` on the level `l` circuit gives an output distribution within
`|C₀| p (C(A, 2) p) ^ (2 ^ l - 1)` of the ideal output distribution of `C₀`.

**Scope restriction:** `t = 1`, as for `Gadgets.Certificate`. -/
theorem totalVariationDistance_out_ideal_le (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ}
    (hp : 0 ≤ p) (hθ : (G.exRecBound.choose 2 : ℝ) * p ≤ 1) (l : ℕ)
    (ν : AdvNoise (pauliModel (G.compile^[l] C₀)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.frag.Loc * (p * ((G.exRecBound.choose 2 : ℝ) * p) ^ (2 ^ l - 1)) :=
  totalVariationDistance_out_ideal_le_iterate_of_tableauCert0_one Γ.wellFormed Γ.isFT Γ.dist
    Γ.frameLogical Γ.tracked Γ.cert Γ.cert_R Γ.cert_Rec C₀ hC₀ hp hθ l ν hν

end Certificate

end FTQCLean.Tower.Gadgets

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.NoiselessTableau
import FTQCLean.FT.Tower.Register.NoiselessCertificate

/-!
# Certificates of register gadgets from tableau certificates at frame `0`

`RGadgets.RLogicalCertT` carries logical register gadgets (`RGadgets.IsLogical`) and the support
of their junk states (`RGadgets.IsLogical.SupportedIn`) as fields. This file replaces them by
certificates of the single fragments at frame `0` (`RGadgets.RTableauCert0`) and the inclusion of
their detector-consistent records in the records of additivity: a *tableau certificate of
register gadgets* (`RGadgets.RTableauCertT`) has the code-level and frame fields of
`RGadgets.RLogicalCertT`, and `cert`, `cert_R`, `cert_Rec` in place of `logical` and
`supported`. For a nonempty set of logical qubits it gives a certificate from logical register
gadgets (`RGadgets.RTableauCertT.toRLogicalCertT`): the frame laws follow from tracking on every
lane (`RGadgets.frameLaws_of_tracked`), the gadgets are logical by
`RGadgets.RTableauCert0.isLogical`, and their junk states are supported on the records of
additivity by `RGadgets.RTableauCert0.supportedIn_of`. Hence the lane hypotheses of fault
tolerance (`RGadgets.RTableauCertT.isLaneFT`) and the threshold of the register tower
(`RGadgets.RTableauCertT.exists_level`).

Source: Yamasaki–Koashi, arXiv:2207.08826v3, Lemma `lem:threshold` and Theorem
`general_logical_error_rate` for the gadgets of `Q_{r_l}` on registers of `K_{r_l}` logical
qubits; Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3 and §9.

## Main definitions

* `FTQCLean.Tower.RGadgets.RTableauCertT`: a tableau certificate of register gadgets for `t`
  errors.

## Main statements

* `FTQCLean.Tower.RGadgets.RTableauCertT.toRLogicalCertT`: the certificate from logical register
  gadgets.
* `FTQCLean.Tower.RGadgets.RTableauCertT.isLaneFT`: the lane hypotheses of fault tolerance.
* `FTQCLean.Tower.RGadgets.RTableauCertT.exists_level`: the threshold of the register tower.
-/

open Finset PauliFrame

set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

namespace RGadgets

/-- **A tableau certificate of register gadgets for `t` errors** (Yamasaki–Koashi,
arXiv:2207.08826v3, Lemma `lem:threshold` for the gadgets of `Q_{r_l}` on `K_{r_l}` logical
qubits; Gottesman, Theorem 10.4): the fields of `RGadgets.RLogicalCertT` other than `logical`
and `supported`, with certificates of the fault-free fragments at frame `0` and the inclusion of
their detector-consistent records in the records of additivity in their place. Every field is a
statement about the code or about one fragment. -/
structure RTableauCertT {μ : Type} [Fintype μ] [DecidableEq μ] (G : RGadgets μ) (t : ℕ) where
  /-- The stabilizer space of the code (as a space of Pauli frames). -/
  V : Submodule F2 (Symp G.toGadgets.B F2)
  /-- The fault-free action of the gates on the frames of their blocks. -/
  w : (k : Kind) → Symp (Fin k.arity × G.toGadgets.B) F2 →+ Symp (Fin k.arity × G.toGadgets.B) F2
  /-- The frames left by a preparation without faults. -/
  T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.toGadgets.B) F2)
  /-- The logical `X` operator of every logical qubit, as a functional on frames. -/
  lx : μ → Symp G.toGadgets.B F2 →ₗ[F2] F2
  /-- The logical `Z` operator of every logical qubit, as a functional on frames. -/
  lz : μ → Symp G.toGadgets.B F2 →ₗ[F2] F2
  /-- The records of the gate fragments on which the rules are additive. -/
  R : (k : Kind) → Set ((G.toGadgets.gate k).Loc → F2)
  /-- The records of the error-correction fragment on which its rule is additive. -/
  Rec : Set (G.toGadgets.ec.Loc → F2)
  /-- The gadgets are well formed. -/
  wellFormed : G.toGadgets.IsWellFormed
  /-- The code has distance at least `2 t + 1`. -/
  dist : DistGE V (2 * t + 1)
  /-- ECRP and ECCP of error correction for `t` errors. -/
  ec : G.toGadgets.ecGadget.IsFTEC V t
  /-- The gate fragments are transversal. -/
  gate_transversal : ∀ k, ¬k.IsMeas → ¬k.IsPrep → (G.toGadgets.gate k).IsTransversal
  /-- The rules of the gates track no frame from a record. -/
  gate_track : ∀ k, ¬k.IsMeas → ¬k.IsPrep → ∀ r, G.toGadgets.track k 0 r = 0
  /-- The fault-free action of the gate fragments on frames. -/
  gate_action : ∀ k, ¬k.IsMeas → ¬k.IsPrep →
    ∀ e, restrictInl ((G.toGadgets.gate k).outFrame (extendInl e) 0) = w k e
  /-- The action keeps the stabilizer space of every block. -/
  w_V : ∀ k, ¬k.IsMeas → ¬k.IsPrep →
    ∀ e, (∀ j, blockFrame e j ∈ V) → ∀ j, blockFrame (w k e) j ∈ V
  /-- The action keeps the normalizer of every block. -/
  w_dual : ∀ k, ¬k.IsMeas → ¬k.IsPrep →
    ∀ e, (∀ j, blockFrame e j ∈ Symp.dual V) → ∀ j, blockFrame (w k e) j ∈ Symp.dual V
  /-- PPP and PCP of the preparations for `t` errors. -/
  prep : ∀ k, k.IsPrep →
    (G.toGadgets.prepGadget k).IsPPP (blockHat k.arity V) t ∧
      (G.toGadgets.prepGadget k).IsPCP (T k) t
  /-- The string of outcomes of a measurement fragment. -/
  str : (k : Kind) → ((G.toGadgets.gate k).Loc → F2) →+ (G.toGadgets.B → F2)
  /-- The measured part of a frame. -/
  part : Kind → Symp G.toGadgets.B F2 →+ (G.toGadgets.B → F2)
  /-- The decoder of every logical outcome of a measurement. -/
  dec : μ → Kind → (G.toGadgets.B → F2) → F2
  /-- The readout of every logical qubit decodes the string plus the measured part of the
  tracked frame. -/
  meas_read : ∀ a k, k.IsMeas →
    ∀ f ρ, G.lread k f ρ a = dec a k (str k ρ + part k (blockFrame f ⟨0, k.arity_pos⟩))
  /-- The fault-free fragment reads the measured part of its input error. -/
  meas_flip : ∀ k, k.IsMeas →
    ∀ e, str k ((G.toGadgets.gate k).flipIn (extendInl e) 0) =
      part k (blockFrame e ⟨0, k.arity_pos⟩)
  /-- The measured part has weight at most the weight of the frame. -/
  part_le : ∀ k, k.IsMeas → ∀ v, hammingNorm (part k v) ≤ Symp.weight v
  /-- The decoders do not see the stabilizer space. -/
  dec_V : ∀ a k, k.IsMeas → ∀ n ∈ V, ∀ u, dec a k (part k n + u) = dec a k u
  /-- The decoders correct `t` errors on a logical frame. -/
  dec_dual : ∀ a k, k.IsMeas → ∀ l ∈ Symp.dual V, ∀ d, hammingNorm d ≤ t →
    dec a k (part k l + d) = dec a k (part k l)
  /-- A single fault flips at most one outcome of the string. -/
  meas_single : ∀ k, k.IsMeas → ∀ l p, p ≠ 0 →
    Symp.support p ⊆ ((G.toGadgets.gate k).op l).support →
      hammingNorm (str k ((G.toGadgets.gate k).flipIn 0 (Pi.single l p))) ≤ 1
  /-- The logical action of the gadgets on every logical qubit. -/
  frameLogical : ∀ a, (G.lane a).IsFrameLogical V (fun k => ⇑(w k)) T
    (fun k ρ l => G.lread k l ρ a) (lx a) (lz a)
  /-- The rules track Pauli frames on the records `R` and `Rec`, for the readout of every
  logical qubit. -/
  tracked : ∀ a, (G.lane a).IsTracked R Rec
  /-- The certificates of the fault-free fragments at frame `0`. -/
  cert : G.RTableauCert0
  /-- The detector-consistent records of the gate fragments lie in `R`. -/
  cert_R : ∀ k, cert.R k ⊆ R k
  /-- The detector-consistent records of the error-correction fragment lie in `Rec`. -/
  cert_Rec : cert.Rec ⊆ Rec

namespace RTableauCertT

variable {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ] {G : RGadgets μ} {t : ℕ}
  (Γ : G.RTableauCertT t)

/-- **The certificate from logical register gadgets of a tableau certificate**, for a nonempty
set of logical qubits: the gadgets are logical (`RGadgets.RTableauCert0.isLogical`) and their
junk states are supported on the records of additivity (`RGadgets.RTableauCert0.supportedIn_of`),
the frame laws following from tracking on every lane (Aliferis–Gottesman–Preskill, §3, for the
gadgets of Yamasaki–Koashi, arXiv:2207.08826v3, on registers). -/
noncomputable def toRLogicalCertT : G.RLogicalCertT t where
  V := Γ.V
  w := Γ.w
  T := Γ.T
  lx := Γ.lx
  lz := Γ.lz
  R := Γ.R
  Rec := Γ.Rec
  wellFormed := Γ.wellFormed
  dist := Γ.dist
  ec := Γ.ec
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
  logical := Γ.cert.isLogical (frameLaws_of_tracked G Γ.tracked)
  supported := Γ.cert.supportedIn_of (frameLaws_of_tracked G Γ.tracked) Γ.R Γ.Rec Γ.cert_R
    Γ.cert_Rec

include Γ in
/-- **A tableau certificate of register gadgets gives the lane hypotheses of fault tolerance**
(Yamasaki–Koashi, arXiv:2207.08826v3, Lemma `lem:threshold` on registers). -/
theorem isLaneFT : G.IsLaneFT t := Γ.toRLogicalCertT.isLaneFT

end RTableauCertT

/-- **The threshold of the register tower from tableau certificates of register gadgets**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` and the threshold
`p_th = 2^{-2 α}`): `RGadgets.RLogicalCertT.exists_level` with the logical register gadgets and
the support of their junk states derived from certificates of the single fragments at frame
`0`. -/
theorem RTableauCertT.exists_level {μ : ℕ → Type} [∀ l, Fintype (μ l)]
    [∀ l, DecidableEq (μ l)] [∀ l, Nonempty (μ l)] {Out : Type} [Fintype Out] [DecidableEq Out]
    {I : Type*} [Fintype I] {G : ∀ l, RGadgets (μ l)} (Γ : ∀ l, (G (l + 1)).RTableauCertT 1)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ l, ((G (l + 1)).toGadgets.exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ)))
    {p : ℝ} (hp : 0 ≤ p) (hpth : p < (2 : ℝ) ^ (-(2 * α))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes μ L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T → ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I,
        (∀ l, ν.rate l ≤ p) → totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤ ε :=
  RLogicalCertT.exists_level (fun l => (Γ l).toRLogicalCertT) hα0 hα hp hpth T hε

end RGadgets

end FTQCLean.Tower

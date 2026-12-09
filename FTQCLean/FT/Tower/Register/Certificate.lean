/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.Lanes
import FTQCLean.FT.Tower.Register.Tower
import FTQCLean.FT.Tower.CertificateT

/-!
# Certificates of register gadgets

A certificate of register gadgets for `t` errors (`RGadgets.RCertificateT`) is the register
analogue of `Gadgets.CertificateT`: the code-level data and checks (the stabilizer space, its
distance, fault-tolerant error correction and preparations, transversal gates, the string and
measured part of a measurement) are shared by all the logical qubits `μ` of a block, and the
logical data (the logical operators `lx a`, `lz a`, the decoder of each logical outcome, the
logical action of the gadgets and the tracking of the readout) are given for every logical qubit
`a : μ`. From a certificate, every lane of the gadgets is fault tolerant for `t` errors
(`RGadgets.RCertificateT.isFT`), and the gadgets satisfy the lane hypotheses of fault tolerance
(`RGadgets.RCertificateT.isLaneFT`), so that one level of encoding reduces the rate per register
location (`RGadgets.RCertificateT.levelReduces`) and the register tower has the accuracy of
Yamasaki–Koashi (`RGadgets.RCertificateT.totalVariationDistance_out_ideal_le`).

**Scope restriction (noiseless simulation of a register):** the frame half of the lane
hypotheses is derived from the frame checks, lane by lane (`RGadgets.frame_of_lanes`). The
noiseless half (the noiseless decoded record law of a block is the product of the logical record
laws of its `μ` logical qubits, and the fault-free records lie in the records on which the
frame rules are additive) is a field of the certificate: the noiseless simulation of the
library (`Gadgets.IsLogical`, `Gadgets.TableauCert0`) encodes one logical qubit per block.
Documented in `docs/paper-gaps/yamasaki_koashi_registers.tex`.

Source: Yamasaki–Koashi, arXiv:2207.08826v3, Section `sec:constant_overhead` (the gadgets of
`Q_{r_l}` acting on registers of `K_{r_l}` logical qubits, Lemma `lem:threshold` and Theorem
`general_logical_error_rate` for `t = 1`); Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Theorem 10.4 and Definitions 10.10–10.18; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §9.

## Main definitions

* `FTQCLean.Tower.RGadgets.RCertificateT`: a certificate of register gadgets for `t` errors.

## Main statements

* `FTQCLean.Tower.RGadgets.RCertificateT.isFT`: every lane is fault tolerant for `t` errors.
* `FTQCLean.Tower.RGadgets.RCertificateT.isLaneFT`: the lane hypotheses of fault tolerance.
* `FTQCLean.Tower.RGadgets.isLaneFT_of_certificateT`: the lane hypotheses from certificates of
  the lanes and the noiseless simulation of a register.
* `FTQCLean.Tower.RGadgets.RCertificateT.levelReduces`: the level reduction of one level.
* `FTQCLean.Tower.RGadgets.RCertificateT.totalVariationDistance_out_ideal_le`: the accuracy of
  the register tower with exponentially growing exRec constants.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace RGadgets

/-- **A certificate of register gadgets for `t` errors** (Yamasaki–Koashi, arXiv:2207.08826v3,
Lemma `lem:threshold` for the gadgets of `Q_{r_l}` on `K_{r_l}` logical qubits; Gottesman,
Theorem 10.4): the fields of `Gadgets.CertificateT` with the logical data indexed by the logical
qubits `a : μ` of a block, and, in place of the fault-free tableau certificate of one logical
qubit, the noiseless simulation of a register (`law`, `support`).

**Scope restriction (noiseless simulation of a register):** the fields `law` and `support` are
hypotheses; see `docs/paper-gaps/yamasaki_koashi_registers.tex`. -/
structure RCertificateT {μ : Type} [Fintype μ] (G : RGadgets μ) (t : ℕ) where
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
  /-- **Noiseless simulation of a register**: the noiseless decoded record law of a block is the
  product of the logical record laws of its logical qubits (Yamasaki–Koashi,
  arXiv:2207.08826v3, the encoded gadgets of `Q_{r_l}` simulate the logical circuit on the
  `K_{r_l}` registers). -/
  law : ∀ {κ Out : Type} (C : RCirc (μ × κ) Out), C.frag.WellFormed →
    ∀ s₀ : μ → C.Loc → F2, ∑ s₁ with G.decodeLane C s₁ = s₀,
      (G.toGadgets.encFrag C.base).recLaw s₁ = ∏ a, C.frag.recLaw (s₀ a)
  /-- **The fault-free records lie in the records of additivity** (the support condition of
  `Gadgets.SupportedIn`, for registers). -/
  support : ∀ {κ Out : Type} (C : RCirc (μ × κ) Out), C.frag.WellFormed →
    ∀ s₁, (G.toGadgets.encFrag C.base).recLaw s₁ ≠ 0 → G.toGadgets.RecordsIdeal R Rec C.base s₁

namespace RCertificateT

variable {μ : Type} [Fintype μ] {G : RGadgets μ} {t : ℕ} (Γ : G.RCertificateT t)
include Γ

/-- **Every lane of a certified register gadget set is fault tolerant for `t` errors**
(Gottesman, Definitions 10.10–10.18, for the readout of each logical qubit of the block). -/
theorem isFT (a : μ) :
    (G.lane a).IsFT t Γ.V (fun k => ⇑(Γ.w k)) Γ.T (fun k ρ l => G.lread k l ρ a) where
  ec := Γ.ec
  gate k hm hp := (G.lane a).isBlockGPP_GCP_of_transversal k Γ.V t (Γ.gate_transversal k hm hp)
    (Γ.gate_track k hm hp) (Γ.w k) (Γ.gate_action k hm hp) (Γ.w_V k hm hp) (Γ.w_dual k hm hp)
  prep := Γ.prep
  meas k hk := (G.lane a).meas_of_decoder Γ.V t k (Γ.str k) (Γ.part k) (Γ.dec a k)
    (Γ.meas_read a k hk) (Γ.meas_flip k hk) (Γ.part_le k hk) (Γ.dec_V a k hk)
    (Γ.dec_dual a k hk) (Γ.meas_single k hk)

/-- **A certificate of register gadgets gives the lane hypotheses of fault tolerance**
(Yamasaki–Koashi, arXiv:2207.08826v3, Lemma `lem:threshold` on registers): frame covariance on
every lane is `RGadgets.frame_of_lanes` from the fault tolerance of the lanes, and noiseless
simulation is the field `law`. -/
theorem isLaneFT : G.IsLaneFT t where
  wellFormed := Γ.wellFormed
  law C hC := Γ.law C hC
  frame C hC Φ F₁ hF₁ := G.frame_of_lanes C hC (fun _ => Γ.V) (fun _ k => ⇑(Γ.w k))
    (fun _ => Γ.T) Γ.lx Γ.lz Γ.R Γ.Rec Γ.isFT (fun _ => Γ.dist) Γ.frameLogical Γ.tracked
    (Γ.support C hC) Φ F₁ hF₁

variable [DecidableEq μ] {κ Out : Type} [Fintype κ] [DecidableEq κ] [Fintype Out]
  [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The level reduction of register circuits from a certificate of register gadgets**
(Yamasaki–Koashi, arXiv:2207.08826v3, the reduction `p_l ≤ A(l) p_{l-1}^{t+1}` on registers of
`K_{r_l}` logical qubits). -/
theorem levelReduces (C : RCirc (μ × κ) Out) (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (RCirc.regModel (G.compile C)) (RCirc.regModel C) q
      (G.toGadgets.exRecBound.choose (t + 1) * q ^ (t + 1)) :=
  Γ.isLaneFT.levelReduces hC hq

end RCertificateT

/-- The gadgets of a lane are well formed exactly when the register gadgets are: the readout
does not enter well-formedness. -/
theorem isWellFormed_of_lane {μ : Type} (G : RGadgets μ) (a : μ)
    (h : (G.lane a).IsWellFormed) : G.toGadgets.IsWellFormed :=
  ⟨h.gate_anc, h.ec_anc, h.gate_data, h.gate_prep, h.gate_not_prep, h.gate_not_meas, h.ec_data⟩

/-- **The lane hypotheses from certificates of the lanes** (Yamasaki–Koashi, arXiv:2207.08826v3,
Lemma `lem:threshold` on registers): if the gadgets of every lane `a` (the gadgets with the
readout of the logical qubit `a`) have a certificate for `t` errors (`Gadgets.CertificateT`), the
field `frame` of the lane hypotheses holds, the ideal records coming from the fault-free tableau
certificate of each lane; with the noiseless simulation of a register `law` the gadgets satisfy
the lane hypotheses. No relation between the certificates of different lanes is needed. -/
theorem isLaneFT_of_certificateT {μ : Type} [Fintype μ] [Inhabited μ] {G : RGadgets μ} {t : ℕ}
    (Γ : ∀ a, (G.lane a).CertificateT t)
    (law : ∀ {κ Out : Type} (C : RCirc (μ × κ) Out), C.frag.WellFormed →
      ∀ s₀ : μ → C.Loc → F2, ∑ s₁ with G.decodeLane C s₁ = s₀,
        (G.toGadgets.encFrag C.base).recLaw s₁ = ∏ a, C.frag.recLaw (s₀ a)) :
    G.IsLaneFT t where
  wellFormed := G.isWellFormed_of_lane default (Γ default).wellFormed
  law C hC := law C hC
  frame C hC Φ F₁ hF₁ := G.frame_of_lanes_of_recordsIdeal C hC (fun a => (Γ a).V)
    (fun a k => ⇑((Γ a).w k)) (fun a => (Γ a).T) (fun a => (Γ a).lx) (fun a => (Γ a).lz)
    (fun a => (Γ a).R) (fun a => (Γ a).Rec) (fun a => (Γ a).isFT) (fun a => (Γ a).dist)
    (fun a => (Γ a).frameLogical) (fun a => (Γ a).tracked)
    (fun a s hs => ((Γ a).cert.supportedIn_of (Γ a).tracked (Γ a).R (Γ a).Rec (Γ a).cert_R
      (Γ a).cert_Rec).recordsIdeal ((Γ a).cert.isLogical (Γ a).tracked) hC s hs)
    Φ F₁ hF₁

/-- **The accuracy of the register tower from certificates of register gadgets**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, eqs.
`bound` and `p_L`): if the register gadget sets of the levels `l ≥ 1` have certificates for
`t = 1` and exRec constants `C(A(l), 2) ≤ 2^{α l}`, the level-`L` compilation of a register
circuit `C₀` under adversarial noise of rate at most `p` is within
`|C₀| (2^{2 α} p)^{2^L} / 2^{α (L + 2)}` of the ideal output law. -/
theorem RCertificateT.totalVariationDistance_out_ideal_le {μ : ℕ → Type}
    [∀ l, Fintype (μ l)] [∀ l, DecidableEq (μ l)] {Out : Type} [Fintype Out] [DecidableEq Out]
    {I : Type*} [Fintype I] {G : ∀ l, RGadgets (μ l)} (Γ : ∀ l, (G (l + 1)).RCertificateT 1)
    {α : ℝ}
    (hα : ∀ l, ((G (l + 1)).toGadgets.exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ)))
    (L : ℕ) (C₀ : RCirc (Lanes μ L) Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤
      Fintype.card C₀.Loc * (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) :=
  totalVariationDistance_out_ideal_le_reg_of_le_two_rpow (fun l => (Γ l).isLaneFT) hα L C₀ hC₀
    hp ν hν

end RGadgets

end FTQCLean.Tower

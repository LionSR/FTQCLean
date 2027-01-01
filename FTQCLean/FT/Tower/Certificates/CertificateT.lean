/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.Tableau.Threshold
import FTQCLean.FT.Tower.Gadgets.ErrorCorrection
import FTQCLean.FT.Tower.Gadgets.Measurement
import FTQCLean.FT.Tower.Gadgets.Transversal

/-!
# Certificates of concatenated gadgets for codes correcting `t` errors

A certificate for `t` errors of a family of gadgets (`Gadgets.CertificateT t`) bundles the data
of the threshold theorem for concatenated gadgets (the stabilizer space `V` of the code, the
fault-free action of the gates, the logical operators, the records on which the frame rules are
additive) with the checks the generic layer reduces the hypotheses to, for a code of distance
at least `2 t + 1`:

* error correction: ECRP and ECCP for `t` errors, which an instance proves from fault sets of at
  most `t` locations (`Frag.isFTEC_of_faultSets`) or, for syndrome-linear error correction, from
  input-free checks on Minkowski sums of signatures (`Frag.isFTEC_of_sigs`);
* gates that neither prepare nor measure: transversality, a rule that tracks no frame from a
  record, and the fault-free action keeping the stabilizer space and the normalizer
  (`Gadgets.isBlockGPP_GCP_of_transversal`, any `t`);
* preparations: PPP and PCP for `t` errors (`Gadgets.isPPP_PCP_of_faultSets`);
* measurements: a decoder correcting `t` errors that reads a string of outcomes plus the measured
  part of the tracked frame, and single faults flipping at most one outcome of the string
  (`Gadgets.meas_of_decoder`, any `t`);
* the fault-free fragments: certificates at frame `0` (`Gadgets.TableauCert0`).

From a certificate, the gadgets are fault tolerant for `t` errors (`Gadgets.CertificateT.isFT`)
and the tower of concatenated circuits tolerates every rate `p` with `C(A, t + 1) p ^ t < 1`, with
`A` the size of the largest extended rectangle (`Gadgets.CertificateT.toleratesRate`). The
certificate of `t = 1` (`Gadgets.Certificate`) is a front end producing a `CertificateT 1`.

**Scope restriction:** measurements of a single block read through one decoder, and gates other
than preparations and measurements that are transversal.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3 (Theorem 14.1 for general `t`), Definitions 10.10–10.18 (the properties of
the gadgets) and Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3–§5 and §9.

## Main definitions

* `FTQCLean.Tower.Gadgets.CertificateT`: a certificate of a family of gadgets for `t` errors.

## Main statements

* `FTQCLean.Tower.Gadgets.CertificateT.isFT`: the gadgets are fault tolerant for `t` errors.
* `FTQCLean.Tower.Gadgets.CertificateT.toleratesRate`: the threshold theorem.
* `FTQCLean.Tower.Gadgets.CertificateT.totalVariationDistance_out_ideal_le`: the accuracy at
  level `l`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Gadgets

/-- **A certificate of a family of gadgets for `t` errors** (Gottesman, Theorem 10.4;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9): the data of
`Gadgets.toleratesRate_iterate_of_tableauCert0` and the reduced checks of fault tolerance for a
code of distance at least `2 t + 1`. The ideal outcome of a measurement is the readout of the
logical frame on the record `0`.

**Scope restriction:** measurements read by one decoder of the string of the outcomes; gates
that neither prepare nor measure are transversal. -/
structure CertificateT (G : Gadgets) (t : ℕ) where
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
  /-- The code has distance at least `2 t + 1`. -/
  dist : DistGE V (2 * t + 1)
  /-- ECRP and ECCP of error correction for `t` errors (`Frag.isFTEC_of_faultSets`,
  `Frag.isFTEC_of_sigs`). -/
  ec : G.ecGadget.IsFTEC V t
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
  /-- PPP and PCP of the preparations for `t` errors (`Gadgets.isPPP_PCP_of_faultSets`). -/
  prep : ∀ k, k.IsPrep →
    (G.prepGadget k).IsPPP (blockHat k.arity V) t ∧ (G.prepGadget k).IsPCP (T k) t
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

namespace CertificateT

variable {G : Gadgets} {t : ℕ} (Γ : G.CertificateT t)
include Γ

/-- **The gadgets of a certificate are fault tolerant for `t` errors** (Gottesman,
Definitions 10.10–10.18). -/
theorem isFT : G.IsFT t Γ.V (fun k => ⇑(Γ.w k)) Γ.T (fun k ρ l => G.readout k l ρ) where
  ec := Γ.ec
  gate k hm hp := G.isBlockGPP_GCP_of_transversal k Γ.V t (Γ.gate_transversal k hm hp)
    (Γ.gate_track k hm hp) (Γ.w k) (Γ.gate_action k hm hp) (Γ.w_V k hm hp) (Γ.w_dual k hm hp)
  prep := Γ.prep
  meas k hk := G.meas_of_decoder Γ.V t k (Γ.str k) (Γ.part k) (Γ.dec k) (Γ.meas_read k hk)
    (Γ.meas_flip k hk) (Γ.part_le k hk) (Γ.dec_V k hk) (Γ.dec_dual k hk) (Γ.meas_single k hk)

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The threshold theorem from a certificate for `t` errors** (Gottesman, Theorem 10.4;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, Theorem 1 and §9): for every well-formed circuit
`C₀`, the tower `k ↦ pauliModel (G.compile^[k] C₀)` tolerates every rate `0 ≤ p` with
`C(A, t + 1) p ^ t < 1` of adversarial local stochastic Pauli noise, with `A` the size of the
largest extended rectangle (`Gadgets.exRecBound`). -/
theorem toleratesRate (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose (t + 1) : ℝ) * p ^ t < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  toleratesRate_iterate_of_tableauCert0 Γ.wellFormed Γ.isFT Γ.dist Γ.frameLogical Γ.tracked
    Γ.cert Γ.cert_R Γ.cert_Rec C₀ hC₀ hp hθ

/-- **The accuracy of the level `l` of the tower from a certificate for `t` errors** (Gottesman,
Theorem 10.4 and eq. (14.57)): for `0 ≤ p` with `c p ^ t ≤ 1`, `c = C(A, t + 1)`, any adversarial
local stochastic Pauli noise of rates at most `p` on the level `l` circuit gives an output
distribution within `|C₀| p (c p ^ t) ^ (∑ j < l, (t + 1) ^ j)` of the ideal output distribution
of `C₀`. -/
theorem totalVariationDistance_out_ideal_le (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ}
    (hp : 0 ≤ p) (hθ : (G.exRecBound.choose (t + 1) : ℝ) * p ^ t ≤ 1) (l : ℕ)
    (ν : AdvNoise (pauliModel (G.compile^[l] C₀)) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.frag.Loc * (p * ((G.exRecBound.choose (t + 1) : ℝ) * p ^ t) ^
        ∑ j ∈ range l, (t + 1) ^ j) :=
  totalVariationDistance_out_ideal_le_iterate_of_tableauCert0 Γ.wellFormed Γ.isFT Γ.dist
    Γ.frameLogical Γ.tracked Γ.cert Γ.cert_R Γ.cert_Rec C₀ hC₀ hp hθ l ν hν

end CertificateT

end FTQCLean.Tower.Gadgets

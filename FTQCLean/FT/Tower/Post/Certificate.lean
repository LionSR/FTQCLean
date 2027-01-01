/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.CertificateT
import FTQCLean.FT.Tower.Gadgets.SingleFault
import FTQCLean.FT.Tower.Post.Prep

/-!
# Certificates with postselected preparations

A *postselected certificate* (`FTQCLean.Tower.Gadgets.CertificateP t`) is a certificate for `t`
errors (`Gadgets.CertificateT`) in which the preparation fragments are verified preparations: an
acceptance rule `acc k` reads the record of the preparation fragment of the kind `k` (through the
flip of its record, which is what the detectors of the verification see), and PPP and PCP for `t`
errors are only required on the accepted branches (`prepPost`), as in Gottesman, Section 13.1 and
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7: "the ancilla is rejected if the verification
detects a nontrivial syndrome or if the eigenvalue of `Z̄` is `−1`". The fault-free fragment is
accepted (`acc_zero`), so a rejected branch has a fault (`one_le_nFaults_of_not_acc`).

What follows from it:

* `CertificateP.isPPP_attempts`, `CertificateP.isPCP_attempts`: the preparation of the kind `k` made
  by repeat until success with `m + 1 ≥ t + 1` attempts (`PauliFrame.PrepGadget.attempts`) satisfies
  the unconditional PPP and PCP (Gottesman, Section 14.5.2);
* `CertificateP.toCertificateT`: if every branch with at most `t` faults is accepted, the
  postselected certificate is a certificate, and the threshold theorem of the tower applies
  (`CertificateP.toleratesRate_of_forall_acc`); conversely every certificate is a postselected
  certificate that accepts every record (`CertificateT.toCertificateP`), and the round trip gives
  back the certificate's preparation fields. So the existing threshold theorem is the special case
  in which everything is accepted.

**Scope restriction (selection semantics):** the tower's fragments are not adaptive, so the
selection of the first accepted attempt is not itself a preparation fragment, and no threshold
theorem for the tower `pauliModel (G.compile^[k] C₀)` with rejecting preparations is derived here;
the threshold theorem with repeat until success is proved for abstract level reductions in
`FTQCLean.FT.Tower.Post.Threshold`, and one level of encoding with a selection operation on top
of the fragments in `FTQCLean.FT.Tower.Post.Select`. Documented in
`docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Section 14.5.2, Theorem 10.4, Definitions 10.10–10.18; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 and §9.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Gadgets

variable (G : Gadgets)

/-- The accepted branches of the preparation fragment of the kind `k` for an acceptance rule on
records: those whose record flip is accepted (Gottesman, Section 13.1). -/
def BranchAcc (acc : (k : Kind) → ((G.gate k).Loc → F2) → Bool) (k : Kind)
    (φ : (G.gate k).Branch) : Prop :=
  acc k ((G.gate k).flipIn 0 φ.val) = true

instance (acc : (k : Kind) → ((G.gate k).Loc → F2) → Bool) (k : Kind) :
    DecidablePred (G.BranchAcc acc k) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

/-- **A certificate of a family of gadgets for `t` errors with postselected preparations**
(Gottesman, Theorem 10.4 with Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7
and §9): the fields of `Gadgets.CertificateT`, with PPP and PCP of the preparations required on
the branches accepted by the rule `acc` only, and the fault-free preparation accepted.

**Scope restriction:** measurements read by one decoder of the string of the outcomes; gates
that neither prepare nor measure are transversal (as in `Gadgets.CertificateT`). -/
structure CertificateP (t : ℕ) where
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
  /-- ECRP and ECCP of error correction for `t` errors. -/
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

namespace CertificateP

variable {G} {t : ℕ} (Γ : G.CertificateP t)

/-- **A rejected branch has a fault** (Gottesman, Section 14.5.2): the branch without faults has
the flip `0`, which is accepted. -/
theorem one_le_nFaults_of_not_acc {k : Kind} (hk : k.IsPrep) (φ : (G.gate k).Branch)
    (h : ¬ G.BranchAcc Γ.acc k φ) : 1 ≤ (G.prepGadget k).faults φ := by
  by_contra h0
  apply h
  have hz : φ.val = 0 := by
    have hc : (G.gate k).nFaults φ.val = 0 := by
      change ¬ 1 ≤ (G.gate k).nFaults φ.val at h0
      omega
    funext l
    by_contra hl
    have : l ∈ ({l | φ.val l ≠ 0} : Finset _) := by simpa using hl
    rw [Frag.nFaults, card_eq_zero.1 hc] at *
    simp at this
  rw [BranchAcc, hz, Frag.flipIn_zero_zero]
  exact Γ.acc_zero k hk

/-- **Repeat until success gives PPP** (Gottesman, Section 14.5.2): the preparation of the kind `k`
made by `m + 1 ≥ t + 1` attempts of the verified fragment, using the first accepted one, satisfies
PPP for `t` errors. -/
theorem isPPP_attempts {k : Kind} (hk : k.IsPrep) {m : ℕ} (htm : t ≤ m) :
    ((G.prepGadget k).attempts (G.BranchAcc Γ.acc k) m).IsPPP (blockHat k.arity Γ.V) t :=
  PrepGadget.isPPP_attempts _ (Γ.one_le_nFaults_of_not_acc hk) (Γ.prepPost k hk).1 htm

/-- **Repeat until success gives PCP** (Gottesman, Section 14.5.2): the preparation of the kind `k`
made by `m + 1 ≥ t + 1` attempts satisfies PCP for `t` errors. -/
theorem isPCP_attempts {k : Kind} (hk : k.IsPrep) {m : ℕ} (htm : t ≤ m) :
    ((G.prepGadget k).attempts (G.BranchAcc Γ.acc k) m).IsPCP (Γ.T k) t :=
  PrepGadget.isPCP_attempts _ (Γ.one_le_nFaults_of_not_acc hk) (Γ.prepPost k hk).2 htm

/-- **The special case of a postselected certificate without rejection**: if every branch of a
preparation fragment with at most `t` faults is accepted, the postselected certificate is a
certificate for `t` errors (Gottesman, Theorem 10.4 with Definitions 10.13–10.14). -/
def toCertificateT
    (hacc : ∀ k, k.IsPrep → ∀ φ, (G.gate k).nFaults φ.val ≤ t → G.BranchAcc Γ.acc k φ) :
    G.CertificateT t where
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
  ec := Γ.ec
  gate_transversal := Γ.gate_transversal
  gate_track := Γ.gate_track
  gate_action := Γ.gate_action
  w_V := Γ.w_V
  w_dual := Γ.w_dual
  prep k hk := ⟨(Γ.prepPost k hk).1.isPPP (hacc k hk), (Γ.prepPost k hk).2.isPCP (hacc k hk)⟩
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

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The threshold theorem for a postselected certificate that accepts every branch with at most
`t` faults** (Gottesman, Theorem 10.4; Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
Theorem 1): the tower `k ↦ pauliModel (G.compile^[k] C₀)` tolerates every rate `0 ≤ p` with
`C(A, t + 1) p ^ t < 1`. This is `CertificateT.toleratesRate` through `toCertificateT`. -/
theorem toleratesRate_of_forall_acc
    (hacc : ∀ k, k.IsPrep → ∀ φ, (G.gate k).nFaults φ.val ≤ t → G.BranchAcc Γ.acc k φ)
    (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose (t + 1) : ℝ) * p ^ t < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  (Γ.toCertificateT hacc).toleratesRate C₀ hC₀ hp hθ

end CertificateP

/-- **Every certificate is a postselected certificate** that accepts every record (Gottesman,
Section 13.1 with an empty verification). -/
def CertificateT.toCertificateP {t : ℕ} (Γ : G.CertificateT t) : G.CertificateP t where
  V := Γ.V
  w := Γ.w
  T := Γ.T
  lx := Γ.lx
  lz := Γ.lz
  R := Γ.R
  Rec := Γ.Rec
  acc _ _ := true
  acc_zero _ _ := rfl
  wellFormed := Γ.wellFormed
  iso := Γ.iso
  dist := Γ.dist
  ec := Γ.ec
  gate_transversal := Γ.gate_transversal
  gate_track := Γ.gate_track
  gate_action := Γ.gate_action
  w_V := Γ.w_V
  w_dual := Γ.w_dual
  prepPost k hk := ⟨(Γ.prep k hk).1.isPPPPost _, (Γ.prep k hk).2.isPCPPost _⟩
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

/-- The round trip through a postselected certificate that accepts every record gives back the
certificate (the existing threshold theorem is the special case without rejection). -/
theorem CertificateT.toCertificateP_toCertificateT {t : ℕ} (Γ : G.CertificateT t) :
    Γ.toCertificateP.toCertificateT (fun _ _ _ _ => rfl) = Γ := rfl

end FTQCLean.Tower.Gadgets

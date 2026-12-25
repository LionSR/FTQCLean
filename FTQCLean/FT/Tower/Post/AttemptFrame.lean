/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelectEC

/-!
# The frame simulation of a compiled attempt, and the acceptance of its decoded record

Toward the tower with selection at every level (design in `FTQCLean.FT.Tower.Post.SelTower`;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9; Gottesman, Section 14.5.2): when
the attempts of a postselected preparation of level `j` are compiled to level `j + 1`, every
attempt, including the discarded ones, is simulated from its own rectangles, and the acceptance
of its record decoded to level `j` is the acceptance of its simulated fault.

**The compiled attempt.** An attempt of a preparation of kind `k` is a copy of the preparation
fragment `G.gate k`, which is well formed (`Gadgets.IsWellFormed.wellFormed_gate`): every qubit
it touches is prepared first. As a circuit on its own qubits (`Frag.circ`) it is compiled like
any circuit, with its own selected slots and spare attempts at the next level:
`G.selModelE (G.gate k).circ m sel acc ecAcc`.

**(a) Frame simulation, attempt by attempt.** The frame covariance of a compiled circuit with
selection at its outermost level (`Gadgets.CertificatePE.frame_selModelE`) holds for every
circuit, so for every compiled attempt (`Gadgets.CertificatePE.frame_attempt`): there are a fault
`F₀` of the attempt confined to its bad truncated exRecs and an input error `v` of `Z` type such
that on every record `s₁` of the fault-free compiled attempt the decoder sends the record with
the flip of the effective fault to `decode s₁ + flipIn v F₀`. At a bad location `F₀` is
arbitrary: this is the freedom of a faulty location of level `j`.

**(b) Acceptance of the decoded record.** Verification accepts on the values of parities of the
record that vanish on the fault-free records (Gottesman, Section 13.1): a rule `accRec` on
records with `accRec (s + f) = acc k f` for every record `s` of the fault-free fragment. Then the
acceptance of the decoded record of a compiled attempt is the acceptance `acc k (flipIn 0 F₀)` of
its simulated fault (`Gadgets.CertificatePE.accRec_decode_attempt`), on every record of the
fault-free compiled attempt; an attempt whose truncated exRecs are all good is accepted after
decoding (`Gadgets.CertificatePE.accRec_decode_attempt_of_good`); and the first accepted attempt
after decoding is the first attempt whose simulated fault is accepted
(`Gadgets.CertificatePE.select_decode_attempts`).

**Scope restriction (preparation sites):** (a) and (b) are stated for the attempts of
preparations. The attempts of the verified ancillas inside error correction are the selected
locations `ecSel` of the error-correction fragment; the certificate interface
(`Gadgets.CertificatePE`) neither makes them a well-formed fragment of their own nor states
their rule `ecAcc` on records, so the same statements need these two data; they are proved over
the extension `Gadgets.ECSelRec` in `FTQCLean.FT.Tower.Post.AttemptFrameEC`. The level `k` model
with selection at every level and its one-level reductions are not constructed here. Documented
in `docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7 and §9; Gottesman, *Surviving
as a Quantum Computer in a Classical World*, Section 13.1, Section 14.5.2, Theorem 14.6.

## Main definitions

* `FTQCLean.Tower.Frag.circ`: a fragment as a circuit with no classical output.

## Main statements

* `FTQCLean.Tower.Gadgets.IsWellFormed.wellFormed_gate`: the preparation fragments of
  well-formed gadgets are well formed.
* `FTQCLean.Tower.Gadgets.CertificatePE.frame_selModelE`: frame covariance of one level with
  selection, for every circuit.
* `FTQCLean.Tower.Gadgets.CertificatePE.frame_attempt`: (a) for one compiled attempt.
* `FTQCLean.Tower.Gadgets.CertificatePE.accRec_decode_attempt`,
  `FTQCLean.Tower.Gadgets.CertificatePE.select_decode_attempts`: (b).
-/

open Finset PauliFrame

namespace PauliFrame.PrepGadget

variable {Φ Ψ : Type*} {m : ℕ}

/-- The selected attempt depends only on which attempts are accepted. -/
theorem select_congr (acc : Φ → Prop) [DecidablePred acc] (acc' : Ψ → Prop)
    [DecidablePred acc'] (φ : Fin (m + 1) → Φ) (ψ : Fin (m + 1) → Ψ)
    (h : ∀ i, acc (φ i) ↔ acc' (ψ i)) : select acc φ = select acc' ψ := by
  unfold select
  simp [h]

end PauliFrame.PrepGadget

namespace FTQCLean.Tower

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A fragment as a circuit** on its own qubits, with no classical output. -/
abbrev circ (P : Frag Q) : Circ Unit := ⟨Q, P, fun _ => ()⟩

/-- The ideal record law is nonnegative. -/
theorem recLaw_nonneg' (P : Frag Q) (s : P.Loc → F2) : 0 ≤ P.recLaw s := by
  rw [P.recLaw_eq_nsq]
  exact Noiseless.nsq_nonneg _

end Frag

namespace Gadgets

/-- **The preparation fragments of well-formed gadgets are well formed**: every qubit of the
fragment is prepared before it is used, and is not used after it is measured (Gottesman,
Definition 10.1). -/
theorem IsWellFormed.wellFormed_gate {G : Gadgets} (hG : G.IsWellFormed) {k : Kind}
    (hk : k.IsPrep) : (G.gate k).WellFormed := by
  rw [Frag.wellFormed_iff]
  rintro (x | a)
  · obtain ⟨l, hl, hp⟩ := hG.gate_prep k hk x
    refine ⟨fun l' hl' => ?_, hG.gate_data k x⟩
    rw [hl] at hl'
    cases hl'
    exact hp
  · exact hG.gate_anc k a

namespace CertificatePE

variable {G : Gadgets} {t m : ℕ} (Γ : G.CertificatePE t)

include Γ in
/-- A record of the fault-free compiled circuit decodes to a record of the fault-free circuit
(noiseless simulation, Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3). -/
theorem recLaw_decode_ne_zero {Out : Type} {C : Circ Out} (hC : C.frag.WellFormed)
    {s₁ : G.EncLoc C → F2} (hs₁ : (G.compile C).frag.recLaw s₁ ≠ 0) :
    C.frag.recLaw (G.decode C s₁) ≠ 0 := by
  have h := ((Γ.cert.isLogical Γ.tracked).simRel hC).sum_decode_recLaw (G.decode C s₁)
  intro h0
  rw [h0] at h
  exact hs₁ ((sum_eq_zero_iff_of_nonneg (by
    intro s _
    exact (G.compile C).frag.recLaw_nonneg' s)).1 h s₁ (by exact mem_filter.2 ⟨mem_univ _, rfl⟩))

variable [DecidablePred Γ.ecSel]

/-- **Frame covariance of one level of encoding with repeat-until-success ancillas**
(Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7 and §9; Gottesman, Theorem 14.6 with
Section 14.5.2), for every well-formed circuit `C`: for faults `F` of `selModelE` on `Φ`, there
are a fault `F₀` of `C` on the bad truncated exRecs of the projected path and an input error `v`
of `Z` type such that, on every record `s₁` of the fault-free `G.compile C`, the decoded record
with the flip of the effective fault is the decoded record plus the flip of `v` and `F₀`. -/
theorem frame_selModelE (hsizeG : ∀ k, k.IsPrep → t + 1 ≤ Fintype.card (G.gate k).Loc)
    (hsizeE : t + 1 ≤ Fintype.card {e // Γ.ecSel e}) {Out : Type} {C : Circ Out}
    (hC : C.frag.WellFormed) {Φ : Finset (G.SelLocE C m Γ.ecSel)}
    {F : G.SelLocE C m Γ.ecSel → Symp (G.EncQ C) F2} (hF0 : ∀ x ∉ Φ, F x = 0)
    (hF : ∀ x, Symp.support (F x) ⊆ (G.selOpE C m Γ.ecSel x).support) :
    ∃ F₀ v, C.frag.Adm (_root_.FT.truncBad (G.exRec C) t C.frag.order (selPathE Φ)) F₀ ∧
      Symp.x v = 0 ∧ ∀ s₁ : G.EncLoc C → F2, (G.compile C).frag.recLaw s₁ ≠ 0 →
        G.decode C (s₁ + encFlip (effFaultE Γ.acc Γ.ecAcc F)) =
          G.decode C s₁ + C.frag.flipIn v F₀ := by
  have hS := Γ.cert.supportedIn_of Γ.tracked Γ.R Γ.Rec Γ.cert_R Γ.cert_Rec
  have hadm : (G.compile C).frag.Adm (selPathE Φ) (effFaultE Γ.acc Γ.ecAcc F) :=
    ⟨fun x hx => effFaultE_eq_zero_of_notMem Γ.acc Γ.ecAcc hF0 hx,
      support_effFaultE Γ.acc Γ.ecAcc hF⟩
  exact hframe_of_isFTPostE Γ.isFTPostE Γ.dist Γ.frameLogical
    Γ.tracked hC (fun s hs => hS.recordsIdeal _ hC s hs) (selPathE Φ)
    (effFaultE Γ.acc Γ.ecAcc F) hadm
    (fun L hL hp => by
      rw [branchAcc_effFaultE Γ.acc Γ.ecAcc hp _ rfl]
      by_contra hna
      have hex := siteEx_of_not_slotAcc Γ.acc Γ.acc_zero hF0 hp hna
      obtain ⟨g, -⟩ := hex 0
      exact hL (mem_truncBad_of_siteEx hsizeG hsizeE (x := ⟨L, .inl g⟩) hp ⟨hp, hex⟩ rfl))
    (fun L j ⟨L', hL', hq, hprev⟩ => by
      change Γ.ecAcc (fun a => ecFaults (effFaultE Γ.acc Γ.ecAcc F) L j a.val) = true
      rw [ecFaults_effFaultE]
      by_contra hna
      have hex := siteEx_of_not_ecSlotAcc Γ.ecAcc Γ.ecAcc_zero hF0 hna
      obtain ⟨a, -⟩ := hex 0
      exact hL' (mem_truncBad_of_siteEx hsizeG hsizeE (x := ⟨L, .inr (j, a.val)⟩) a.property
        ⟨hex, L', hq, hprev⟩ ⟨hq, hprev⟩))

/-! ### The compiled attempts of a preparation -/

variable (hsizeG : ∀ k, k.IsPrep → t + 1 ≤ Fintype.card (G.gate k).Loc)
  (hsizeE : t + 1 ≤ Fintype.card {e // Γ.ecSel e})
include hsizeG hsizeE

/-- **(a) The frame simulation of one compiled attempt from its own rectangles**
(Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9; Gottesman, Section 14.5.2): an
attempt of a preparation of kind `k`, compiled with its own selected slots and spare attempts
(`selModelE` of the fragment `G.gate k` as a circuit), is simulated by a fault `F₀` of the
attempt confined to its bad truncated exRecs and an input error `v` of `Z` type. This holds for
every attempt, used or discarded. -/
theorem frame_attempt {k : Kind} (hk : k.IsPrep)
    {Φ : Finset (G.SelLocE (G.gate k).circ m Γ.ecSel)}
    {F : G.SelLocE (G.gate k).circ m Γ.ecSel → Symp (G.EncQ (G.gate k).circ) F2}
    (hF0 : ∀ x ∉ Φ, F x = 0)
    (hF : ∀ x, Symp.support (F x) ⊆ (G.selOpE (G.gate k).circ m Γ.ecSel x).support) :
    ∃ F₀ v, (G.gate k).Adm
      (_root_.FT.truncBad (G.exRec (G.gate k).circ) t (G.gate k).order (selPathE Φ)) F₀ ∧
      Symp.x v = 0 ∧ ∀ s₁ : G.EncLoc (G.gate k).circ → F2,
        (G.compile (G.gate k).circ).frag.recLaw s₁ ≠ 0 →
        G.decode (G.gate k).circ (s₁ + encFlip (effFaultE Γ.acc Γ.ecAcc F)) =
          G.decode (G.gate k).circ s₁ + (G.gate k).flipIn v F₀ :=
  Γ.frame_selModelE hsizeG hsizeE (C := (G.gate k).circ) (Γ.wellFormed.wellFormed_gate hk)
    hF0 hF

/-- **(b) The acceptance of the decoded record of a compiled attempt is the acceptance of its
simulated fault** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7; Gottesman, Section 13.1
and Section 14.5.2). Let `accRec` be a rule on the records of the preparation fragment of kind
`k` that reads parities vanishing on its fault-free records: `accRec (s + f) = acc k f` for every
fault-free record `s`. For faults `F` of the compiled attempt there is a fault `F₀` of the
attempt, confined to its bad truncated exRecs and arbitrary there, such that on every record of
the fault-free compiled attempt the decoded record is accepted by `accRec` exactly when `F₀` is
accepted by `acc k`. -/
theorem accRec_decode_attempt {k : Kind} (hk : k.IsPrep)
    (accRec : ((G.gate k).Loc → F2) → Bool)
    (hdet : ∀ s f, (G.gate k).recLaw s ≠ 0 → accRec (s + f) = Γ.acc k f)
    {Φ : Finset (G.SelLocE (G.gate k).circ m Γ.ecSel)}
    {F : G.SelLocE (G.gate k).circ m Γ.ecSel → Symp (G.EncQ (G.gate k).circ) F2}
    (hF0 : ∀ x ∉ Φ, F x = 0)
    (hF : ∀ x, Symp.support (F x) ⊆ (G.selOpE (G.gate k).circ m Γ.ecSel x).support) :
    ∃ F₀, (G.gate k).Adm
      (_root_.FT.truncBad (G.exRec (G.gate k).circ) t (G.gate k).order (selPathE Φ)) F₀ ∧
      ∀ s₁ : G.EncLoc (G.gate k).circ → F2,
        (G.compile (G.gate k).circ).frag.recLaw s₁ ≠ 0 →
        accRec (G.decode (G.gate k).circ (s₁ + encFlip (effFaultE Γ.acc Γ.ecAcc F))) =
          Γ.acc k ((G.gate k).flipIn 0 F₀) := by
  obtain ⟨F₀, v, hadm, hv, hcov⟩ := Γ.frame_attempt hsizeG hsizeE hk hF0 hF
  refine ⟨F₀, hadm, fun s₁ hs₁ => ?_⟩
  have hsplit : (G.gate k).flipIn v F₀ = (G.gate k).flipIn v 0 + (G.gate k).flipIn 0 F₀ := by
    rw [← Frag.flipIn_add, add_zero, zero_add]
  have hlaw : (G.gate k).recLaw (G.decode (G.gate k).circ s₁ + (G.gate k).flipIn v 0) ≠ 0 := by
    rw [(G.gate k).recLaw_add_flipIn hv]
    exact Γ.recLaw_decode_ne_zero (C := (G.gate k).circ) (Γ.wellFormed.wellFormed_gate hk) hs₁
  rw [hcov s₁ hs₁, hsplit, ← add_assoc]
  exact hdet _ _ hlaw

/-- **A good compiled attempt is accepted after decoding** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7: a good extended rectangle of a postselected preparation is accepted):
if the truncated exRecs of the compiled attempt are all good, its decoded record is accepted on
every record of the fault-free compiled attempt. -/
theorem accRec_decode_attempt_of_good {k : Kind} (hk : k.IsPrep)
    (accRec : ((G.gate k).Loc → F2) → Bool)
    (hdet : ∀ s f, (G.gate k).recLaw s ≠ 0 → accRec (s + f) = Γ.acc k f)
    {Φ : Finset (G.SelLocE (G.gate k).circ m Γ.ecSel)}
    {F : G.SelLocE (G.gate k).circ m Γ.ecSel → Symp (G.EncQ (G.gate k).circ) F2}
    (hF0 : ∀ x ∉ Φ, F x = 0)
    (hF : ∀ x, Symp.support (F x) ⊆ (G.selOpE (G.gate k).circ m Γ.ecSel x).support)
    (hgood : _root_.FT.truncBad (G.exRec (G.gate k).circ) t (G.gate k).order (selPathE Φ) = ∅)
    {s₁ : G.EncLoc (G.gate k).circ → F2}
    (hs₁ : (G.compile (G.gate k).circ).frag.recLaw s₁ ≠ 0) :
    accRec (G.decode (G.gate k).circ (s₁ + encFlip (effFaultE Γ.acc Γ.ecAcc F))) = true := by
  obtain ⟨F₀, hadm, hacc⟩ := Γ.accRec_decode_attempt hsizeG hsizeE hk accRec hdet hF0 hF
  rw [hgood] at hadm
  rw [hacc s₁ hs₁, hadm.eq_zero, Frag.flipIn_zero_zero]
  exact Γ.acc_zero k hk

/-- **The first accepted attempt after decoding is the first attempt whose simulated fault is
accepted** (Gottesman, Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7):
for faults `F i` of the `m' + 1` compiled attempts of a preparation, each simulated from its own
rectangles by a fault `F₀ i` confined to its bad truncated exRecs, the selection by the decoded
records equals the selection by the simulated faults, on every family of records of the
fault-free compiled attempts. -/
theorem select_decode_attempts {k : Kind} (hk : k.IsPrep)
    (accRec : ((G.gate k).Loc → F2) → Bool)
    (hdet : ∀ s f, (G.gate k).recLaw s ≠ 0 → accRec (s + f) = Γ.acc k f) {m' : ℕ}
    {Φ : Fin (m' + 1) → Finset (G.SelLocE (G.gate k).circ m Γ.ecSel)}
    {F : Fin (m' + 1) → G.SelLocE (G.gate k).circ m Γ.ecSel → Symp (G.EncQ (G.gate k).circ) F2}
    (hF0 : ∀ i, ∀ x ∉ Φ i, F i x = 0)
    (hF : ∀ i x, Symp.support (F i x) ⊆ (G.selOpE (G.gate k).circ m Γ.ecSel x).support) :
    ∃ F₀ : Fin (m' + 1) → (G.gate k).Loc → Symp (Fin k.arity × G.B ⊕ G.GAnc) F2,
      (∀ i, (G.gate k).Adm
        (_root_.FT.truncBad (G.exRec (G.gate k).circ) t (G.gate k).order (selPathE (Φ i)))
        (F₀ i)) ∧
      ∀ s₁ : Fin (m' + 1) → G.EncLoc (G.gate k).circ → F2,
        (∀ i, (G.compile (G.gate k).circ).frag.recLaw (s₁ i) ≠ 0) →
        PrepGadget.select (fun b : Bool => b = true) (fun i =>
            accRec (G.decode (G.gate k).circ (s₁ i + encFlip (effFaultE Γ.acc Γ.ecAcc (F i))))) =
          PrepGadget.select (fun f => Γ.acc k f = true) fun i => (G.gate k).flipIn 0 (F₀ i) := by
  choose F₀ hadm hacc using fun i =>
    Γ.accRec_decode_attempt hsizeG hsizeE hk accRec hdet (hF0 i) (hF i)
  exact ⟨F₀, hadm, fun s₁ hs₁ =>
    PrepGadget.select_congr _ _ _ _ fun i => by rw [hacc i (s₁ i) (hs₁ i)]⟩

end CertificatePE

end Gadgets

end FTQCLean.Tower

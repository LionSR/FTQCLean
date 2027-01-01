/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.FTProtocol

/-!
# Extended rectangles and their correctness in the Pauli-frame model

This file sets up Gottesman's extended rectangles (Chapter 14) for gadgets in the Pauli-frame model
of `FTQCLean.FT.Gadget.FrameGadgets` and `FTQCLean.FT.Gadget.FTProtocol`, and proves that a good
extended rectangle is correct (Theorem 14.1) from the generic gadget properties alone: ECRP and ECCP
of the error-correction gadgets, GPP and GCP of the gate gadgets, PPP and PCP of the preparation
gadgets and MCP of the measurement gadgets. No code is fixed: everything holds for an arbitrary
stabilizer space `V` of distance at least `2 t + 1`.

## The fault model

The Pauli-frame model: the state of a block in one branch of a noisy circuit is an ideal encoded
state acted on by a Pauli error, recorded by its symplectic vector (the frame); faults are Pauli
operators, and a gadget is described by its output frame (or classical outcome) as a function of
the input frame and of the branch, together with the number of faults of the branch. By
Gottesman's Theorem 10.1 / Corollary 10.2 (linearity in the faulty operators) this is where the
correctness of exRecs has to be checked; the general case is not treated here.

The **ideal decoder** of Definition 10.8 is, in the frame model, the map
`idealDec M δ e = e + δ (syn M e)` for a syndrome decoder `δ` of generators `M` of `V`: it returns
a logical frame (an element of the normalizer) that agrees modulo `V` with the logical frame of
every decomposition of `e` with at most `t` errors (`idealDec_add_mem`). The **\*-decoder** of
Section 14.4.2 keeps the syndrome as well (`starDec`); it is inverted by the \*-encoder `starEnc`,
and the replacement of a bad exRec by a noisy location acting on the decoded data and the syndrome
register (Section 14.4.3, eq. (14.27)) is `starConj`.

## Main definitions

* `PauliFrame.idealDec`, `PauliFrame.starDec`, `PauliFrame.starEnc`, `PauliFrame.starConj`: the
  ideal decoder, the \*-decoder, the \*-encoder and the conjugation of a bad exRec (Def. 10.8,
  Section 14.4.2, eq. (14.27)).
* `PauliFrame.GateGadget.rect`, `PauliFrame.GateGadget.truncExRec`, `PauliFrame.GateGadget.exRec`:
  the rectangle, truncated exRec and exRec of a one-block gate location (Definitions 14.2, 14.3);
  `PauliFrame.PrepGadget.exRec` and `PauliFrame.MeasGadget.exRec`: preparation and measurement
  exRecs. A branch of an exRec is *good* (Definition 14.4) when its number of faults is at most `t`.
* `PauliFrame.GateGadget.ExRecCorrect`, `PauliFrame.GateGadget.TruncCorrect`,
  `PauliFrame.PrepGadget.ExRecCorrect`, `PauliFrame.PrepGadget.TruncCorrect`,
  `PauliFrame.MeasGadget.ExRecCorrect`: correctness of exRecs and truncated exRecs
  (Definitions 14.5 and 14.6) in the frame model.
* `PauliFrame.Located`: a gadget whose faults sit at locations of a finite type, with at least as
  many faulty locations as faults; `PauliFrame.Benign`, `PauliFrame.Malignant`: benign and
  malignant sets of locations (Definition 14.7).

## Main statements

* `PauliFrame.idealDec_add_mem`: the ideal decoder recovers the logical frame within the
  correction radius.
* `PauliFrame.starEnc_starDec`, `PauliFrame.starDec_comp`: the \*-decoder is invertible, and every
  (possibly bad) exRec is, after \*-decoding, the noisy location `starConj` acting on the decoded
  frame and the syndrome (Section 14.4.3, eq. (14.27)).
* **Theorem 14.1** (good exRecs are correct), for every kind of exRec, from the generic gadget
  properties: `PauliFrame.GateGadget.exRecCorrect_of_good`,
  `PauliFrame.GateGadget.truncCorrect_of_good`, `PauliFrame.PrepGadget.exRecCorrect_of_good`,
  `PauliFrame.PrepGadget.truncCorrect_of_good`, `PauliFrame.MeasGadget.exRecCorrect_of_good`,
  and for wait exRecs `PauliFrame.GateGadget.waitExRecCorrect_of_good`.
* `PauliFrame.benign_of_card_le`, `PauliFrame.Malignant.lt_card`, `PauliFrame.Malignant.mono`:
  every set of at most `t` locations of an exRec is benign (Section 14.3.3), and malignant sets are
  closed upwards.

## Remarks on the book

* Gottesman proves the truncated case of Theorem 14.1 from eq. (14.15), "a fault-free EC followed
  by the ideal decoder is the ideal decoder". For an EC gadget that is only assumed to satisfy
  ECRP and ECCP this holds on states within the correction radius but not on arbitrary states (the
  correction chosen by the EC gadget for a heavy error need not agree with the ideal decoder). The
  truncated case is therefore proved directly here (`GateGadget.truncCorrect_of_good`), which only
  uses that the leading EC and the gadget together have at most `t` faults.
* In the frame model the decoded logical frame is the first component of the \*-decoder
  (`starDec_fst`), so correctness for \*-decoding (Definition 14.8, Proposition 14.3) is the same
  statement as correctness; no Choi–Jamiołkowski argument is needed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.6–10.8, 14.2–14.8, Theorem 14.1, Sections 14.3.3, 14.4.2 and
14.4.3 (eq. (14.27)).
-/

open Finset

namespace PauliFrame

variable {ι κ : Type*} [Fintype ι]

/-! ### The ideal decoder and the \*-decoder -/

section Decoder

variable (M : κ → Symp ι F2) (δ : (κ → F2) → Symp ι F2)

/-- **The ideal decoder** in the Pauli-frame model (Gottesman, Definition 10.8): the frame `e`
corrected by the decoder `δ` applied to its syndrome. The result is a logical frame, an element of
the normalizer (`idealDec_mem_dual`), and it agrees modulo the stabilizer with the logical frame of
every decomposition of `e` within the correction radius (`idealDec_add_mem`). -/
def idealDec (e : Symp ι F2) : Symp ι F2 :=
  e + δ (syn M e)

/-- **The \*-decoder** (Gottesman, Section 14.4.2, eq. (14.19)): the ideal decoder that keeps the
syndrome instead of discarding it. -/
def starDec (e : Symp ι F2) : Symp ι F2 × (κ → F2) :=
  (idealDec M δ e, syn M e)

/-- **The \*-encoder**, the inverse of the \*-decoder (Gottesman, Section 14.4.3): it encodes the
logical frame `p.1` with the correctable error that `δ` attaches to the syndrome `p.2`. -/
def starEnc (p : Symp ι F2 × (κ → F2)) : Symp ι F2 :=
  p.1 + δ p.2

/-- The noisy location that replaces a (possibly bad) exRec acting on frames by `E` after
\*-decoding: `U E U†` with `U` the \*-decoder (Gottesman, Section 14.4.3, eq. (14.27)). It acts
on the decoded logical frame and on the syndrome register. -/
def starConj (E : Symp ι F2 → Symp ι F2) (p : Symp ι F2 × (κ → F2)) : Symp ι F2 × (κ → F2) :=
  starDec M δ (E (starEnc δ p))

@[simp]
theorem starDec_fst (e : Symp ι F2) : (starDec M δ e).1 = idealDec M δ e :=
  rfl

@[simp]
theorem starDec_snd (e : Symp ι F2) : (starDec M δ e).2 = syn M e :=
  rfl

/-- The \*-encoder inverts the \*-decoder: no information is lost (Gottesman, Section 14.4.2,
"the \*-decoder can be chosen to be unitary"). -/
theorem starEnc_starDec (e : Symp ι F2) : starEnc δ (starDec M δ e) = e := by
  simp only [starEnc, starDec, idealDec]
  f2_abel

/-- **Simulation of a single bad exRec** (Gottesman, Section 14.4.3, eqs. (14.26), (14.27)):
whatever the exRec `E` does, \*-decoding its output is the same as applying the noisy location
`starConj E` to the \*-decoded input. The noisy location depends only on `E` (the faults inside the
exRec), and acts on the syndrome register of the input as well as on its logical frame. -/
theorem starDec_comp (E : Symp ι F2 → Symp ι F2) (e : Symp ι F2) :
    starDec M δ (E e) = starConj M δ E (starDec M δ e) := by
  rw [starConj, starEnc_starDec]

variable {M δ} {V : Submodule F2 (Symp ι F2)} {t : ℕ}

/-- The ideal decoder returns a logical frame. -/
theorem idealDec_mem_dual (hM : Submodule.span F2 (Set.range M) = V)
    (hδ : IsSympDecoder M t δ) (e : Symp ι F2) : idealDec M δ e ∈ Symp.dual V :=
  hδ.add_mem_dual hM e

/-- **The ideal decoder recovers the logical frame.** If `e` is at most `r ≤ t` errors away from
the logical frame `l` of a code of distance at least `2 t + 1`, the ideal decoder returns `l`
modulo the stabilizer. -/
theorem idealDec_add_mem (hV : V ≤ Symp.dual V) (hM : Submodule.span F2 (Set.range M) = V)
    (hd : DistGE V (2 * t + 1)) (hδ : IsSympDecoder M t δ) {r : ℕ} (hr : r ≤ t)
    {e l : Symp ι F2} (hl : l ∈ Symp.dual V) (h : Decodes V r e l) : idealDec M δ e + l ∈ V := by
  obtain ⟨f, hf, hm⟩ := h
  have hsyn : syn M e = syn M f := by
    have hn : e + f + l + l ∈ Symp.dual V := (Symp.dual V).add_mem (hV hm) hl
    have h0 := syn_eq_zero_of_mem_dual (generators_mem hM) hn
    have : e + f + l + l = e + f := by f2_abel
    rw [this, syn_add] at h0
    calc syn M e = syn M e + (syn M e + syn M f) := by rw [h0, add_zero]
      _ = syn M f := f2_add_self_left _ _
  have hc := hδ.add_mem hM hd (hf.trans hr)
  have : idealDec M δ e + l = (e + f + l) + (f + δ (syn M f)) := by
    rw [idealDec, hsyn]
    f2_abel
  rw [this]
  exact V.add_mem hm hc

/-- A frame that passes the `s`-filter, `s ≤ t`, decodes to a logical frame that the ideal decoder
recovers. -/
theorem exists_decodes_idealDec (hV : V ≤ Symp.dual V) (hM : Submodule.span F2 (Set.range M) = V)
    (hd : DistGE V (2 * t + 1)) (hδ : IsSympDecoder M t δ) {s : ℕ} (hs : s ≤ t) {e : Symp ι F2}
    (h : PassesFilter V s e) :
    ∃ l ∈ Symp.dual V, Decodes V s e l ∧ idealDec M δ e + l ∈ V := by
  obtain ⟨l, hl, hdec⟩ := h.exists_decodes
  exact ⟨l, hl, hdec, idealDec_add_mem hV hM hd hδ hs hl hdec⟩

end Decoder

/-! ### Extended rectangles -/

section ExRec

variable {Φ₁ Φ₂ Φg Φp Φm R O : Type*}

/-- **The rectangle** of a one-block gate location (Gottesman, Definition 14.2): the gate gadget
followed by its trailing EC gadget. -/
def GateGadget.rect (G : GateGadget ι Φg) (E₂ : ECGadget ι Φ₂) : GateGadget ι (Φg × Φ₂) where
  out e φ := E₂.out (G.out e φ.1) φ.2
  faults φ := G.faults φ.1 + E₂.faults φ.2

/-- **The truncated exRec** of a one-block gate location (Gottesman, Definition 14.3): the leading
EC gadget followed by the gate gadget, the trailing EC gadget being removed. -/
def GateGadget.truncExRec (E₁ : ECGadget ι Φ₁) (G : GateGadget ι Φg) :
    GateGadget ι (Φ₁ × Φg) where
  out e φ := G.out (E₁.out e φ.1) φ.2
  faults φ := E₁.faults φ.1 + G.faults φ.2

/-- **The extended rectangle** of a one-block gate location (Gottesman, Definition 14.2): leading
EC gadget, gate gadget, trailing EC gadget. Its branch consists of the branches of the three
gadgets and its faults are their faults. A branch is *good* (Definition 14.4) when it has at most
`t` faults. -/
def GateGadget.exRec (E₁ : ECGadget ι Φ₁) (G : GateGadget ι Φg) (E₂ : ECGadget ι Φ₂) :
    GateGadget ι (Φ₁ × Φg × Φ₂) where
  out e φ := E₂.out (G.out (E₁.out e φ.1) φ.2.1) φ.2.2
  faults φ := E₁.faults φ.1 + G.faults φ.2.1 + E₂.faults φ.2.2

/-- **The preparation exRec** (Gottesman, Definition 14.2): the preparation gadget and its trailing
EC gadget. The truncated preparation exRec is the preparation gadget itself. -/
def PrepGadget.exRec (P : PrepGadget ι Φp) (E₂ : ECGadget ι Φ₂) : PrepGadget ι (Φp × Φ₂) where
  out φ := E₂.out (P.out φ.1) φ.2
  faults φ := P.faults φ.1 + E₂.faults φ.2

/-- **The measurement exRec** (Gottesman, Definition 14.2): the leading EC gadget and the
measurement gadget. There is no truncated measurement exRec. -/
def MeasGadget.exRec (E₁ : ECGadget ι Φ₁) (Mg : MeasGadget ι R Φm O) :
    MeasGadget ι R (Φ₁ × Φm) O where
  outcome ρ e φ := Mg.outcome ρ (E₁.out e φ.1) φ.2
  faults φ := E₁.faults φ.1 + Mg.faults φ.2

/-- The exRec is the leading EC followed by the rectangle. -/
theorem GateGadget.exRec_out_eq_rect (E₁ : ECGadget ι Φ₁) (G : GateGadget ι Φg)
    (E₂ : ECGadget ι Φ₂) (e : Symp ι F2) (φ : Φ₁ × Φg × Φ₂) :
    (GateGadget.exRec E₁ G E₂).out e φ = (G.rect E₂).out (E₁.out e φ.1) φ.2 :=
  rfl

/-- The exRec is the truncated exRec followed by the trailing EC. -/
theorem GateGadget.exRec_out_eq_trunc (E₁ : ECGadget ι Φ₁) (G : GateGadget ι Φg)
    (E₂ : ECGadget ι Φ₂) (e : Symp ι F2) (φ : Φ₁ × Φg × Φ₂) :
    (GateGadget.exRec E₁ G E₂).out e φ =
      E₂.out ((GateGadget.truncExRec E₁ G).out e (φ.1, φ.2.1)) φ.2.2 :=
  rfl

/-- The faults of an exRec are those of its truncation and of the trailing EC. -/
theorem GateGadget.exRec_faults_eq (E₁ : ECGadget ι Φ₁) (G : GateGadget ι Φg)
    (E₂ : ECGadget ι Φ₂) (φ : Φ₁ × Φg × Φ₂) :
    (GateGadget.exRec E₁ G E₂).faults φ =
      (GateGadget.truncExRec E₁ G).faults (φ.1, φ.2.1) + E₂.faults φ.2.2 :=
  rfl

variable (M : κ → Symp ι F2) (δ : (κ → F2) → Symp ι F2) (V : Submodule F2 (Symp ι F2))

/-- **Correctness of a one-block gate exRec** (Gottesman, Definition 14.5, eq. (14.1)) for the
branch `φ`: for every input, the ideal decoder after the exRec gives the ideal gate (acting on
logical frames by `w`) applied to the ideal decoder after the leading EC, modulo the stabilizer.
Since the frame records the syndrome as well, this is also correctness for \*-decoding
(Definition 14.8). -/
def GateGadget.ExRecCorrect (w : Symp ι F2 → Symp ι F2) (E₁ : ECGadget ι Φ₁)
    (G : GateGadget ι Φg) (E₂ : ECGadget ι Φ₂) (φ : Φ₁ × Φg × Φ₂) : Prop :=
  ∀ e : Symp ι F2,
    idealDec M δ ((GateGadget.exRec E₁ G E₂).out e φ) + w (idealDec M δ (E₁.out e φ.1)) ∈ V

/-- **Correctness of a truncated one-block gate exRec** (Gottesman, Definition 14.6, eq. (14.5)):
the ideal decoder directly after the gate gadget gives the ideal gate applied to the ideal decoder
after the leading EC. -/
def GateGadget.TruncCorrect (w : Symp ι F2 → Symp ι F2) (E₁ : ECGadget ι Φ₁)
    (G : GateGadget ι Φg) (φ : Φ₁ × Φg) : Prop :=
  ∀ e : Symp ι F2,
    idealDec M δ ((GateGadget.truncExRec E₁ G).out e φ) + w (idealDec M δ (E₁.out e φ.1)) ∈ V

/-- **Correctness of a preparation exRec** (Gottesman, Definition 14.5, eq. (14.3)): the ideal
decoder after the exRec returns the target logical state, that is a logical frame in the stabilizer
space `T ⊇ V` of the target (frames of `T` act trivially on it). -/
def PrepGadget.ExRecCorrect (T : Submodule F2 (Symp ι F2)) (P : PrepGadget ι Φp)
    (E₂ : ECGadget ι Φ₂) (φ : Φp × Φ₂) : Prop :=
  idealDec M δ ((P.exRec E₂).out φ) ∈ T

/-- **Correctness of a truncated preparation exRec** (Gottesman, Definition 14.6, eq. (14.8)). -/
def PrepGadget.TruncCorrect (T : Submodule F2 (Symp ι F2)) (P : PrepGadget ι Φp) (φ : Φp) :
    Prop :=
  idealDec M δ (P.out φ) ∈ T

/-- **Correctness of a measurement exRec** (Gottesman, Definition 14.5, eq. (14.4)): for every
input, the outcome is the outcome `ideal ρ l` of the ideal measurement of the logical frame `l`
returned by the ideal decoder after the leading EC. -/
def MeasGadget.ExRecCorrect (ideal : R → Symp ι F2 → O) (E₁ : ECGadget ι Φ₁)
    (Mg : MeasGadget ι R Φm O) (ρ : R) (φ : Φ₁ × Φm) : Prop :=
  ∀ e : Symp ι F2, (Mg.exRec E₁).outcome ρ e φ = ideal ρ (idealDec M δ (E₁.out e φ.1))

variable {M δ V} {t : ℕ}

/-- The common hypotheses on the code and the ideal decoder: `V` is the isotropic stabilizer space
of a code of distance at least `2 t + 1`, generated by `M`, and `δ` is a syndrome decoder. -/
structure DecoderSpec (M : κ → Symp ι F2) (δ : (κ → F2) → Symp ι F2)
    (V : Submodule F2 (Symp ι F2)) (t : ℕ) : Prop where
  iso : V ≤ Symp.dual V
  span : Submodule.span F2 (Set.range M) = V
  dist : DistGE V (2 * t + 1)
  dec : IsSympDecoder M t δ

theorem DecoderSpec.idealDec_add_mem (hD : DecoderSpec M δ V t) {r : ℕ} (hr : r ≤ t)
    {e l : Symp ι F2} (hl : l ∈ Symp.dual V) (h : Decodes V r e l) : idealDec M δ e + l ∈ V :=
  PauliFrame.idealDec_add_mem hD.iso hD.span hD.dist hD.dec hr hl h

theorem DecoderSpec.idealDec_mem_dual (hD : DecoderSpec M δ V t) (e : Symp ι F2) :
    idealDec M δ e ∈ Symp.dual V :=
  PauliFrame.idealDec_mem_dual hD.span hD.dec e

/-- The output of a leading EC gadget with `s₁ ≤ t` faults is `s₁` errors away from a logical
frame, which the ideal decoder recovers (ECRP). -/
theorem DecoderSpec.exists_lead (hD : DecoderSpec M δ V t) {E₁ : ECGadget ι Φ₁}
    (hE₁ : E₁.IsFTEC V t) (e : Symp ι F2) (φ : Φ₁) (h : E₁.faults φ ≤ t) :
    ∃ l ∈ Symp.dual V, Decodes V (E₁.faults φ) (E₁.out e φ) l ∧
      idealDec M δ (E₁.out e φ) + l ∈ V :=
  exists_decodes_idealDec hD.iso hD.span hD.dist hD.dec h (hE₁.ecrp e φ h)

omit [Fintype ι] in
/-- Two frames congruent modulo `V` to the same frame are congruent. -/
theorem add_mem_of_add_mem_of_add_mem {a b c : Symp ι F2} (h₁ : a + c ∈ V) (h₂ : b + c ∈ V) :
    a + b ∈ V := by
  have : a + b = (a + c) + (b + c) := by f2_abel
  rw [this]
  exact V.add_mem h₁ h₂

/-- **Theorem 14.1 for one-block gate exRecs.** A good exRec (`s₁ + s₂ + s₃ ≤ t` faults in the
leading EC, the gate gadget and the trailing EC) is correct, for every input: ECRP of the leading
EC, GPP and GCP of the gate gadget, and ECRP and ECCP of the trailing EC (Gottesman, Theorem 14.1,
eqs. (14.9)–(14.14)). -/
theorem GateGadget.exRecCorrect_of_good (hD : DecoderSpec M δ V t) {E₁ : ECGadget ι Φ₁}
    {G : GateGadget ι Φg} {E₂ : ECGadget ι Φ₂} {w : Symp ι F2 →+ Symp ι F2}
    (hE₁ : E₁.IsFTEC V t) (hG : G.IsFTGate V t w) (hw : IsFrameAction V w)
    (hE₂ : E₂.IsFTEC V t) {φ : Φ₁ × Φg × Φ₂}
    (hgood : (GateGadget.exRec E₁ G E₂).faults φ ≤ t) :
    GateGadget.ExRecCorrect M δ V w E₁ G E₂ φ := by
  intro e
  change E₁.faults φ.1 + G.faults φ.2.1 + E₂.faults φ.2.2 ≤ t at hgood
  obtain ⟨l, hl, hdec, hlD⟩ := hD.exists_lead hE₁ e φ.1 (by omega)
  have hg := hG.decodes hD.iso hD.dist hw.map_dual (φ := φ.2.1) hl hdec (by omega)
  have h₂ := hE₂.decodes hD.iso hD.dist (hw.map_dual l hl) hg (by omega)
  have hout := hD.idealDec_add_mem (by omega) (hw.map_dual l hl) h₂
  have hin : w (idealDec M δ (E₁.out e φ.1)) + w l ∈ V := by
    rw [← map_add]
    exact hw.map_mem _ hlD
  exact add_mem_of_add_mem_of_add_mem hout hin

/-- **Theorem 14.1 for truncated one-block gate exRecs.** A good truncated exRec
(`s₁ + s₂ ≤ t` faults in the leading EC and the gate gadget) is correct (Gottesman, Theorem 14.1,
second assertion, proved directly rather than through eq. (14.15)). -/
theorem GateGadget.truncCorrect_of_good (hD : DecoderSpec M δ V t) {E₁ : ECGadget ι Φ₁}
    {G : GateGadget ι Φg} {w : Symp ι F2 →+ Symp ι F2} (hE₁ : E₁.IsFTEC V t)
    (hG : G.IsFTGate V t w) (hw : IsFrameAction V w) {φ : Φ₁ × Φg}
    (hgood : (GateGadget.truncExRec E₁ G).faults φ ≤ t) :
    GateGadget.TruncCorrect M δ V w E₁ G φ := by
  intro e
  change E₁.faults φ.1 + G.faults φ.2 ≤ t at hgood
  obtain ⟨l, hl, hdec, hlD⟩ := hD.exists_lead hE₁ e φ.1 (by omega)
  have hg := hG.decodes hD.iso hD.dist hw.map_dual (φ := φ.2) hl hdec (by omega)
  have hout := hD.idealDec_add_mem hgood (hw.map_dual l hl) hg
  have hin : w (idealDec M δ (E₁.out e φ.1)) + w l ∈ V := by
    rw [← map_add]
    exact hw.map_mem _ hlD
  exact add_mem_of_add_mem_of_add_mem hout hin

/-- **Theorem 14.1 for wait exRecs**: the exRec of a storage gadget satisfying GPP and GCP for the
identity is correct when good. -/
theorem GateGadget.waitExRecCorrect_of_good (hD : DecoderSpec M δ V t) {E₁ : ECGadget ι Φ₁}
    {G : GateGadget ι Φg} {E₂ : ECGadget ι Φ₂} (hE₁ : E₁.IsFTEC V t)
    (hG : G.IsFTGate V t id) (hE₂ : E₂.IsFTEC V t) {φ : Φ₁ × Φg × Φ₂}
    (hgood : (GateGadget.exRec E₁ G E₂).faults φ ≤ t) :
    GateGadget.ExRecCorrect M δ V id E₁ G E₂ φ :=
  GateGadget.exRecCorrect_of_good (w := AddMonoidHom.id _) hD hE₁ hG
    ⟨fun _ h => h, fun _ h => h⟩ hE₂ hgood

/-- With PPP and PCP and `s ≤ t` faults, a prepared block is `s` errors away from a logical frame
of the target stabilizer space `T`. -/
theorem DecoderSpec.exists_prep (hD : DecoderSpec M δ V t) {T : Submodule F2 (Symp ι F2)}
    (hVT : V ≤ T) (hT : T ≤ Symp.dual V) {P : PrepGadget ι Φp} (hP : P.IsPPP V t)
    (hC : P.IsPCP T t) (φ : Φp) (h : P.faults φ ≤ t) :
    ∃ τ ∈ T, Decodes V (P.faults φ) (P.out φ) τ := by
  obtain ⟨f, hf, hm⟩ :=
    PrepGadget.decodes_of_isPPP_of_isPCP hD.iso hVT hT hD.dist hP hC φ h
  rw [add_zero] at hm
  refine ⟨P.out φ + f, hm, f, hf, ?_⟩
  rw [show P.out φ + f + (P.out φ + f) = 0 by f2_abel]
  exact V.zero_mem

/-- **Theorem 14.1 for preparation exRecs.** A good preparation exRec (`s_p + s_e ≤ t` faults) is
correct: the ideal decoder after it returns a logical frame of the target (Gottesman, Theorem 14.1,
from PPP, PCP, ECRP and ECCP). -/
theorem PrepGadget.exRecCorrect_of_good (hD : DecoderSpec M δ V t)
    {T : Submodule F2 (Symp ι F2)} (hVT : V ≤ T) (hT : T ≤ Symp.dual V) {P : PrepGadget ι Φp}
    {E₂ : ECGadget ι Φ₂} (hP : P.IsPPP V t) (hC : P.IsPCP T t) (hE₂ : E₂.IsFTEC V t)
    {φ : Φp × Φ₂} (hgood : (P.exRec E₂).faults φ ≤ t) :
    PrepGadget.ExRecCorrect M δ T P E₂ φ := by
  change P.faults φ.1 + E₂.faults φ.2 ≤ t at hgood
  obtain ⟨τ, hτ, hdec⟩ := hD.exists_prep hVT hT hP hC φ.1 (by omega)
  have h₂ := hE₂.decodes hD.iso hD.dist (hT hτ) hdec hgood
  have hout := hD.idealDec_add_mem (by omega) (hT hτ) h₂
  have : idealDec M δ (E₂.out (P.out φ.1) φ.2) =
      (idealDec M δ (E₂.out (P.out φ.1) φ.2) + τ) + τ := by f2_abel
  change idealDec M δ (E₂.out (P.out φ.1) φ.2) ∈ T
  rw [this]
  exact T.add_mem (hVT hout) hτ

/-- **Theorem 14.1 for truncated preparation exRecs**: a preparation gadget with at most `t`
faults followed by the ideal decoder gives the target. -/
theorem PrepGadget.truncCorrect_of_good (hD : DecoderSpec M δ V t)
    {T : Submodule F2 (Symp ι F2)} (hVT : V ≤ T) (hT : T ≤ Symp.dual V) {P : PrepGadget ι Φp}
    (hP : P.IsPPP V t) (hC : P.IsPCP T t) {φ : Φp} (hgood : P.faults φ ≤ t) :
    PrepGadget.TruncCorrect M δ T P φ := by
  obtain ⟨τ, hτ, hdec⟩ := hD.exists_prep hVT hT hP hC φ hgood
  have hout := hD.idealDec_add_mem hgood (hT hτ) hdec
  have : idealDec M δ (P.out φ) = (idealDec M δ (P.out φ) + τ) + τ := by f2_abel
  change idealDec M δ (P.out φ) ∈ T
  rw [this]
  exact T.add_mem (hVT hout) hτ

/-- **Theorem 14.1 for measurement exRecs.** A good measurement exRec (`s₁ + s_m ≤ t` faults) is
correct: its outcome is the ideal measurement outcome of the logical frame returned by the ideal
decoder after the leading EC (Gottesman, Theorem 14.1, from ECRP and MCP). The ideal outcome is
assumed to depend on the logical frame only modulo the stabilizer, as it does for the measurement
of a logical Pauli operator. -/
theorem MeasGadget.exRecCorrect_of_good (hD : DecoderSpec M δ V t) {E₁ : ECGadget ι Φ₁}
    {Mg : MeasGadget ι R Φm O} {ideal : R → Symp ι F2 → O} (hE₁ : E₁.IsFTEC V t)
    (hMg : Mg.IsMCP V t ideal) (hideal : ∀ ρ l l', l + l' ∈ V → ideal ρ l = ideal ρ l')
    (ρ : R) {φ : Φ₁ × Φm} (hgood : (Mg.exRec E₁).faults φ ≤ t) :
    MeasGadget.ExRecCorrect M δ ideal E₁ Mg ρ φ := by
  intro e
  change E₁.faults φ.1 + Mg.faults φ.2 ≤ t at hgood
  obtain ⟨l, hl, hdec, hlD⟩ := hD.exists_lead hE₁ e φ.1 (by omega)
  change Mg.outcome ρ (E₁.out e φ.1) φ.2 = _
  rw [hMg ρ _ _ l φ.2 hl hdec hgood, hideal ρ l _]
  have : l + idealDec M δ (E₁.out e φ.1) = idealDec M δ (E₁.out e φ.1) + l := add_comm _ _
  rw [this]
  exact hlD

/-- The ideal outcome of the measurement of a logical Pauli `P ∈ N(S)` with ideal record `base ρ`
depends on the logical frame only modulo the stabilizer. -/
theorem form_ideal_congr {P : Symp ι F2} (hP : P ∈ Symp.dual V) {R' : Type*}
    (base : R' → Symp ι F2) (ρ : R') (l l' : Symp ι F2) (h : l + l' ∈ V) :
    Symp.form (base ρ + l) P = Symp.form (base ρ + l') P := by
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, form_eq_of_add_mem hP h]

end ExRec

/-! ### Located gadgets, benign and malignant sets -/

section Located

variable {Φ L : Type*}

/-- **A gadget with located faults.** The faults of a branch sit at a set `supp φ` of locations of
the type `L`, at least as many as the faults counted by the gadget. This is the information the
fault-path picture of Chapter 14 needs and the gadget interface of `FTQCLean.FT.Gadget.FrameGadgets`
does not record: a fault path `Φ` of the circuit allows exactly the branches whose faulty
locations lie in `Φ`. -/
structure Located (faults : Φ → ℕ) (L : Type*) where
  /-- The faulty locations of a branch. -/
  supp : Φ → Finset L
  /-- A branch has at most as many faults as faulty locations. -/
  faults_le : ∀ φ, faults φ ≤ (supp φ).card

/-- The locations of an exRec made of three located gadgets: the locations of the three gadgets,
kept apart. -/
def Located.triple {Φ₁ Φ₂ Φ₃ L₁ L₂ L₃ : Type*} {f₁ : Φ₁ → ℕ} {f₂ : Φ₂ → ℕ} {f₃ : Φ₃ → ℕ}
    (l₁ : Located f₁ L₁) (l₂ : Located f₂ L₂) (l₃ : Located f₃ L₃) :
    Located (fun φ : Φ₁ × Φ₂ × Φ₃ => f₁ φ.1 + f₂ φ.2.1 + f₃ φ.2.2) (L₁ ⊕ L₂ ⊕ L₃) where
  supp φ := (l₁.supp φ.1).disjSum ((l₂.supp φ.2.1).disjSum (l₃.supp φ.2.2))
  faults_le φ := by
    rw [card_disjSum, card_disjSum, ← add_assoc]
    exact Nat.add_le_add (Nat.add_le_add (l₁.faults_le _) (l₂.faults_le _)) (l₃.faults_le _)

/-- The locations of a gadget made of two located gadgets. -/
def Located.pair {Φ₁ Φ₂ L₁ L₂ : Type*} {f₁ : Φ₁ → ℕ} {f₂ : Φ₂ → ℕ} (l₁ : Located f₁ L₁)
    (l₂ : Located f₂ L₂) : Located (fun φ : Φ₁ × Φ₂ => f₁ φ.1 + f₂ φ.2) (L₁ ⊕ L₂) where
  supp φ := (l₁.supp φ.1).disjSum (l₂.supp φ.2)
  faults_le φ := by
    rw [card_disjSum]
    exact Nat.add_le_add (l₁.faults_le _) (l₂.faults_le _)

variable {faults : Φ → ℕ}

/-- **Benign sets of locations** (Gottesman, Definition 14.7): the set `S` of locations of an exRec
is benign for the correctness property `Correct` if every branch whose faulty locations lie in `S`
(with arbitrary Pauli faults there, the identity included) is correct. -/
def Benign (loc : Located faults L) (Correct : Φ → Prop) (S : Finset L) : Prop :=
  ∀ φ, loc.supp φ ⊆ S → Correct φ

/-- **Malignant sets of locations** (Gottesman, Definition 14.7): some branch with faults in `S` is
incorrect. -/
def Malignant (loc : Located faults L) (Correct : Φ → Prop) (S : Finset L) : Prop :=
  ¬ Benign loc Correct S

/-- **Every set of at most `t` locations is benign** (Gottesman, Section 14.3.3, Theorem 14.1
rephrased): if good branches are correct, any branch whose faults lie in at most `t` locations is
correct. -/
theorem benign_of_card_le {t : ℕ} (loc : Located faults L) {Correct : Φ → Prop}
    (hgood : ∀ φ, faults φ ≤ t → Correct φ) {S : Finset L} (hS : S.card ≤ t) :
    Benign loc Correct S :=
  fun φ hφ => hgood φ (((loc.faults_le φ).trans (card_le_card hφ)).trans hS)

/-- Malignant sets have more than `t` locations. -/
theorem Malignant.lt_card {t : ℕ} {loc : Located faults L} {Correct : Φ → Prop}
    (hgood : ∀ φ, faults φ ≤ t → Correct φ) {S : Finset L} (h : Malignant loc Correct S) :
    t < S.card := by
  by_contra hS
  exact h (benign_of_card_le loc hgood (Nat.le_of_not_lt hS))

/-- A set containing a malignant set is malignant (Gottesman, Section 14.5.1: the adversary may
switch off the faults outside the smaller set). -/
theorem Malignant.mono {loc : Located faults L} {Correct : Φ → Prop} {S S' : Finset L}
    (h : Malignant loc Correct S) (hSS' : S ⊆ S') : Malignant loc Correct S' :=
  fun hb => h fun φ hφ => hb φ (hφ.trans hSS')

end Located

end PauliFrame

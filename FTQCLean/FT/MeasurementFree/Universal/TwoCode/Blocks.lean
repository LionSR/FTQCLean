/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.ChannelLevel

/-!
# Blocks encoded in different codes, and gadgets correct up to the labels (Section 15.3.1)

Gottesman, Section 15.3.1, p. 287: in a measurement-free protocol the quantum data is encoded
in a quantum code and the classical data in a classical code, which need not correct phase
errors. In one level of the tower the blocks therefore carry different codes: `Q b` is the code
of the block `b`, all with the same physical register `Y` and syndrome register `Rb`.

This file repeats the multi-block gadget calculus of `FTQCLean.FT.ExRec.Hilbert.BlockCode` for
such a family of codes, with the gadget property in the form needed for classical data: a
gadget for a channel `G` with labelled Kraus operators (`U P_s`, one for every value `s` of the
data read) acts on the filtered states, in decoded coordinates, as a *sum over the labels*
`∑ₐ G a ⊗ A a` of the Kraus operators times operators on the syndromes (`IsGaCoh`). For a
gadget on encoded bits this allows any operator diagonal in the logical bits, correlated with
the syndromes: what a repetition code leaves after a fault.

## Main definitions

* `BlockCode.IsGaCoh Q t S G op s`: GPP and GCP of a gadget on the blocks `S` for the labelled
  channel `G`, up to the labels.

## Main statements

* `BlockCode.rectF_correct`: Theorem 14.1 for a rectangle of several blocks with different codes,
  up to the labels.
* `BlockCode.IsGaCoh.of_eqOn`: the gadget properties depend only on the codes of the blocks `S`.
* `BlockCode.IsGaMB.isGaCoh`: for one code and a single Kraus operator, `IsGaMB` is `IsGaCoh`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.7, 10.10, 10.11, 10.17, 10.18,
Theorem 14.1, eqs. (14.9)–(14.14).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip

namespace BlockCode

variable {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Lb]
  [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] (Q : B → BlockCode Y Lb Rb)

/-- **GPP and GCP of a gadget on the blocks `S` for a channel with labelled Kraus operators, up
to the labels** (Gottesman, Definitions 10.10, 10.11, eqs. (10.12), (10.14), with
Section 15.3.1), in decoded coordinates of the blocks `B` with the codes `Q b`. The operator
`op` with `s` faults acts on the blocks of `S` only; for all input filters `r b` on the blocks
`b ∈ S` with `∑_{b ∈ S} r b + s ≤ t`,
* **GPP**: every block of `S` passes the filter `∑_{b ∈ S} r b + s` after `op`;
* **GCP up to the labels**: `op` acts on the filtered states as a sum over the labels of the
  Kraus operators of `G` times operators on the syndrome register. -/
structure IsGaCoh (t : ℕ) (S : Finset B) (G : KFam (B → Lb)) (op : Matrix (B → Y) (B → Y) ℂ)
    (s : ℕ) : Prop where
  supp : Matrix.IsSupportedOn (X := fun _ : B => Y) op S
  gpp : ∀ r : B → ℕ, ∑ b ∈ S, r b + s ≤ t →
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S fun _ => ∑ b ∈ S, r b + s) *
        (fDec Q * op * (fDec Q)ᴴ) * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) =
      fDec Q * op * (fDec Q)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r)
  gcp : ∀ r : B → ℕ, ∑ b ∈ S, r b + s ≤ t → ∃ A : G.idx → Matrix (B → Rb) (B → Rb) ℂ,
    fDec Q * op * (fDec Q)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) =
      ∑ g, G.op g ⊗ₖ A g

variable {Q}

/-- **For one code and a unitary gate, the multi-block gadget properties are the gadget
properties up to the labels.** -/
theorem IsGaMB.isGaCoh {Q₀ : BlockCode Y Lb Rb} {t : ℕ} {S : Finset B}
    {U : Matrix (B → Lb) (B → Lb) ℂ} {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ}
    (h : Q₀.IsGaMB t S U op s) : IsGaCoh (fun _ : B => Q₀) t S (KFam.unitFam U) op s := by
  refine ⟨h.supp, h.gpp, fun r hr => ?_⟩
  obtain ⟨A, hA⟩ := h.gcp r hr
  exact ⟨fun _ => A, hA.trans (Fintype.sum_unique fun _ : Unit => U ⊗ₖ A).symm⟩

/-- **A gadget correct up to the labels stays so for finer labels.** -/
theorem IsGaCoh.of_spanLE {t : ℕ} {S : Finset B} {G G' : KFam (B → Lb)}
    {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : IsGaCoh Q t S G op s)
    (hG : ∀ g, G.op g ∈ Submodule.span ℂ (Set.range G'.op)) : IsGaCoh Q t S G' op s := by
  refine ⟨h.supp, h.gpp, fun r hr => ?_⟩
  obtain ⟨A, hA⟩ := h.gcp r hr
  have hc : ∀ g, ∃ c : G'.idx → ℂ, G.op g = ∑ b, c b • G'.op b := fun g => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hG g)
    exact ⟨c, hc.symm⟩
  choose c hc using hc
  refine ⟨fun b => ∑ g, c g b • A g, ?_⟩
  rw [hA]
  simp only [hc, KFam.sum_kronecker_left, smul_kronecker, HilbertExRec.kronecker_sum,
    kronecker_smul]
  exact Finset.sum_comm

variable (Q)

omit [DecidableEq Y] [Fintype Lb] [Fintype Rb] in
/-- Placing an operator on the decoded registers of a set of blocks commutes with finite sums. -/
theorem placeDec_sum {ι : Type} (s : Finset ι) (S : Finset B)
    (Z : ι → Matrix (({c // c ∈ S} → Lb) × ({c // c ∈ S} → Rb))
      (({c // c ∈ S} → Lb) × ({c // c ∈ S} → Rb)) ℂ) :
    placeDec S (∑ i ∈ s, Z i) = ∑ i ∈ s, placeDec S (Z i) :=
  map_sum (AddMonoidHom.mk' (placeDec S) fun Z Z' => by
    simp only [placeDec, submatrix_add, Pi.add_apply, placeOn_add]) Z s

/-- **Theorem 14.1 for a rectangle of several blocks with different codes, up to the labels**
(Gottesman, Theorem 14.1, eqs. (14.9)–(14.14), with Section 15.3.1): let the gadget `G₁` on
the blocks `S` satisfy the GPP and the GCP up to the labels for the channel `G` with `s`
faults, and let the trailing EC layer `⨂ c, K c` consist of EC gadgets on distinct blocks of
`S`, each with `s'` faults where `∑_{b ∈ S} r b + s + s' ≤ t`. Then on the inputs passing the
filters `r b` on the blocks of `S` the rectangle acts as a sum over the labels of the Kraus
operators of `G` times operators on the syndrome register. -/
theorem rectF_correct {t : ℕ} {S : Finset B} {G : KFam (B → Lb)}
    {G₁ : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (hG : IsGaCoh Q t S G G₁ s) {r : B → ℕ}
    (hr : ∑ b ∈ S, r b + s ≤ t) (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨ (c ∈ S ∧ ∃ s', ∑ b ∈ S, r b + s + s' ≤ t ∧ (Q c).IsECb t (K c) s')) :
    ∃ A : G.idx → Matrix (B → Rb) (B → Rb) ℂ, fDec Q * (piKron K * G₁) * (fDec Q)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) = ∑ g, G.op g ⊗ₖ A g := by
  obtain ⟨A, hA⟩ := hG.gcp r hr
  obtain ⟨A', hA'⟩ := ecLayerF_correct Q (S := S) (m := ∑ b ∈ S, r b + s) K hK
  refine ⟨fun g => A' * A g, ?_⟩
  rw [fDec_conj_mul, Matrix.mul_assoc, ← hG.gpp r hr, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hA', Matrix.mul_assoc, hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- **A gadget on the blocks of `S` alone is a gadget among all blocks**: if `op` on the
register of the blocks of `S`, with the codes of these blocks, has the gadget properties up to
the labels for the channel `G` on the logical register of `S`, then `op` placed among all
blocks has them for `G` placed among all blocks. -/
theorem IsGaCoh.place {t : ℕ} {S : Finset B} {G : KFam ({c // c ∈ S} → Lb)}
    {op : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ} {s : ℕ}
    (h : IsGaCoh (fun c : {c // c ∈ S} => Q c.val) t univ G op s) :
    IsGaCoh Q t S ⟨G.idx, fun g => Matrix.placeOn (X := fun _ : B => Lb) S (G.op g)⟩
      (Matrix.placeOn (X := fun _ : B => Y) S op) s := by
  have hsum : ∀ r : B → ℕ, ∑ c : {c // c ∈ S}, r c = ∑ b ∈ S, r b :=
    fun r => Finset.sum_coe_sort S r
  refine ⟨Matrix.isSupportedOn_placeOn (X := fun _ => Y) S op, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := congrArg (placeDec S) (h.gpp (fun c => r c) (by rwa [hsum]))
    simp only [placeDec_mul, hsum] at h1
    rw [fDec_conj_placeOn, one_kronecker_fFilt_eq_placeDec Q S r,
      one_kronecker_fFilt_eq_placeDec Q S]
    exact h1
  · obtain ⟨A, hA⟩ := h.gcp (fun c => r c) (by rwa [hsum])
    have h1 := congrArg (placeDec S) hA
    rw [placeDec_mul, placeDec_sum] at h1
    refine ⟨fun g => placeOn (X := fun _ => Rb) S (A g), ?_⟩
    rw [fDec_conj_placeOn, one_kronecker_fFilt_eq_placeDec]
    exact h1.trans (Finset.sum_congr rfl fun g _ => placeDec_kronecker S (G.op g) (A g))

variable {Q}

/-- **Decoding an operator on the blocks of `S` sees only the codes of the blocks of `S`.** -/
theorem fDec_conj_eq_of_eqOn {Q Q' : B → BlockCode Y Lb Rb} {S : Finset B}
    (hQ : ∀ b ∈ S, Q b = Q' b) {op : Matrix (B → Y) (B → Y) ℂ}
    (hop : Matrix.IsSupportedOn (X := fun _ : B => Y) op S) :
    fDec Q * op * (fDec Q)ᴴ = fDec Q' * op * (fDec Q')ᴴ := by
  obtain ⟨K, rfl⟩ := Matrix.isSupportedOn_iff_exists_placeOn.1 hop
  rw [fDec_conj, fDec_conj, piKron_placeOn_conj fun c => (Q c).D_unitary,
    piKron_placeOn_conj fun c => (Q' c).D_unitary]
  have h : (fun c : {c // c ∈ S} => (Q c.val).D) = fun c => (Q' c.val).D :=
    funext fun c => by rw [hQ c.val c.property]
  rw [h]

/-- **The filters of the blocks of `S` see only the codes of the blocks of `S`.** -/
theorem fFilt_eq_of_eqOn {Q Q' : B → BlockCode Y Lb Rb} {S : Finset B}
    (hQ : ∀ b ∈ S, Q b = Q' b) (r : B → ℕ) : fFilt Q S r = fFilt Q' S r := by
  unfold fFilt
  congr 1
  funext b
  split_ifs with hb
  · rw [hQ b hb]
  · rfl

/-- **A gadget correct up to the labels stays so when the codes change off its blocks.** -/
theorem IsGaCoh.of_eqOn {Q Q' : B → BlockCode Y Lb Rb} {t : ℕ} {S : Finset B}
    {G : KFam (B → Lb)} {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : IsGaCoh Q' t S G op s)
    (hQ : ∀ b ∈ S, Q b = Q' b) : IsGaCoh Q t S G op s := by
  have hD := fDec_conj_eq_of_eqOn hQ h.supp
  refine ⟨h.supp, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hD, fFilt_eq_of_eqOn hQ, fFilt_eq_of_eqOn hQ]
    exact h.gpp r hr
  · rw [hD, fFilt_eq_of_eqOn hQ]
    exact h.gcp r hr

end BlockCode

end HilbertMB

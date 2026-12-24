/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FrameGadgets
import FTQCLean.Classical.Decoding

/-!
# Fault-tolerant measurement of stabilizer and CSS codes

This file proves the fault-tolerance properties of the measurement gadgets of Gottesman's
Chapters 11 and 12 for *arbitrary* stabilizer codes (cat-state and Knill measurement) and
*arbitrary* CSS codes (transversal and Steane measurement), in the Pauli-frame model of
`FTQCLean.FT.FrameGadgets`.

## The fault model

All statements are in the Pauli-frame model with stochastic Pauli faults (justified by the
linearity of the fault-tolerance properties, Gottesman Theorem 10.1 and Corollary 10.2). An
input block carries a Pauli error `e : Symp ι F2` on an ideal codeword. A branch of a gadget
lists the Pauli operator at each of its locations; the number of faults is the number of
locations whose operator is not the identity:

* a single-qubit measurement location contributes a flip of its outcome bit (a Pauli fault
  before a measurement either commutes with it or flips it);
* a two-qubit gate location contributes a Pauli on its two qubits after the gate (a fault before
  a Clifford gate is a fault of the same support after it);
* a preparation gadget is abstract: it is a `PauliFrame.PrepGadget` assumed to satisfy PPP and
  PCP (Definitions 10.13–10.14), as in the book, where ancilla preparation is treated in
  Chapter 13.

Errors propagate through the Clifford gates by conjugation, written out explicitly for the
transversal `CNOT` and the controlled-Pauli gates of a cat-state measurement. Measurement records
are recorded as flips relative to the ideal record of the same branch, whose randomness (the
ideal measured codeword) is a parameter. Classical processing is perfect.

## Main results

* **Theorem 11.6** (`PauliFrame.transversalZ_isMCP`, `PauliFrame.transversalX_isMCP`): for every
  CSS code of distance `2 t + 1`, transversal measurement followed by classical decoding with a
  bounded syndrome decoder satisfies the MCP for the logical measurement of all encoded qubits.
* **Lemma 12.2, Claim 12.4, eqs. (12.7)–(12.10)** (`PauliFrame.CatCircuit.measStep`,
  `PauliFrame.CatCircuit.decodes_dataOut`): a single cat-state measurement of a Pauli `M` with a
  verified cat state adds at most `s` errors to the data, changes the logical frame only by `M`,
  and reports the commutation bit of the input error with `M` when it has no faults.
* **Theorem 12.1** (`PauliFrame.repeatedMeas_isMCP`, `PauliFrame.catRepeatedMeas_isMCP`): `2 t + 1`
  repetitions of a single measurement of a logical Pauli, separated by fault-tolerant EC gadgets,
  with the majority outcome, satisfy the MCP.
* **Theorem 12.5, Steane measurement** (Section 12.3.2; `PauliFrame.steaneMeas_isNDMCP`,
  `PauliFrame.steaneMeas_isMPP`): non-destructive logical `Z` measurement of a CSS code from an
  encoded `|0̄⟩` ancilla, transversal `CNOT` and transversal measurement satisfies the
  non-destructive MCP and the MPP (eqs. (12.30), (12.31)).
* **Theorem 12.6, Knill measurement** (Section 12.4.2; `PauliFrame.knillMeas_isMCP`): measurement
  of a logical Pauli of an arbitrary stabilizer code by a transversal Bell measurement with an
  ancilla in a logical eigenstate and syndrome decoding of the Bell record satisfies the MCP.

The frame model is tied to the Hilbert-space objects of `FTQCLean.FT.Gadgets`:
`PauliFrame.transversalZ_readout_of_amplitude_ne_zero` shows that every measured string of nonzero
amplitude of a noisy CSS basis codeword decodes to the ideal logical outcome (the unambiguous
decoding step of the proof of Theorem 11.6); `PauliFrame.hat_catStab`,
`PauliFrame.hat_steaneZeroCSS` and `PauliFrame.hat_steanePlusCSS` identify the frame stabilizers
`catHat`, `zeroHat`, `plusHat` with those of `Gadget.catStab`, `Gadget.steaneZeroCSS` and
`Gadget.steanePlusCSS`; and `PauliFrame.catState_of_decodes`,
`PauliFrame.steaneZeroState_of_decodes`, `PauliFrame.steanePlusState_of_decodes` turn the frame
conditions on the ancillas into the form `F |anc⟩` with `wt F ≤ s` used in the book.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 11.6, Sections 12.1.2–12.1.5 (Theorem 12.1, Lemma 12.2), Claim 12.4,
Section 12.3.2 and Theorem 12.5, Section 12.4.2 and Theorem 12.6.
-/

open Finset Matrix

namespace PauliFrame

/-! ### Classical decoding of measured words -/

section WordDecoding

variable {ι ρ : Type*} [Fintype ι]

/-- The Hamming weight is subadditive. -/
theorem hammingNorm_add_le' (a b : ι → F2) :
    hammingNorm (a + b) ≤ hammingNorm a + hammingNorm b := by
  classical
  refine (hammingNorm_le_card_of_forall
    ((univ.filter fun i => a i ≠ 0) ∪ (univ.filter fun i => b i ≠ 0)) ?_).trans
    (card_union_le _ _)
  intro i hi
  rw [mem_union, not_or] at hi
  rw [Pi.add_apply, eq_zero_of_notMem_support hi.1, eq_zero_of_notMem_support hi.2, add_zero]

/-- The correction of a received word `m` by a syndrome decoder `δ` for the check matrix `H`:
the estimated error `δ (H m)` is removed (Gottesman, Section 4.2, used in Theorem 11.6). -/
def correct (H : Matrix ρ ι F2) (δ : (ρ → F2) → ι → F2) (m : ι → F2) : ι → F2 :=
  m + δ (H *ᵥ m)

/-- A syndrome decoder for the check matrix `H`: it returns a word with the given syndrome for
every syndrome (matching), and a word of weight at most `t` for the syndrome of a word of weight
at most `t` (bounded). -/
structure IsWordDecoder (H : Matrix ρ ι F2) (t : ℕ) (δ : (ρ → F2) → ι → F2) : Prop where
  matching : ∀ y, H *ᵥ δ (H *ᵥ y) = H *ᵥ y
  bounded : ∀ e, hammingNorm e ≤ t → hammingNorm (δ (H *ᵥ e)) ≤ t

/-- The minimum-weight decoder of `FTQCLean.Classical.Decoding` is a syndrome decoder in this
sense for every `t`. -/
theorem isWordDecoder_minWeightDecoder (H : Matrix ρ ι F2) (t : ℕ) :
    IsWordDecoder H t (LinearCode.minWeightDecoder H) :=
  ⟨fun y => LinearCode.mulVec_minWeightDecoder ⟨y, rfl⟩,
    fun _ he => (LinearCode.hammingNorm_minWeightDecoder_le rfl).trans he⟩

/-- **Degenerate bounded-distance decoding of a measured word.** Let `L = ker H` and `Cs ≤ L`,
and suppose every word of `L` of weight at most `2 t` lies in `Cs` (the `X`-distance of a CSS
code is at least `2 t + 1`, with `L = C_Z^⊥` and `Cs = C_X`). Then a word of `L` corrupted by at
most `t` bit flips is corrected to the same coset of `Cs`. -/
theorem correct_add_mem {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2}
    {L Cs : LinearCode F2 ι} (hH : LinearCode.ofCheck H = L)
    (hdist : ∀ x ∈ L, hammingNorm x < 2 * t + 1 → x ∈ Cs) (hδ : IsWordDecoder H t δ)
    {c w : ι → F2} (hc : c ∈ L) (hw : hammingNorm w ≤ t) : correct H δ (c + w) + c ∈ Cs := by
  have hHc : H *ᵥ c = 0 := LinearCode.mem_ofCheck.1 (hH ▸ hc)
  have hsyn : H *ᵥ (c + w) = H *ᵥ w := by rw [Matrix.mulVec_add, hHc, zero_add]
  have heq : correct H δ (c + w) + c = w + δ (H *ᵥ w) := by
    rw [correct, hsyn]
    f2_abel
  rw [heq]
  refine hdist _ ?_ ?_
  · rw [← hH, LinearCode.mem_ofCheck, Matrix.mulVec_add, hδ.matching, f2_add_self]
  · exact lt_of_le_of_lt ((hammingNorm_add_le' _ _).trans (Nat.add_le_add hw (hδ.bounded w hw)))
      (by omega)

/-- The logical readout of a corrected word: every parity check `zb ∈ Cs^⊥` reads the same bit
from the corrected word as from the ideal word `c`. -/
theorem dotProduct_correct_eq {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2}
    {L Cs : LinearCode F2 ι} (hH : LinearCode.ofCheck H = L)
    (hdist : ∀ x ∈ L, hammingNorm x < 2 * t + 1 → x ∈ Cs) (hδ : IsWordDecoder H t δ)
    {c w : ι → F2} (hc : c ∈ L) (hw : hammingNorm w ≤ t) {zb : ι → F2} (hz : zb ∈ Cs.dual) :
    zb ⬝ᵥ correct H δ (c + w) = zb ⬝ᵥ c := by
  have h0 : (correct H δ (c + w) + c) ⬝ᵥ zb = 0 :=
    LinearCode.mem_dual.1 hz _ (correct_add_mem hH hdist hδ hc hw)
  rw [add_dotProduct, dotProduct_comm _ zb, dotProduct_comm c zb] at h0
  rw [← sub_eq_zero, f2_sub]
  exact h0

end WordDecoding

/-! ### Theorem 11.6: transversal measurement of a CSS code -/

section Transversal

variable {ι ρ : Type*} [Fintype ι] (C : CSSCode ι)

/-- **Transversal `Z`-basis measurement followed by classical decoding** of a CSS code
(Gottesman, Section 11.4). The randomness of the ideal measurement is the ideal measured
codeword `x₀ ∈ C_Z^⊥` (eq. (11.27): a basis codeword is a uniform superposition over a coset of
`C_X` in `C_Z^⊥`). A branch is the word `μ` of outcome flips of the `n` single-qubit
measurements, with `hammingNorm μ` faulty locations. The input `X` errors flip the record. The
output assigns to every `Z`-type logical operator `zb ∈ C_X^⊥` its parity on the corrected
record. -/
def transversalZ (H : Matrix ρ ι F2) (δ : (ρ → F2) → ι → F2) :
    MeasGadget ι C.C_Z.dual (ι → F2) (C.C_X.dual → F2) where
  outcome x₀ e μ zb := (zb : ι → F2) ⬝ᵥ correct H δ ((x₀ : ι → F2) + Symp.x e + μ)
  faults μ := hammingNorm μ

/-- The ideal logical `Z` measurement of the decoded state: the logical parities of the ideal
measured codeword, shifted by the `X` part of the logical frame. -/
def transversalZIdeal : C.C_Z.dual → Symp ι F2 → C.C_X.dual → F2 :=
  fun x₀ l zb => (zb : ι → F2) ⬝ᵥ ((x₀ : ι → F2) + Symp.x l)

/-- **Transversal `X`-basis measurement followed by classical decoding** of a CSS code: the
Hadamard-dual of `transversalZ`, reading `X`-type logical operators `xb ∈ C_Z^⊥` from the
`X`-basis record `z₀ ∈ C_X^⊥` flipped by the input `Z` errors. -/
def transversalX (H : Matrix ρ ι F2) (δ : (ρ → F2) → ι → F2) :
    MeasGadget ι C.C_X.dual (ι → F2) (C.C_Z.dual → F2) where
  outcome z₀ e μ xb := (xb : ι → F2) ⬝ᵥ correct H δ ((z₀ : ι → F2) + Symp.z e + μ)
  faults μ := hammingNorm μ

/-- The ideal logical `X` measurement of the decoded state. -/
def transversalXIdeal : C.C_X.dual → Symp ι F2 → C.C_Z.dual → F2 :=
  fun z₀ l xb => (xb : ι → F2) ⬝ᵥ ((z₀ : ι → F2) + Symp.z l)

/-- **Theorem 11.6 (transversal measurement is fault tolerant, `Z` basis).** For every CSS code of
distance at least `2 t + 1` and every bounded syndrome decoder `δ` for a check matrix `H` of
`C_Z^⊥`, transversal `Z` measurement followed by classical decoding satisfies the MCP: if the
input is at most `r` errors away from the logical frame `l` and `r + s ≤ t`, every logical `Z`
parity of the decoded record equals the ideal measurement outcome of the decoded state. -/
theorem transversalZ_isMCP {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2}
    (hH : LinearCode.ofCheck H = C.C_Z.dual) (hd : C.toStabCode.DistGE (2 * t + 1))
    (hδ : IsWordDecoder H t δ) :
    (transversalZ C H δ).IsMCP C.toStabCode.hat t (transversalZIdeal C) := by
  intro x₀ r e l μ hl hdec hrs
  obtain ⟨f, hf, hm⟩ := hdec
  have hlx := (CSSCode.mem_dual_hat_toStabCode.1 hl).1
  have hmx := (CSSCode.mem_hat_toStabCode.1 hm).1
  have hdist := (CSSCode.distGE_toStabCode_iff.1 hd).1
  funext zb
  set c : ι → F2 := (x₀ : ι → F2) + Symp.x l + Symp.x (e + f + l) with hc
  have hrec : (x₀ : ι → F2) + Symp.x e + μ = c + (Symp.x f + μ) := by
    rw [hc, map_add, map_add]
    f2_abel
  have hcL : c ∈ C.C_Z.dual :=
    C.C_Z.dual.add_mem (C.C_Z.dual.add_mem x₀.property hlx) (C.orth hmx)
  have hw : hammingNorm (Symp.x f + μ) ≤ t := by
    have := hammingNorm_add_le' (Symp.x f) μ
    have := Symp.hammingNorm_x_le_weight f
    change r + hammingNorm μ ≤ t at hrs
    omega
  change (zb : ι → F2) ⬝ᵥ correct H δ ((x₀ : ι → F2) + Symp.x e + μ) =
    (zb : ι → F2) ⬝ᵥ ((x₀ : ι → F2) + Symp.x l)
  rw [hrec, dotProduct_correct_eq hH hdist hδ hcL hw zb.property, hc, dotProduct_add _ _ (Symp.x _),
    dotProduct_comm (zb : ι → F2) (Symp.x (e + f + l)), LinearCode.mem_dual.1 zb.property _ hmx,
    add_zero]

/-- **Theorem 11.6, `X` basis.** Transversal `X` measurement followed by classical decoding with
a bounded syndrome decoder for a check matrix of `C_X^⊥` satisfies the MCP for the logical `X`
measurement of all encoded qubits. -/
theorem transversalX_isMCP {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2}
    (hH : LinearCode.ofCheck H = C.C_X.dual) (hd : C.toStabCode.DistGE (2 * t + 1))
    (hδ : IsWordDecoder H t δ) :
    (transversalX C H δ).IsMCP C.toStabCode.hat t (transversalXIdeal C) := by
  intro z₀ r e l μ hl hdec hrs
  obtain ⟨f, hf, hm⟩ := hdec
  have hlz := (CSSCode.mem_dual_hat_toStabCode.1 hl).2
  have hmz := (CSSCode.mem_hat_toStabCode.1 hm).2
  have hdist := (CSSCode.distGE_toStabCode_iff.1 hd).2
  funext xb
  set c : ι → F2 := (z₀ : ι → F2) + Symp.z l + Symp.z (e + f + l) with hc
  have hrec : (z₀ : ι → F2) + Symp.z e + μ = c + (Symp.z f + μ) := by
    rw [hc, map_add, map_add]
    f2_abel
  have hcL : c ∈ C.C_X.dual :=
    C.C_X.dual.add_mem (C.C_X.dual.add_mem z₀.property hlz) (C.C_Z_le_C_X_dual hmz)
  have hw : hammingNorm (Symp.z f + μ) ≤ t := by
    have := hammingNorm_add_le' (Symp.z f) μ
    have := Symp.hammingNorm_z_le_weight f
    change r + hammingNorm μ ≤ t at hrs
    omega
  change (xb : ι → F2) ⬝ᵥ correct H δ ((z₀ : ι → F2) + Symp.z e + μ) =
    (xb : ι → F2) ⬝ᵥ ((z₀ : ι → F2) + Symp.z l)
  rw [hrec, dotProduct_correct_eq hH hdist hδ hcL hw xb.property, hc, dotProduct_add _ _ (Symp.z _),
    dotProduct_comm (xb : ι → F2) (Symp.z (e + f + l)), LinearCode.mem_dual.1 xb.property _ hmz,
    add_zero]

end Transversal

/-! ### Lemma 12.2 and Claim 12.4: one cat-state measurement -/

section MeasStep

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)}

/-- The frame behaviour of one non-destructive measurement of the Pauli `M` with `s` faults
(Gottesman, eqs. (12.7)–(12.10) and Claim 12.4): the data frame changes by a multiple of `M` and
by a Pauli of weight at most `s`, and when there are no faults the reported bit is the
commutation bit of the incoming frame with `M` (relative to the ideal outcome). -/
structure MeasStep (M e : Symp ι F2) (s : ℕ) (e' : Symp ι F2) (b : F2) : Prop where
  data : ∃ (a : F2) (g : Symp ι F2), Symp.weight g ≤ s ∧ e' = e + a • M + g
  bit : s = 0 → b = Symp.form e M

/-- **Eqs. (12.7) and (12.10) in frame form.** A measurement step with `s` faults turns a state
`r` errors away from the logical frame `l` into one `r + s` errors away from `l + a M`: the
`(r + s)`-filter passes and, after the ideal decoder, the logical state changes only by the
measured operator (it is decohered in its eigenbasis). -/
theorem MeasStep.decodes {M e e' : Symp ι F2} {s : ℕ} {b : F2} (h : MeasStep M e s e' b)
    {r : ℕ} {l : Symp ι F2} (hd : Decodes V r e l) :
    ∃ a : F2, Decodes V (r + s) e' (l + a • M) := by
  obtain ⟨a, g, hg, rfl⟩ := h.data
  obtain ⟨f, hf, hm⟩ := hd
  refine ⟨a, f + g, (Symp.weight_add_le f g).trans (Nat.add_le_add hf hg), ?_⟩
  have : e + a • M + g + (f + g) + (l + a • M) = e + f + l := by f2_abel
  rw [this]
  exact hm

/-- **Eq. (12.8).** A fault-free measurement step of `M ∈ N(S)` on a state with no errors and
logical frame `l` reports the ideal outcome `form l M`. -/
theorem MeasStep.bit_eq_of_decodes_zero {M e e' : Symp ι F2} {b : F2} (h : MeasStep M e 0 e' b)
    (hM : M ∈ Symp.dual V) {l : Symp ι F2} (hd : Decodes V 0 e l) : b = Symp.form l M := by
  rw [h.bit rfl]
  exact form_eq_of_add_mem hM (decodes_zero_iff.1 hd)

end MeasStep

section Cat

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Pauli operators on the cat qubits transported to the data qubits along `pos`: the
component on cat qubit `k` lands on data qubit `pos k`. -/
def push (pos : κ → ι) : Symp κ F2 →ₗ[F2] Symp ι F2 where
  toFun v := Symp.mk (fun i => ∑ k ∈ univ.filter (fun k => pos k = i), Symp.x v k)
    (fun i => ∑ k ∈ univ.filter (fun k => pos k = i), Symp.z v k)
  map_add' v w := by
    apply Symp.ext_xz <;> funext i <;>
      simp only [Symp.x_mk, Symp.z_mk, map_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by
    apply Symp.ext_xz <;> funext i <;>
      simp only [Symp.x_mk, Symp.z_mk, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]

omit [Fintype ι] in
theorem x_push (pos : κ → ι) (v : Symp κ F2) (i : ι) :
    Symp.x (push pos v) i = ∑ k ∈ univ.filter (fun k => pos k = i), Symp.x v k := rfl

omit [Fintype ι] in
theorem z_push (pos : κ → ι) (v : Symp κ F2) (i : ι) :
    Symp.z (push pos v) i = ∑ k ∈ univ.filter (fun k => pos k = i), Symp.z v k := rfl

theorem sum_mul_push (pos : κ → ι) (a : ι → F2) (b : κ → F2) :
    ∑ i, a i * ∑ k ∈ univ.filter (fun k => pos k = i), b k = ∑ k, a (pos k) * b k := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise univ pos (fun k => a (pos k) * b k)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2]

/-- The commutation bit of a data frame with a transported Pauli is the sum of the local
commutation bits at the sites `pos k`. -/
theorem form_push (pos : κ → ι) (e : Symp ι F2) (v : Symp κ F2) :
    Symp.form e (push pos v) =
      ∑ k, (Symp.z e (pos k) * Symp.x v k + Symp.x e (pos k) * Symp.z v k) := by
  rw [Symp.form_apply, f2_sub, Finset.sum_add_distrib]
  simp only [dotProduct, x_push, z_push, sum_mul_push]

/-- Transport does not increase the weight. -/
theorem weight_push_le (pos : κ → ι) (v : Symp κ F2) :
    Symp.weight (push pos v) ≤ Symp.weight v := by
  refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_image_le (s := Symp.support v)
    (f := pos))
  by_contra hn
  have hk : ∀ k ∈ univ.filter (fun k => pos k = i), v (Sum.inl k) = 0 ∧ v (Sum.inr k) = 0 := by
    intro k hk
    refine Symp.notMem_support.1 fun hks => hn ?_
    rw [← (Finset.mem_filter.1 hk).2]
    exact Finset.mem_image_of_mem pos hks
  refine Symp.notMem_support.2 ⟨?_, ?_⟩ hi
  · exact Finset.sum_eq_zero fun k hk' => (hk k hk').1
  · exact Finset.sum_eq_zero fun k hk' => (hk k hk').2

/-- The Pauli applied to the data by the controlled gates when the controls carry the `X`
pattern `a`: the controlled Pauli `v k` acts exactly when `a k = 1`. -/
def mask (a : κ → F2) (v : Symp κ F2) : Symp κ F2 :=
  Symp.mk (a * Symp.x v) (a * Symp.z v)

omit [Fintype κ] in
theorem mask_add_left (a b : κ → F2) (v : Symp κ F2) : mask (a + b) v = mask a v + mask b v := by
  simp only [mask, add_mul, Symp.mk_add]

omit [Fintype κ] in
theorem mask_const (c : F2) (v : Symp κ F2) : mask (fun _ => c) v = c • v := by
  apply Symp.ext_xz <;> funext k <;> simp [mask]

/-- The stabilizer space of the cat state `|0…0⟩ + |1…1⟩` (Gottesman, Section 12.1.2): the
`X` part is constant (`X^{⊗ w}` or the identity) and the `Z` part has even weight (products of
`Z_i Z_j`). -/
def catHat (κ : Type*) [Fintype κ] : Submodule F2 (Symp κ F2) where
  carrier := {c | (∀ k k', Symp.x c k = Symp.x c k') ∧ ∑ k, Symp.z c k = 0}
  add_mem' {a b} ha hb :=
    ⟨fun k k' => by simp only [map_add, Pi.add_apply, ha.1 k k', hb.1 k k'],
      by simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' c a ha :=
    ⟨fun k k' => by simp only [map_smul, Pi.smul_apply, ha.1 k k'],
      by simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.2, mul_zero]⟩

/-- A cat-state measurement circuit for one Pauli operator (Gottesman, Section 12.1.2,
Figure 12.2): the cat qubit `k` controls the single-qubit Pauli `ctrl` restricted to `k` on the
data qubit `pos k`; then every cat qubit is measured in the `X` basis and the parity of the
outcomes is reported. The measured Pauli is `push pos ctrl`. -/
structure CatCircuit (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- The data qubit touched by the gate of each cat qubit. -/
  pos : κ → ι
  /-- Each data qubit is touched by at most one gate. -/
  pos_injective : Function.Injective pos
  /-- The single-qubit Pauli applied by each controlled gate. -/
  ctrl : Symp κ F2

/-- The faults of one cat-state measurement apart from the cat preparation: Pauli faults after
the controlled gates (cat side and data side of gate `k`) and flips of the `X`-basis outcomes. -/
structure CatFaults (κ : Type*) [Fintype κ] where
  /-- The cat-qubit part of the fault after each controlled gate. -/
  gateCat : Symp κ F2
  /-- The data-qubit part of the fault after each controlled gate. -/
  gateData : Symp κ F2
  /-- The flips of the cat measurement outcomes. -/
  flip : κ → F2

/-- The number of faulty gate and measurement locations. -/
def CatFaults.count [DecidableEq κ] (φ : CatFaults κ) : ℕ :=
  (Symp.support φ.gateCat ∪ Symp.support φ.gateData).card + hammingNorm φ.flip

namespace CatCircuit

variable (C : CatCircuit ι κ)

/-- The measured Pauli operator. -/
def pauli : Symp ι F2 := push C.pos C.ctrl

/-- The data frame after the measurement: the incoming frame, the `X` errors of the cat state
copied through the controlled gates, and the data part of the gate faults. -/
def dataOut (e : Symp ι F2) (cat : Symp κ F2) (φ : CatFaults κ) : Symp ι F2 :=
  e + push C.pos (mask (Symp.x cat) C.ctrl) + push C.pos φ.gateData

/-- The `Z` frame of cat qubit `k` before its measurement: its own `Z` error, the `Z` copied back
by the controlled gate when the data error at `pos k` anticommutes with the controlled Pauli, and
the cat part of the gate fault. -/
def catZ (e : Symp ι F2) (cat : Symp κ F2) (φ : CatFaults κ) (k : κ) : F2 :=
  Symp.z cat k + (Symp.z e (C.pos k) * Symp.x C.ctrl k + Symp.x e (C.pos k) * Symp.z C.ctrl k) +
    Symp.z φ.gateCat k

/-- The reported bit (relative to the ideal outcome): the parity of the flips of all `X`-basis
outcomes. -/
def bit (e : Symp ι F2) (cat : Symp κ F2) (φ : CatFaults κ) : F2 :=
  ∑ k, (C.catZ e cat φ k + φ.flip k)

theorem bit_eq (e : Symp ι F2) (cat : Symp κ F2) (φ : CatFaults κ) :
    C.bit e cat φ = Symp.form e C.pauli + ∑ k, (Symp.z cat k + Symp.z φ.gateCat k + φ.flip k) := by
  rw [bit, pauli, form_push, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [catZ]
  ring

variable [DecidableEq κ]

/-- **Lemma 12.2 and Claim 12.4 (single cat-state measurement).** If the cat state is at most
`s_c` errors away from the ideal cat state (a verified cat state; `catHat` is its stabilizer) and
the gates and measurements have `φ.count` faults, then the measurement is a `MeasStep` of the
Pauli `C.pauli` with `s_c + φ.count` faults: the data frame changes by a multiple of the measured
Pauli and by an error of weight at most `s_c + φ.count` (no hook errors), and a fault-free
measurement reports the commutation bit of the incoming error with the measured Pauli. -/
theorem measStep {s : ℕ} {cat : Symp κ F2} (hcat : Decodes (catHat κ) s cat 0) (e : Symp ι F2)
    (φ : CatFaults κ) : MeasStep C.pauli e (s + φ.count) (C.dataOut e cat φ) (C.bit e cat φ) := by
  obtain ⟨f, hf, hm⟩ := hcat
  rw [add_zero] at hm
  obtain ⟨a, ha⟩ : ∃ a : F2, ∀ k, Symp.x (cat + f) k = a := by
    by_cases hκ : Nonempty κ
    · obtain ⟨k₀⟩ := hκ
      exact ⟨_, fun k => hm.1 k k₀⟩
    · exact ⟨0, fun k => (hκ ⟨k⟩).elim⟩
  have hx : Symp.x cat = Symp.x f + fun _ => a := by
    funext k
    have hk := ha k
    rw [map_add, Pi.add_apply] at hk
    rw [Pi.add_apply, ← hk]
    f2_abel
  refine ⟨⟨a, push C.pos (mask (Symp.x f) C.ctrl + φ.gateData), ?_, ?_⟩, fun h0 => ?_⟩
  · refine (weight_push_le _ _).trans ((weight_le_card_of_forall
      (Symp.support f ∪ (Symp.support φ.gateCat ∪ Symp.support φ.gateData)) ?_).trans ?_)
    · intro k hk
      simp only [mem_union, not_or] at hk
      obtain ⟨h1, -, h3⟩ := hk
      have hf0 := Symp.notMem_support.1 h1
      have hd0 := Symp.notMem_support.1 h3
      simp [mask, hf0.1, hd0.1, hd0.2]
    · have h1 := card_union_le (Symp.support f) (Symp.support φ.gateCat ∪ Symp.support φ.gateData)
      have h2 : Symp.weight f = (Symp.support f).card := rfl
      unfold CatFaults.count
      omega
  · rw [dataOut, hx, mask_add_left, mask_const, map_add, map_smul, map_add, pauli]
    f2_abel
  · have hs : s = 0 := by omega
    have hc : φ.count = 0 := by omega
    subst hs
    have hf0 : f = 0 := Symp.weight_eq_zero.1 (Nat.le_zero.1 hf)
    rw [hf0, add_zero] at hm
    unfold CatFaults.count at hc
    have hcard : (Symp.support φ.gateCat ∪ Symp.support φ.gateData).card = 0 := by omega
    have hg : Symp.support φ.gateCat = ∅ :=
      (Finset.union_eq_empty.1 (Finset.card_eq_zero.1 hcard)).1
    have hfl : φ.flip = 0 := hammingNorm_eq_zero.1 (by omega)
    rw [Symp.support_eq_empty] at hg
    rw [bit_eq, hg, hfl]
    simp only [map_zero, Pi.zero_apply, add_zero, hm.2]

/-- **Eqs. (12.7) and (12.10) for the cat circuit.** With a verified cat state of `s_c` errors
and `φ.count` gate and measurement faults, a state `r` errors away from the logical frame `l`
leaves the measurement `r + s_c + φ.count` errors away from `l + a M`. -/
theorem decodes_dataOut {V : Submodule F2 (Symp ι F2)} {s r : ℕ} {cat : Symp κ F2}
    (hcat : Decodes (catHat κ) s cat 0) {e l : Symp ι F2} (hd : Decodes V r e l)
    (φ : CatFaults κ) :
    ∃ a : F2, Decodes V (r + (s + φ.count)) (C.dataOut e cat φ) (l + a • C.pauli) :=
  (C.measStep hcat e φ).decodes hd

end CatCircuit

end Cat

/-! ### Theorem 12.1: repeated measurement with majority vote -/

section Repeated

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Ψ Φ : Type*}

/-- A single non-destructive measurement gadget of one Pauli operator in the frame model: the
output frame, the reported bit (relative to the ideal outcome) and the number of faults of each
branch. -/
structure StepGadget (ι Ψ : Type*) [Fintype ι] where
  /-- The data frame after the measurement. -/
  out : Symp ι F2 → Ψ → Symp ι F2
  /-- The reported bit. -/
  bit : Symp ι F2 → Ψ → F2
  /-- The number of faulty locations. -/
  faults : Ψ → ℕ

/-- Every branch with at most `t` faults is a `MeasStep` of `M`. -/
def StepGadget.IsMeasStep (G : StepGadget ι Ψ) (M : Symp ι F2) (t : ℕ) : Prop :=
  ∀ e ψ, G.faults ψ ≤ t → MeasStep M e (G.faults ψ) (G.out e ψ) (G.bit e ψ)

/-- The cat-state measurement circuit with a cat preparation gadget `Gc`, as a step gadget. -/
def CatCircuit.gadget {κ Φc : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C : CatCircuit ι κ) (Gc : PrepGadget κ Φc) : StepGadget ι (Φc × CatFaults κ) where
  out e ψ := C.dataOut e (Gc.out ψ.1) ψ.2
  bit e ψ := C.bit e (Gc.out ψ.1) ψ.2
  faults ψ := Gc.faults ψ.1 + ψ.2.count

/-- A cat-state measurement with a verified cat preparation (with `s_c ≤ t` faults the cat is at
most `s_c` errors away from the ideal cat state) is a measurement step. -/
theorem CatCircuit.gadget_isMeasStep {κ Φc : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C : CatCircuit ι κ) {Gc : PrepGadget κ Φc} {t : ℕ}
    (hGc : ∀ φ, Gc.faults φ ≤ t → Decodes (catHat κ) (Gc.faults φ) (Gc.out φ) 0) :
    (C.gadget Gc).IsMeasStep C.pauli t := by
  intro e ψ hψ
  exact C.measStep (hGc ψ.1 (le_trans (Nat.le_add_right _ _) hψ)) e ψ.2

/-- The data frames of the repeated measurement: measurement `i` (branch `ψ i`) followed by the
error-correction gadget `i` (branch `φ i`). -/
def repTraj (G : StepGadget ι Ψ) (E : ECGadget ι Φ) (e : Symp ι F2) (ψ : ℕ → Ψ) (φ : ℕ → Φ) :
    ℕ → Symp ι F2
  | 0 => e
  | i + 1 => E.out (G.out (repTraj G E e ψ φ i) (ψ i)) (φ i)

/-- The majority of the bits `b 0, …, b (n - 1)`. -/
def majority (n : ℕ) (b : ℕ → F2) : F2 :=
  if n < 2 * ((range n).filter fun i => b i = 1).card then 1 else 0

/-- If at most `t` of `2 t + 1` bits differ from `c`, the majority is `c`. -/
theorem majority_eq {t : ℕ} {b : ℕ → F2} {c : F2}
    (h : ((range (2 * t + 1)).filter fun i => b i ≠ c).card ≤ t) : majority (2 * t + 1) b = c := by
  have htot := Finset.card_filter_add_card_filter_not (s := range (2 * t + 1))
    (fun i => b i = 1)
  rw [card_range] at htot
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · have hA : ((range (2 * t + 1)).filter fun i => b i = 1) =
        (range (2 * t + 1)).filter fun i => b i ≠ 0 := by
      refine Finset.filter_congr fun i _ => ⟨fun h1 => by rw [h1]; decide, F2.eq_one_of_ne_zero⟩
    rw [majority, hA]
    split_ifs with hc
    · omega
    · rfl
  · have h' : ((range (2 * t + 1)).filter fun i => ¬b i = 1).card ≤ t := h
    rw [majority]
    split_ifs with hc
    · rfl
    · omega

/-- The number of nonzero terms is at most the sum. -/
theorem card_filter_ne_zero_le_sum (s : Finset ℕ) (f : ℕ → ℕ) :
    (s.filter fun i => f i ≠ 0).card ≤ ∑ i ∈ s, f i := by
  rw [Finset.card_eq_sum_ones]
  calc ∑ _ ∈ s.filter fun i => f i ≠ 0, 1 ≤ ∑ i ∈ s.filter fun i => f i ≠ 0, f i :=
        Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2
    _ ≤ ∑ i ∈ s, f i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- **The repeated measurement gadget** (Gottesman, Section 12.1.4, Figure 12.5): `2 t + 1`
measurements of the same Pauli, separated by `2 t` error-correction gadgets, with the majority
outcome. A branch lists the branches of all measurements and all EC gadgets. -/
def repeatedMeas (G : StepGadget ι Ψ) (E : ECGadget ι Φ) (t : ℕ) :
    MeasGadget ι Unit ((ℕ → Ψ) × (ℕ → Φ)) F2 where
  outcome _ e br := majority (2 * t + 1) fun i => G.bit (repTraj G E e br.1 br.2 i) (br.1 i)
  faults br := (∑ i ∈ range (2 * t + 1), G.faults (br.1 i)) + ∑ i ∈ range (2 * t), E.faults (br.2 i)

/-- **Theorem 12.1 (repeated measurement satisfies the MCP).** On a code of distance at least
`2 t + 1`, let `G` be a non-destructive measurement of the logical Pauli `P ∈ N(S)` obeying
eqs. (12.7)–(12.8) (`IsMeasStep`) and `E` a fault-tolerant EC gadget (ECRP + ECCP). Then `2 t + 1`
repetitions of `G` separated by `E`, with the majority outcome, satisfy the MCP: when the input is
at most `r` errors away from the logical frame `l` and the total number of faults `s` satisfies
`r + s ≤ t`, the outcome is the ideal one, `form l P`. -/
theorem repeatedMeas_isMCP (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (2 * t + 1))
    {P : Symp ι F2} (hP : P ∈ Symp.dual V) {G : StepGadget ι Ψ} {E : ECGadget ι Φ}
    (hG : G.IsMeasStep P t) (hE : E.IsFTEC V t) :
    (repeatedMeas G E t).IsMCP V t (fun _ l => Symp.form l P) := by
  rintro - r e l ⟨ψ, φ⟩ hl hdec hrs
  change r + ((∑ i ∈ range (2 * t + 1), G.faults (ψ i)) +
    ∑ i ∈ range (2 * t), E.faults (φ i)) ≤ t at hrs
  set T := repTraj G E e ψ φ with hT
  -- `ρ i` is the number of errors left by the gadget before measurement `i`
  set ρ : ℕ → ℕ := fun i => if i = 0 then r else E.faults (φ (i - 1)) with hρ
  set b : ℕ → ℕ := fun i => ρ i + G.faults (ψ i) with hb
  have hsum : ∑ i ∈ range (2 * t + 1), b i ≤ t := by
    rw [hb, Finset.sum_add_distrib, Finset.sum_range_succ']
    have : ∑ i ∈ range (2 * t), ρ (i + 1) = ∑ i ∈ range (2 * t), E.faults (φ i) :=
      Finset.sum_congr rfl fun i _ => by simp [hρ]
    rw [this]
    simp only [hρ, ↓reduceIte]
    omega
  have hpair : ∀ i, i + 1 ≤ 2 * t → b i + b (i + 1) ≤ t := by
    intro i hi
    refine le_trans ?_ hsum
    rw [← Finset.sum_pair (f := b) (Nat.ne_of_lt (Nat.lt_succ_self i))]
    exact Finset.sum_le_sum_of_subset fun j hj => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Finset.mem_range.2 (by omega)
      · rw [Finset.mem_singleton.1 hj]; exact Finset.mem_range.2 (by omega)
  have hone : ∀ i, i ≤ 2 * t → b i ≤ t := fun i hi =>
    le_trans (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))) hsum
  have hlog : ∀ a : F2, l + a • P ∈ Symp.dual V := fun a =>
    (Symp.dual V).add_mem hl ((Symp.dual V).smul_mem a hP)
  -- the invariant: before measurement `i` the state is `ρ i` errors away from `l + a P`
  have hinv : ∀ i, i ≤ 2 * t → ∃ a : F2, Decodes V (ρ i) (T i) (l + a • P) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      simpa [hρ, hT, repTraj] using hdec
    | succ i ih =>
      intro hi
      obtain ⟨a, ha⟩ := ih (by omega)
      have hGi : G.faults (ψ i) ≤ t := le_trans (Nat.le_add_left _ _) (hone i (by omega))
      obtain ⟨a', ha'⟩ := (hG (T i) (ψ i) hGi).decodes ha
      have hbnd : ρ i + G.faults (ψ i) + E.faults (φ i) ≤ t := by
        have h1 := hpair i hi
        simp only [hb, hρ, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte] at h1
        simp only [hρ] at h1 ⊢
        omega
      have hl'' : l + a • P + a' • P ∈ Symp.dual V :=
        (Symp.dual V).add_mem (hlog a) ((Symp.dual V).smul_mem a' hP)
      have hE' := hE.decodes hV hd hl'' ha' hbnd
      refine ⟨a + a', ?_⟩
      have hρs : ρ (i + 1) = E.faults (φ i) := by simp [hρ]
      rw [hρs, add_smul, ← add_assoc]
      exact hE'
  -- good rounds report the ideal outcome
  have hgood : ∀ i, i ≤ 2 * t → b i = 0 → G.bit (T i) (ψ i) = Symp.form l P := by
    intro i hi hbi
    obtain ⟨a, ha⟩ := hinv i hi
    have hρ0 : ρ i = 0 := by simp only [hb] at hbi; omega
    have hG0 : G.faults (ψ i) = 0 := by simp only [hb] at hbi; omega
    rw [hρ0] at ha
    have hstep := hG (T i) (ψ i) (by omega)
    rw [hG0] at hstep
    rw [hstep.bit_eq_of_decodes_zero hP ha, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, Symp.form_self, smul_zero, add_zero]
  change majority (2 * t + 1) (fun i => G.bit (T i) (ψ i)) = Symp.form l P
  refine majority_eq (le_trans ?_ (le_trans (card_filter_ne_zero_le_sum _ b) hsum))
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, fun hbi => hi.2 (hgood i ?_ hbi)⟩
  have := Finset.mem_range.1 hi.1
  omega

/-- **Theorem 12.1 for cat-state measurement.** A cat-state measurement circuit for a logical
Pauli `P = C.pauli ∈ N(S)` with a verified cat preparation, repeated `2 t + 1` times with any
fault-tolerant EC gadget in between and majority vote, satisfies the MCP. -/
theorem catRepeatedMeas_isMCP {κ Φc : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (2 * t + 1)) (C : CatCircuit ι κ)
    (hP : C.pauli ∈ Symp.dual V) {Gc : PrepGadget κ Φc}
    (hGc : ∀ φ, Gc.faults φ ≤ t → Decodes (catHat κ) (Gc.faults φ) (Gc.out φ) 0)
    {E : ECGadget ι Φ} (hE : E.IsFTEC V t) :
    (repeatedMeas (C.gadget Gc) E t).IsMCP V t (fun _ l => Symp.form l C.pauli) :=
  repeatedMeas_isMCP hV hd hP (C.gadget_isMeasStep hGc) hE

end Repeated

/-! ### Ancilla stabilizers of CSS codes -/

section CSSAncilla

variable {ι : Type*} [Fintype ι] (C : CSSCode ι)

/-- The stabilizer space of the encoded state `|0̄…0̄⟩` of a CSS code: `X` part in `C_X`, `Z` part
in `C_X^⊥` (the `Z` stabilizers together with all logical `Z` operators). -/
def zeroHat : Submodule F2 (Symp ι F2) :=
  C.C_X.comap Symp.x ⊓ C.C_X.dual.comap Symp.z

/-- The stabilizer space of the encoded state `|+̄…+̄⟩` of a CSS code: `X` part in `C_Z^⊥`, `Z`
part in `C_Z`. -/
def plusHat : Submodule F2 (Symp ι F2) :=
  C.C_Z.dual.comap Symp.x ⊓ C.C_Z.comap Symp.z

variable {C}

theorem mem_zeroHat {v : Symp ι F2} :
    v ∈ zeroHat C ↔ Symp.x v ∈ C.C_X ∧ Symp.z v ∈ C.C_X.dual := Iff.rfl

theorem mem_plusHat {v : Symp ι F2} :
    v ∈ plusHat C ↔ Symp.x v ∈ C.C_Z.dual ∧ Symp.z v ∈ C.C_Z := Iff.rfl

variable (C)

theorem hat_le_zeroHat : C.toStabCode.hat ≤ zeroHat C := fun _ hv =>
  ⟨(CSSCode.mem_hat_toStabCode.1 hv).1, C.C_Z_le_C_X_dual (CSSCode.mem_hat_toStabCode.1 hv).2⟩

theorem zeroHat_le_dual : zeroHat C ≤ Symp.dual C.toStabCode.hat := fun _ hv =>
  CSSCode.mem_dual_hat_toStabCode.2 ⟨C.orth hv.1, hv.2⟩

theorem hat_le_plusHat : C.toStabCode.hat ≤ plusHat C := fun _ hv =>
  ⟨C.orth (CSSCode.mem_hat_toStabCode.1 hv).1, (CSSCode.mem_hat_toStabCode.1 hv).2⟩

theorem plusHat_le_dual : plusHat C ≤ Symp.dual C.toStabCode.hat := fun _ hv =>
  CSSCode.mem_dual_hat_toStabCode.2 ⟨hv.1, C.C_Z_le_C_X_dual hv.2⟩

end CSSAncilla

/-! ### Theorem 12.5: Steane measurement -/

section SteaneMeas

variable {ι ρ Φa : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι)

/-- A transversal two-qubit gate layer with faults `gateData` (first block) and `gateAnc`
(second block) after the gates has this many faulty locations: the gates acting on sites where
either part is not the identity. -/
def gateCount (gateData gateAnc : Symp ι F2) : ℕ :=
  (Symp.support gateData ∪ Symp.support gateAnc).card

/-- The branch of a Steane measurement: the branch of the ancilla preparation, the faults after
the transversal `CNOT` and the flips of the ancilla measurement. -/
structure SteaneMeasFaults (ι Φa : Type*) [Fintype ι] where
  /-- The branch of the ancilla preparation gadget. -/
  anc : Φa
  /-- The data part of the faults after the transversal `CNOT`. -/
  gateData : Symp ι F2
  /-- The ancilla part of the faults after the transversal `CNOT`. -/
  gateAnc : Symp ι F2
  /-- The flips of the transversal ancilla measurement. -/
  flip : ι → F2

/-- **Steane measurement** of the logical `Z` operators of a CSS code (Gottesman, Section 12.3.2,
Figure 12.10): an ancilla `|0̄⟩` from the preparation gadget `A`, a transversal `CNOT` from the
data (control) to the ancilla (target), transversal `Z` measurement of the ancilla and classical
decoding. The `CNOT` copies the data `X` frame to the ancilla and the ancilla `Z` frame back to
the data. -/
def steaneMeas (H : Matrix ρ ι F2) (δ : (ρ → F2) → ι → F2) (A : PrepGadget ι Φa) :
    NDMeasGadget ι C.C_Z.dual (SteaneMeasFaults ι Φa) (C.C_X.dual → F2) where
  outcome x₀ e φ zb := (zb : ι → F2) ⬝ᵥ correct H δ
    ((x₀ : ι → F2) + (Symp.x (A.out φ.anc) + Symp.x e + Symp.x φ.gateAnc) + φ.flip)
  faults φ := A.faults φ.anc + gateCount φ.gateData φ.gateAnc + hammingNorm φ.flip
  out _ e φ := e + Symp.mk 0 (Symp.z (A.out φ.anc)) + φ.gateData

theorem f2_eq_aux {α : Type*} [AddCommGroup α] [Module F2 α] (e x₁ g f x₂ l : α) :
    e + x₁ + g + (f + x₂ + g) + (l + (x₁ + x₂)) = e + f + l := by
  f2_abel

omit [Fintype ι] [DecidableEq ι] in
theorem mk_zero_add (u v : ι → F2) : Symp.mk 0 (u + v) = Symp.mk 0 u + Symp.mk 0 v := by
  rw [Symp.mk_add, add_zero]

omit [DecidableEq ι] in
/-- The `Z` part of a symplectic vector, as a `Z`-type vector, has no larger weight. -/
theorem weight_mk_zero_z_le (v : Symp ι F2) : Symp.weight (Symp.mk 0 (Symp.z v)) ≤ Symp.weight v :=
  weight_le_card_of_forall _ fun i hi => by
    simp [(Symp.notMem_support.1 hi).2]

theorem weight_le_gateCount_left (gateData gateAnc : Symp ι F2) :
    Symp.weight gateData ≤ gateCount gateData gateAnc :=
  Finset.card_le_card Finset.subset_union_left

theorem weight_le_gateCount_right (gateData gateAnc : Symp ι F2) :
    Symp.weight gateAnc ≤ gateCount gateData gateAnc :=
  Finset.card_le_card Finset.subset_union_right

variable {C}

/-- **Theorem 12.5, Steane measurement (non-destructive MCP, eq. (12.30)).** For a CSS code of
distance at least `2 t + 1`, a bounded syndrome decoder for a check matrix of `C_Z^⊥` and an
ancilla preparation satisfying PPP and PCP for `|0̄⟩`, Steane measurement reports the ideal logical
`Z` outcomes of the decoded input, and its output block is at most `r + s` errors away from the
input logical frame changed only by logical `Z` operators (the post-measurement stabilizer
`zeroHat C`). -/
theorem steaneMeas_isNDMCP {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2}
    {A : PrepGadget ι Φa} (hH : LinearCode.ofCheck H = C.C_Z.dual)
    (hd : C.toStabCode.DistGE (2 * t + 1)) (hδ : IsWordDecoder H t δ)
    (hAP : A.IsPPP C.toStabCode.hat t) (hAC : A.IsPCP (zeroHat C) t) :
    (steaneMeas C H δ A).IsNDMCP C.toStabCode.hat (zeroHat C) t (transversalZIdeal C) := by
  intro x₀ r e l φ hl hdec hrs
  change r + (A.faults φ.anc + gateCount φ.gateData φ.gateAnc + hammingNorm φ.flip) ≤ t at hrs
  obtain ⟨a', ha', hma⟩ := A.decodes_of_isPPP_of_isPCP (C.toStabCode.hat_le_dual)
    (hat_le_zeroHat C) (zeroHat_le_dual C) (StabCode.distGE_iff_frame.1 hd) hAP hAC φ.anc
    (by omega)
  rw [add_zero] at hma
  obtain ⟨f, hf, hm⟩ := hdec
  set a := A.out φ.anc with ha
  have hgA := weight_le_gateCount_right φ.gateData φ.gateAnc
  have hgD := weight_le_gateCount_left φ.gateData φ.gateAnc
  refine ⟨?_, ?_⟩
  · have hlx := (CSSCode.mem_dual_hat_toStabCode.1 hl).1
    have hmx := (CSSCode.mem_hat_toStabCode.1 hm).1
    have hax := (mem_zeroHat.1 hma).1
    have hdist := (CSSCode.distGE_toStabCode_iff.1 hd).1
    funext zb
    set c : ι → F2 := (x₀ : ι → F2) + Symp.x l + Symp.x (e + f + l) + Symp.x (a + a') with hc
    set w : ι → F2 := Symp.x f + Symp.x a' + Symp.x φ.gateAnc + φ.flip with hw
    have hrec : (x₀ : ι → F2) + (Symp.x a + Symp.x e + Symp.x φ.gateAnc) + φ.flip = c + w := by
      rw [hc, hw, map_add, map_add, map_add]
      f2_abel
    have hcL : c ∈ C.C_Z.dual :=
      C.C_Z.dual.add_mem (C.C_Z.dual.add_mem (C.C_Z.dual.add_mem x₀.property hlx) (C.orth hmx))
        (C.orth hax)
    have hwt : hammingNorm w ≤ t := by
      rw [hw]
      have h1 := hammingNorm_add_le' (Symp.x f + Symp.x a' + Symp.x φ.gateAnc) φ.flip
      have h2 := hammingNorm_add_le' (Symp.x f + Symp.x a') (Symp.x φ.gateAnc)
      have h3 := hammingNorm_add_le' (Symp.x f) (Symp.x a')
      have h4 := Symp.hammingNorm_x_le_weight f
      have h5 := Symp.hammingNorm_x_le_weight a'
      have h6 := Symp.hammingNorm_x_le_weight φ.gateAnc
      omega
    change (zb : ι → F2) ⬝ᵥ correct H δ
      ((x₀ : ι → F2) + (Symp.x a + Symp.x e + Symp.x φ.gateAnc) + φ.flip) =
      (zb : ι → F2) ⬝ᵥ ((x₀ : ι → F2) + Symp.x l)
    rw [hrec, dotProduct_correct_eq hH hdist hδ hcL hwt zb.property, hc,
      dotProduct_add _ _ (Symp.x _),
      dotProduct_add _ _ (Symp.x (e + f + l)), dotProduct_comm (zb : ι → F2) (Symp.x (a + a')),
      dotProduct_comm (zb : ι → F2) (Symp.x (e + f + l)), LinearCode.mem_dual.1 zb.property _ hmx,
      LinearCode.mem_dual.1 zb.property _ hax, add_zero, add_zero]
  · refine ⟨l + Symp.mk 0 (Symp.z (a + a')), ?_, f + Symp.mk 0 (Symp.z a') + φ.gateData, ?_, ?_⟩
    · rw [f2_add_self_left]
      exact ⟨by simp, (mem_zeroHat.1 hma).2⟩
    · have h1 := Symp.weight_add_le (f + Symp.mk 0 (Symp.z a')) φ.gateData
      have h2 := Symp.weight_add_le f (Symp.mk 0 (Symp.z a'))
      have h3 := weight_mk_zero_z_le a'
      change Symp.weight (f + Symp.mk 0 (Symp.z a') + φ.gateData) ≤
        r + (A.faults φ.anc + gateCount φ.gateData φ.gateAnc + hammingNorm φ.flip)
      omega
    · have : e + Symp.mk 0 (Symp.z a) + φ.gateData + (f + Symp.mk 0 (Symp.z a') + φ.gateData) +
          (l + Symp.mk 0 (Symp.z (a + a'))) = e + f + l := by
        rw [map_add, mk_zero_add]
        exact f2_eq_aux _ _ _ _ _ _
      change e + Symp.mk 0 (Symp.z a) + φ.gateData + (f + Symp.mk 0 (Symp.z a') + φ.gateData) +
          (l + Symp.mk 0 (Symp.z (a + a'))) ∈ C.toStabCode.hat
      rw [this]
      exact hm

/-- **Theorem 12.5, Steane measurement (MPP, eq. (12.31)).** With an ancilla preparation
satisfying PPP and PCP for `|0̄⟩`, an input passing the `r`-filter leaves Steane measurement
passing the `(r + s)`-filter. -/
theorem steaneMeas_isMPP {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2}
    {A : PrepGadget ι Φa} (hd : C.toStabCode.DistGE (2 * t + 1))
    (hAP : A.IsPPP C.toStabCode.hat t) (hAC : A.IsPCP (zeroHat C) t) :
    (steaneMeas C H δ A).IsMPP C.toStabCode.hat t := by
  intro x₀ r e φ hpass hrs
  change r + (A.faults φ.anc + gateCount φ.gateData φ.gateAnc + hammingNorm φ.flip) ≤ t at hrs
  obtain ⟨a', ha', hma⟩ := A.decodes_of_isPPP_of_isPCP (C.toStabCode.hat_le_dual)
    (hat_le_zeroHat C) (zeroHat_le_dual C) (StabCode.distGE_iff_frame.1 hd) hAP hAC φ.anc
    (by omega)
  rw [add_zero] at hma
  set a := A.out φ.anc with ha
  have hout : e + Symp.mk 0 (Symp.z a) + φ.gateData =
      e + (Symp.mk 0 (Symp.z a') + φ.gateData) + Symp.mk 0 (Symp.z (a + a')) := by
    rw [map_add, mk_zero_add]
    f2_abel
  change PassesFilter C.toStabCode.hat
    (r + (A.faults φ.anc + gateCount φ.gateData φ.gateAnc + hammingNorm φ.flip))
    (e + Symp.mk 0 (Symp.z a) + φ.gateData)
  rw [hout]
  refine ((hpass.add_weight (w := A.faults φ.anc + gateCount φ.gateData φ.gateAnc) ?_).mono
    (by omega)).add_mem_dual ?_
  · have h1 := Symp.weight_add_le (Symp.mk 0 (Symp.z a')) φ.gateData
    have h3 := weight_mk_zero_z_le a'
    have hgD := weight_le_gateCount_left φ.gateData φ.gateAnc
    omega
  · exact zeroHat_le_dual C ⟨by simp, (mem_zeroHat.1 hma).2⟩

end SteaneMeas

/-! ### Theorem 12.6: Knill measurement -/

section KnillMeas

variable {ι κ Φa : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)}

/-- The branch of a transversal Bell measurement between a data block and an ancilla block
(transversal `CNOT` from data to ancilla, `X` measurement of the data, `Z` measurement of the
ancilla): the faults after the `CNOT` gates and the flips of the two measurements. -/
structure BellFaults (ι : Type*) [Fintype ι] where
  /-- The data part of the faults after the transversal `CNOT`. -/
  gateData : Symp ι F2
  /-- The ancilla part of the faults after the transversal `CNOT`. -/
  gateAnc : Symp ι F2
  /-- The flips of the ancilla `Z` measurements. -/
  flipX : ι → F2
  /-- The flips of the data `X` measurements. -/
  flipZ : ι → F2

/-- The number of faulty locations of a transversal Bell measurement. -/
def BellFaults.count (g : BellFaults ι) : ℕ :=
  gateCount g.gateData g.gateAnc + hammingNorm g.flipX + hammingNorm g.flipZ

/-- The flip of the transversal Bell record caused by Pauli frames `e` on the data and `a` on the
ancilla and by the faults `g`. The record is written as a symplectic vector: its `x` part is read
from the ancilla `Z` measurements (flipped by the `X` frames, copied to the ancilla by the
`CNOT`), its `z` part from the data `X` measurements (flipped by the `Z` frames, copied back to the
data). -/
def bellRecord (e a : Symp ι F2) (g : BellFaults ι) : Symp ι F2 :=
  e + a + Symp.mk (Symp.x g.gateAnc + g.flipX) (Symp.z g.gateData + g.flipZ)

/-- The extra flip of the Bell record caused by the faults has weight at most their number. -/
theorem weight_bellFaults_le (g : BellFaults ι) :
    Symp.weight (Symp.mk (Symp.x g.gateAnc + g.flipX) (Symp.z g.gateData + g.flipZ)) ≤
      g.count := by
  classical
  refine (weight_mk_le_card ((Symp.support g.gateData ∪ Symp.support g.gateAnc) ∪
    ((univ.filter fun i => g.flipX i ≠ 0) ∪ (univ.filter fun i => g.flipZ i ≠ 0))) ?_).trans ?_
  · intro i hi
    simp only [mem_union, not_or] at hi
    obtain ⟨⟨hd, ha⟩, hx, hz⟩ := hi
    have hd0 := Symp.notMem_support.1 hd
    have ha0 := Symp.notMem_support.1 ha
    simp [ha0.1, hd0.2, eq_zero_of_notMem_support hx, eq_zero_of_notMem_support hz]
  · have h1 := card_union_le (Symp.support g.gateData ∪ Symp.support g.gateAnc)
      ((univ.filter fun i => g.flipX i ≠ 0) ∪ (univ.filter fun i => g.flipZ i ≠ 0))
    have h2 := card_union_le (univ.filter fun i => g.flipX i ≠ 0)
      (univ.filter fun i => g.flipZ i ≠ 0)
    unfold BellFaults.count gateCount
    simp only [hammingNorm]
    omega

/-- The branch of a Knill measurement: the ancilla preparation branch and the Bell measurement
faults. -/
structure KnillMeasFaults (ι Φa : Type*) [Fintype ι] where
  /-- The branch of the ancilla preparation gadget. -/
  anc : Φa
  /-- The faults of the transversal Bell measurement. -/
  bell : BellFaults ι

/-- **Knill measurement** of a logical Pauli `P` of an arbitrary stabilizer code (Gottesman,
Section 12.4.2, Figure 12.14): an ancilla block prepared by `A` in a logical eigenstate of `P`, a
transversal Bell measurement of data and ancilla, syndrome decoding of the Bell record with the
generators `M` and the decoder `δ`, and the logical Bell outcome of `P ⊗ P` read from the corrected
record. The randomness of the ideal measurement is the ideal Bell record `ρ₀ ∈ N(S)`. -/
def knillMeas (V : Submodule F2 (Symp ι F2)) (M : κ → Symp ι F2) (δ : (κ → F2) → Symp ι F2)
    (P : Symp ι F2) (A : PrepGadget ι Φa) :
    MeasGadget ι (Symp.dual V) (KnillMeasFaults ι Φa) F2 where
  outcome ρ₀ e φ :=
    let rec_ := (ρ₀ : Symp ι F2) + bellRecord e (A.out φ.anc) φ.bell
    Symp.form (rec_ + δ (syn M rec_)) P
  faults φ := A.faults φ.anc + φ.bell.count

/-- **Theorem 12.6, Knill measurement (MCP).** Let the generators `M` span the stabilizer space
`V` of a code of distance at least `2 t + 1`, let `δ` be a syndrome decoder, and let the ancilla
preparation satisfy PPP and PCP for a logical stabilizer state with stabilizer space `T`
(`V ≤ T ≤ N(S)`) of which `P` is a stabilizer (`P ∈ dual T`; e.g. `|0̄⟩` and a logical `Z`). Then
Knill measurement of `P` satisfies the MCP: its outcome is the ideal logical outcome
`form (ρ₀ + l) P` of the decoded input. -/
theorem knillMeas_isMCP {M : κ → Symp ι F2} {t : ℕ} {δ : (κ → F2) → Symp ι F2}
    {P : Symp ι F2} {T : Submodule F2 (Symp ι F2)} {A : PrepGadget ι Φa}
    (hV : V ≤ Symp.dual V) (hM : Submodule.span F2 (Set.range M) = V)
    (hd : DistGE V (2 * t + 1)) (hδ : IsSympDecoder M t δ) (hVT : V ≤ T)
    (hT : T ≤ Symp.dual V) (hP : P ∈ Symp.dual T) (hAP : A.IsPPP V t) (hAC : A.IsPCP T t) :
    (knillMeas V M δ P A).IsMCP V t (fun ρ₀ l => Symp.form ((ρ₀ : Symp ι F2) + l) P) := by
  intro ρ₀ r e l φ hl hdec hrs
  change r + (A.faults φ.anc + φ.bell.count) ≤ t at hrs
  obtain ⟨a', ha', hma⟩ :=
    A.decodes_of_isPPP_of_isPCP hV hVT hT hd hAP hAC φ.anc (by omega)
  rw [add_zero] at hma
  obtain ⟨f, hf, hm⟩ := hdec
  set a := A.out φ.anc with ha
  set gb := Symp.mk (Symp.x φ.bell.gateAnc + φ.bell.flipX) (Symp.z φ.bell.gateData + φ.bell.flipZ)
    with hgb
  set n : Symp ι F2 := (ρ₀ : Symp ι F2) + l + (e + f + l) + (a + a') with hn
  set w : Symp ι F2 := f + a' + gb with hw
  have hrec : (ρ₀ : Symp ι F2) + bellRecord e a φ.bell = n + w := by
    rw [bellRecord, hn, hw, hgb]
    f2_abel
  have hnN : n ∈ Symp.dual V :=
    (Symp.dual V).add_mem ((Symp.dual V).add_mem ((Symp.dual V).add_mem ρ₀.property hl) (hV hm))
      (hT hma)
  have hsyn : syn M (n + w) = syn M w := by
    rw [syn_add, syn_eq_zero_of_mem_dual (generators_mem hM) hnN, zero_add]
  have hwt : Symp.weight w ≤ t := by
    rw [hw]
    have h1 := Symp.weight_add_le (f + a') gb
    have h2 := Symp.weight_add_le f a'
    have h3 : Symp.weight gb ≤ φ.bell.count := by rw [hgb]; exact weight_bellFaults_le φ.bell
    omega
  have hcorr := hδ.add_mem hM hd hwt
  have hPV : ∀ v ∈ V, Symp.form v P = 0 := fun v hv => hP v (hVT hv)
  change Symp.form ((ρ₀ : Symp ι F2) + bellRecord e a φ.bell +
    δ (syn M ((ρ₀ : Symp ι F2) + bellRecord e a φ.bell))) P = Symp.form ((ρ₀ : Symp ι F2) + l) P
  rw [hrec, hsyn, add_assoc, map_add, LinearMap.add_apply, hPV _ hcorr, add_zero, hn, map_add,
    LinearMap.add_apply, hP _ hma, add_zero, map_add, LinearMap.add_apply, hPV _ hm, add_zero]

end KnillMeas

/-! ### Grounding the frame model in Hilbert space -/

section Grounding

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 11.6, one branch in Hilbert space.** Let a Pauli error `P` that is at most `r`
errors away from the logical frame `l` act on the logical basis codeword `|u + C_X⟩` of a CSS code
of distance at least `2 t + 1` (`C.cosetState u`, eq. (11.27)). Every measured string `x` of
nonzero amplitude, after `μ` measurement flips with `r + |μ| ≤ t`, is decoded to the logical
outcome of the decoded state `l |u + C_X⟩`: the classical decoding is unambiguous, as in the
proof of the theorem. -/
theorem transversalZ_readout_of_amplitude_ne_zero (C : CSSCode ι) {H : Matrix ρ ι F2} {t : ℕ}
    {δ : (ρ → F2) → ι → F2} (hH : LinearCode.ofCheck H = C.C_Z.dual)
    (hd : C.toStabCode.DistGE (2 * t + 1)) (hδ : IsWordDecoder H t δ) {u : ι → F2}
    (hu : u ∈ C.C_Z.dual) {P : Pauli ι} {r : ℕ} {l : Symp ι F2}
    (hl : l ∈ Symp.dual C.toStabCode.hat) (hP : Decodes C.toStabCode.hat r P.toSymp l)
    {μ : ι → F2} (hrs : r + hammingNorm μ ≤ t) {x : ι → F2}
    (hx : (Pauli.toMatrix P *ᵥ C.cosetState u) x ≠ 0) (zb : C.C_X.dual) :
    (zb : ι → F2) ⬝ᵥ correct H δ (x + μ) = (zb : ι → F2) ⬝ᵥ (u + Symp.x l) := by
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  change Pauli.toMatrix P x y * C.cosetState u y ≠ 0 at hy
  have hxy : x = y + P.x := by
    by_contra hne
    exact hy (by simp [Pauli.toMatrix_apply, hne])
  have hyu : y - u ∈ C.C_X := by
    by_contra hn
    exact hy (by simp [CSSCode.cosetState, hn])
  have hy0 : y ∈ C.C_Z.dual := by
    have : y = u + (y - u) := by abel
    rw [this]
    exact C.C_Z.dual.add_mem hu (C.orth hyu)
  have hmcp := transversalZ_isMCP C hH hd hδ ⟨y, hy0⟩ r P.toSymp l μ hl hP hrs
  have h1 := congrFun hmcp zb
  change (zb : ι → F2) ⬝ᵥ correct H δ (y + Symp.x P.toSymp + μ) =
    (zb : ι → F2) ⬝ᵥ (y + Symp.x l) at h1
  rw [GenPauli.x_toSymp, ← hxy] at h1
  rw [h1]
  have h2 : (y - u) ⬝ᵥ (zb : ι → F2) = 0 := LinearCode.mem_dual.1 zb.property _ hyu
  have : y + Symp.x l = (u + Symp.x l) + (y - u) := by abel
  rw [this, dotProduct_add, dotProduct_comm (zb : ι → F2) (y - u), h2, add_zero]

omit [DecidableEq ι] in
/-- The stabilizer space of the Steane ancilla code `Gadget.steaneZeroCSS C` (whose code space
contains `|0̄⟩_C`) is `zeroHat C`. -/
theorem hat_steaneZeroCSS (C : CSSCode ι) : (Gadget.steaneZeroCSS C).toStabCode.hat = zeroHat C :=
  Submodule.ext fun _ => CSSCode.mem_hat_toStabCode

omit [DecidableEq ι] in
/-- The stabilizer space of the Steane ancilla code `Gadget.steanePlusCSS C` (whose code space
contains `|+̄⟩_C`) is `plusHat C`. -/
theorem hat_steanePlusCSS (C : CSSCode ι) : (Gadget.steanePlusCSS C).toStabCode.hat = plusHat C :=
  Submodule.ext fun _ => CSSCode.mem_hat_toStabCode

/-- **A frame-correct `|0̄⟩` ancilla in Hilbert space.** If the Pauli frame `P` of a prepared
ancilla is at most `s` errors away from the trivial frame of `zeroHat C` (frame PPP + PCP), then
the prepared state `P |0̄⟩_C` equals, up to a phase, `F |0̄⟩_C` for a Pauli `F` of weight at most
`s`. -/
theorem steaneZeroState_of_decodes (C : CSSCode ι) {s : ℕ} {P : Pauli ι}
    (h : Decodes (zeroHat C) s P.toSymp 0) :
    ∃ (F : Pauli ι) (c : ℂ), F.weight ≤ s ∧
      Pauli.toMatrix P *ᵥ Gadget.steaneZeroState C =
        c • (Pauli.toMatrix F *ᵥ Gadget.steaneZeroState C) := by
  rw [← hat_steaneZeroCSS] at h
  obtain ⟨F, c, hF, hPF⟩ := exists_toMatrix_mulVec_eq_of_decodes h
  exact ⟨F, c, hF, hPF _ (Gadget.steaneZeroState_mem_zeroCodeSpace C)⟩

/-- **A frame-correct `|+̄⟩` ancilla in Hilbert space** (the analogue of
`steaneZeroState_of_decodes`). -/
theorem steanePlusState_of_decodes (C : CSSCode ι) {s : ℕ} {P : Pauli ι}
    (h : Decodes (plusHat C) s P.toSymp 0) :
    ∃ (F : Pauli ι) (c : ℂ), F.weight ≤ s ∧
      Pauli.toMatrix P *ᵥ Gadget.steanePlusState C =
        c • (Pauli.toMatrix F *ᵥ Gadget.steanePlusState C) := by
  rw [← hat_steanePlusCSS] at h
  obtain ⟨F, c, hF, hPF⟩ := exists_toMatrix_mulVec_eq_of_decodes h
  exact ⟨F, c, hF, hPF _ (Gadget.steanePlusState_mem_plusCodeSpace C)⟩

theorem toSymp_Z_mul_Z {w : ℕ} (a b : Fin w) :
    ((Pauli.Z a : Pauli (Fin w)) * Pauli.Z b).toSymp =
      Symp.mk 0 (Pi.single a 1 + Pi.single b 1) := by
  rw [GenPauli.toSymp_mul, GenPauli.Z_def, GenPauli.Z_def, GenPauli.toSymp_ofZ,
    GenPauli.toSymp_ofZ, Symp.mk_add, add_zero]

/-- **The frame cat stabilizer is the stabilizer of the cat state.** The symplectic stabilizer
space of `Gadget.catStab w` (generated by `X^{⊗ w}` and the `Z_0 Z_i`) is `catHat (Fin w)`. -/
theorem hat_catStab (w : ℕ) : (Gadget.catStab w).hat = catHat (Fin w) := by
  rw [(Gadget.catStab_isBasis w).isGeneratedBy.hat_eq]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (Gadget.catGen w i).toSymp ∈ catHat (Fin w)
    by_cases hi : i.val = 0
    · have hi' : i = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := Fin.ext hi
      rw [hi', Gadget.catGen_zero, GenPauli.toSymp_ofX]
      exact ⟨fun _ _ => rfl, by simp⟩
    · rw [Gadget.catGen_of_ne_zero hi, toSymp_Z_mul_Z]
      refine ⟨fun _ _ => rfl, ?_⟩
      simp only [Symp.z_mk, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte]
      rfl
  · intro c hc
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have : c = 0 := by
        funext j
        cases j with
        | inl k => exact Fin.elim0 k
        | inr k => exact Fin.elim0 k
      rw [this]
      exact Submodule.zero_mem _
    · set k₀ : Fin w := ⟨0, hw⟩
      have hgen : ∀ i, (Gadget.catGen w i).toSymp ∈
          Submodule.span F2 (Set.range fun i => (Gadget.catGen w i).toSymp) :=
        fun i => Submodule.subset_span ⟨i, rfl⟩
      have hdecomp : c = Symp.x c k₀ • (Gadget.catGen w k₀).toSymp +
          ∑ i ∈ Finset.univ.filter (fun i : Fin w => i ≠ k₀),
            Symp.z c i • (Gadget.catGen w i).toSymp := by
        have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin w => i ≠ k₀),
            Symp.z c i • (Gadget.catGen w i).toSymp =
            Symp.mk 0 (fun j => if j = k₀ then Symp.z c k₀ else Symp.z c j) := by
          have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin w => i ≠ k₀),
              Symp.z c i • (Gadget.catGen w i).toSymp =
                Symp.mk 0 (Symp.z c i • (Pi.single k₀ 1 + Pi.single i 1)) := by
            intro i hi
            have hi0 : i.val ≠ 0 := fun h => (Finset.mem_filter.1 hi).2 (Fin.ext h)
            rw [Gadget.catGen_of_ne_zero hi0, toSymp_Z_mul_Z, Symp.smul_mk, smul_zero]
          rw [Finset.sum_congr rfl hterm]
          apply Symp.ext_xz
          · funext j
            simp
          · funext j
            rw [map_sum]
            simp only [Symp.z_mk, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
              mul_add]
            rw [Finset.sum_add_distrib]
            by_cases hj : j = k₀
            · subst hj
              have h0 : ∑ i, Symp.z c i = 0 := hc.2
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ≠ k₀)] at h0
              simp only [Pi.single_apply, mul_one, ↓reduceIte]
              have hfilt : (Finset.univ.filter fun i : Fin w => ¬i ≠ k₀) = {k₀} := by
                ext i; simp
              rw [hfilt, Finset.sum_singleton] at h0
              have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin w => i ≠ k₀),
                  Symp.z c i * (if k₀ = i then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun i hi => by
                  have hki : k₀ ≠ i := Ne.symm (Finset.mem_filter.1 hi).2
                  simp [hki]
              rw [hz, add_zero]
              have : Symp.z c k₀ = ∑ i ∈ Finset.univ.filter (fun i : Fin w => i ≠ k₀),
                  Symp.z c i := by
                rw [← sub_eq_zero, f2_sub, add_comm]
                exact h0
              rw [this]
            · simp only [Pi.single_apply, hj, mul_zero, Finset.sum_const_zero,
                zero_add, ↓reduceIte]
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij
                have hji : j ≠ i := Ne.symm hij
                simp [hji]
              · intro hjn
                exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hjn
        rw [hsum]
        have hc0 : Gadget.catGen w k₀ = Pauli.ofX (fun _ => 1) := Gadget.catGen_zero hw
        rw [hc0, GenPauli.toSymp_ofX, Symp.smul_mk, smul_zero, Symp.mk_add, zero_add]
        apply Symp.ext_xz
        · funext j
          simp [hc.1 j k₀]
        · funext j
          by_cases hj : j = k₀
          · simp [hj]
          · simp [hj]
      rw [hdecomp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hgen k₀))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hgen i))

/-- **The verified cat state of Lemma 12.2 in Hilbert space.** A cat state whose Pauli frame `P`
is at most `s` errors away from the trivial frame of `catHat` is `F (|0…0⟩ + |1…1⟩)` up to a
phase, for a Pauli `F` of weight at most `s` (the form used in the proof of Lemma 12.2). -/
theorem catState_of_decodes {w s : ℕ} {P : Pauli (Fin w)}
    (h : Decodes (catHat (Fin w)) s P.toSymp 0) :
    ∃ (F : Pauli (Fin w)) (c : ℂ), F.weight ≤ s ∧
      Pauli.toMatrix P *ᵥ Gadget.catState w = c • (Pauli.toMatrix F *ᵥ Gadget.catState w) := by
  rw [← hat_catStab] at h
  obtain ⟨F, c, hF, hPF⟩ := exists_toMatrix_mulVec_eq_of_decodes h
  exact ⟨F, c, hF, hPF _ (Gadget.catState_mem_codeSpace w)⟩

end Grounding

end PauliFrame

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.Threshold
import FTQCLean.FT.MeasurementFree.General.MeasuredWord
import FTQCLean.FT.MeasurementFree.Universal.Wires.FinalAdaptive
/-!
# Universal computation without measurement, for every kit (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): for a general fault-tolerant protocol whose
measurements and classical processing are replaced by quantum circuits there is still a
threshold for universal quantum computation.

`HilbertMB.MFGad.threshold_gateSet_mfT` states this for the 7-qubit code, with an ideal readout
of the encoded qubits at the end. Here the protocol is any kit of measurement-free gadgets
(`MFKit t`, any code of the qubits, any `t ≥ 1`), and the measurements at the end of the
computation are locations of the final circuit: every qubit is copied onto a bit, the copy
fails like the other locations, and the outcome is decoded classically from the bits.

## Main definitions

* `wordMF`: the circuit without measurement of a Clifford+`T` word, ending with a copy of
  every qubit onto a bit.

## Main statements

* `ideal_wordMF`: its ideal outcome distribution is that of the word.
* `MFKit.threshold_gateSet`: the threshold theorem for circuits over a finite gate set.
* `MFKit.threshold_gateSet_read`: the same with an ideal final readout of the qubits, for codes
  whose readout can be decoded.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 15.1.1, Theorems 10.4, 15.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad MagicRealize CRec MemTower.FProg

section Word

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

/-- **The circuit without measurement of an adaptive word followed by the measurement of every
qubit** (Gottesman, Section 15.3.1): the outcome `rd x ρ` is read from the bits holding the
final outcomes `x` and the records `ρ` of the word. -/
noncomputable def awMF {Out : Type} (l : List (ALetter Q R))
    (rd : (Q → F2) → (R → F2) → Out) :
    CTSpec (AW Q (R ⊕ Q)) (awLocs (measWord l).get).length Out :=
  awCT (measWord l).get fun _ ρ => rd (fun q => ρ (Sum.inr q)) fun s => ρ (Sum.inl s)

omit [Fintype Q] [DecidableEq Q] [DecidableEq R] in
/-- The slots read by a letter are as many on the larger set of slots. -/
theorem alFan_liftLet_le {N : Type} [Fintype N] (a : ALetter Q R) :
    alFan (liftLet (N := N) a) ≤ alFan a := by
  classical
  cases a with
  | gate a => exact le_rfl
  | meas q s => exact le_rfl
  | sc q f =>
    refine (card_readSet_le (D := (readSet f).map ⟨Sum.inl, Sum.inl_injective⟩) ?_).trans
      (Finset.card_map _).le
    intro ρ ρ' h
    exact depOn_readSet f _ _ fun s hs => h _ (Finset.mem_map_of_mem _ hs)

/-- **The outcome of the circuit depends on its bits only.** -/
theorem awMF_readsBits {Out : Type} (l : List (ALetter Q R))
    (rd : (Q → F2) → (R → F2) → Out) (σ σ' : AW Q (R ⊕ Q) → F2)
    (h : ∀ w, (awMF l rd).bit w = true → σ w = σ' w) :
    (awMF l rd).read σ = (awMF l rd).read σ' :=
  congrArg₂ rd (funext fun q => h (recBit (Sum.inr q)) rfl)
    (funext fun s => h (recBit (Sum.inl s)) rfl)

/-- **The ideal outcome distribution of the circuit is the outcome law of the word**, if every
record slot is written once. -/
theorem ideal_awMF {Out : Type} [DecidableEq Out] {l : List (ALetter Q R)}
    (hl : (l.filterMap ALetter.slot).Nodup) (rd : (Q → F2) → (R → F2) → Out) :
    (awMF l rd).circuit.ideal = awLaw l.get rd :=
  (ideal_awCT _ (slotsInj_get (nodup_slot_measWord hl)) _).trans (awLaw_measWord l rd)

/-- The locations of the circuit act on at most `max 2 (d + 1)` wires, when every controlled
phase gate of the word reads at most `d` record slots. -/
theorem card_supp_awMF_le {Out : Type} {l : List (ALetter Q R)}
    (rd : (Q → F2) → (R → F2) → Out) {d : ℕ} (hd : ∀ a ∈ l, alFan a ≤ d) (j) :
    ((awMF l rd).supp j).card ≤ max 2 (d + 1) := by
  refine card_supp_awCT_le _ _ (fun i => ?_) j
  rcases List.mem_append.1 (List.get_mem (measWord l) i) with h | h
  · obtain ⟨a, ha, he⟩ := List.mem_map.1 h
    rw [← he]
    exact (alFan_liftLet_le a).trans (hd a ha)
  · obtain ⟨q, -, he⟩ := List.mem_map.1 h
    rw [← he]
    exact Nat.zero_le _

/-- **The circuit without measurement of a Clifford+`T` word, ending with the measurement of
every qubit** (Gottesman, Sections 15.1.1, 15.3.1): every qubit is copied onto a bit, and the
outcome is read from these bits. -/
noncomputable def wordMF (gl : List (RGate Q)) :
    CTSpec (AW Q (Empty ⊕ Q)) (awLocs (plainWord gl).get).length (Q → F2) :=
  awMF (gl.map ALetter.gate) fun x _ => x

/-- **The ideal outcome distribution of the circuit is the measurement distribution of the
word.** -/
theorem ideal_wordMF (gl : List (RGate Q)) : (wordMF gl).circuit.ideal = wordLaw gl :=
  (ideal_awCT _ (slotsInj_get (nodup_slot_plainWord gl)) _).trans (awLaw_plainWord gl)

/-- The locations of the circuit of a word act on at most two wires. -/
theorem card_supp_wordMF_le (gl : List (RGate Q)) (j) : ((wordMF gl).supp j).card ≤ 2 :=
  card_supp_awMF_le (d := 0) (fun x _ => x) (fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact le_rfl) j

end Word

universe u

/-- **The threshold theorem for universal computation without measurement, for a general
protocol** (Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1 and Theorem 15.1). Let
`K` be a kit of measurement-free gadgets tolerating `t ≥ 1` faults, for any code of the qubits.
For a finite family of gates there is a constant `Ks` such that for every rate
`p ≤ K.threshold 2`, every circuit `c` of gates of the family applied to `|0…0⟩` and followed by
the measurement of every qubit, and every `ε > 0`, there are a Clifford+`T` word `gl` of at most
`Ks n log (2 + 2 n / ε) ^ 4` gates and a number `k` of rounds of distillation such that for all
sufficiently high levels `l` of the tower of the kit the final circuit (the word followed by the
copy of every qubit onto a bit, compiled to magic state injections, its magic states distilled
`k` times by factories without measurement, concatenated `l` times), under every adversarial
noise of rate at most `p` at every location, gives an outcome distribution within `ε` of the
outcome law of `c`. The threshold rate depends on the kit only; all classical processing is
done by locations of the circuit on bits, and the final measurements are noisy locations. -/
theorem MFKit.threshold_gateSet {t : ℕ} (K : MFKit t) (ht : 1 ≤ t) {G : Type} [Finite G]
    {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ K.threshold 2 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, κ g ↪ ι))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (K.tower (distN (wordMF gl).comp k) l).Ws.noisy I,
            (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨Ks, hK0, hK⟩ := exists_word_approx U
  refine ⟨Ks, hK0, fun {p} hp0 hp ι _ _ c I _ ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hK c (half_pos hε)
  obtain ⟨k, l₀, hkl⟩ := K.exists_statDist_ct_le ht (wordMF gl)
    (fun _ _ h => awMF_readsBits _ _ _ _ fun w hw => h w (K.code.reads _ hw))
    (card_supp_wordMF_le gl) I hp0 hp (half_pos hε)
  refine ⟨gl, k, l₀, hlen, fun l hl ν hν => ?_⟩
  have h3 := hkl l hl ν hν
  rw [ideal_wordMF] at h3
  linarith [statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c)]

/-- **The threshold theorem for universal computation without measurement, for a general protocol
and an ideal final readout** (Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1 and
Theorem 15.1): the statement of `MFKit.threshold_gateSet` for the circuit of the word alone, without
the copies of the qubits onto bits, if the readout of a block of a qubit in the computational basis
can be decoded (`WCode.Read`), as for a CSS code with a transversal measurement. Every qubit is read
at the end without a fault. -/
theorem MFKit.threshold_gateSet_read {t : ℕ} (K : MFKit t) (ht : 1 ≤ t) (hK : K.code.Read false)
    {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]
    [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ K.threshold 2 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, κ g ↪ ι))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (K.tower (distN (wordCT gl).comp k) l).Ws.noisy I,
            (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨Ks, hK0, hKs⟩ := exists_word_approx U
  refine ⟨Ks, hK0, fun {p} hp0 hp ι _ _ c I _ ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hKs c (half_pos hε)
  obtain ⟨k, l₀, hkl⟩ := K.exists_statDist_ct_le ht (wordCT gl) (K.read_eq_of_read hK _)
    (card_supp_wordCT_le gl) I hp0 hp (half_pos hε)
  refine ⟨gl, k, l₀, hlen, fun l hl ν hν => ?_⟩
  have h3 := hkl l hl ν hν
  rw [ideal_wordCT] at h3
  linarith [statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c)]

end HilbertMB

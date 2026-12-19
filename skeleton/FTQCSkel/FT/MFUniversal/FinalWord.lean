/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.DistCT
import FTQCLean.FT.Universal.GateSet
import FTQCLean.FT.Universal.LinWord
/-!
# Clifford+`T` words as circuits without measurement (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291) with Section 15.1.1: the threshold for fault
tolerance without measurement is stated for circuits over the gates the protocol implements;
a circuit over another finite set of gates is first approximated by a word over `H`, `T`,
`T†` and `CNOT` (Solovay–Kitaev, `HilbertMB.MemTower.FProg.exists_word_approx`).

This file writes such a word as a Clifford+`T` circuit without measurement
(`HilbertMB.MFGad.CTSpec`): every gate of the word is one location, except `T†`, which is
the cube of the phase gate followed by `T`. The outcome distribution of the circuit is the
measurement distribution of the word.

## Main definitions

* `MFGad.kindOf`: the locations of a list, followed by two locations on no wire.
* `MFGad.rgLocs`: the locations of a gate of a word.
* `MFGad.wordCT`: the circuit of a word.

## Main statements

* `MFGad.ideal_wordCT`: the circuit of a word has the measurement distribution of the word.
* `MFGad.card_supp_wordCT_le`: its locations act on at most two wires.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 15.1.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MagicRealize

namespace MFGad

variable {W : Type}

/-- **The locations of a list**, in order, followed by locations on no wire: the entry `j`
of the list, or the wait of no qubit. -/
def kindOf (L : List (CTLoc W)) (j : Fin (L.length + 2)) : CTLoc W :=
  L.getD j.val (CTLoc.cl (WLoc.idle ∅))

/-- A location of `kindOf L` is a member of `L` or the wait of no qubit. -/
theorem kindOf_mem_or (L : List (CTLoc W)) (j : Fin (L.length + 2)) :
    kindOf L j ∈ L ∨ kindOf L j = CTLoc.cl (WLoc.idle ∅) :=
  getD_mem_or L j.val _

/-- **The locations of a gate of a Clifford+`T` word**: the Hadamard gate, the gate `T`, the
`CNOT`; for `T†`, the cube of the phase gate followed by `T`. -/
def rgLocs : RGate W → List (CTLoc W)
  | .had j => [CTLoc.cl (WLoc.had j)]
  | .t j => [CTLoc.t j]
  | .tdg j => [CTLoc.cl (WLoc.cphase none j 3), CTLoc.t j]
  | .cx c u _ => [CTLoc.cl (WLoc.cnot c u)]

/-- No location of a gate of a word is a copy. -/
theorem rgLocs_ne_copy {a : RGate W} {k : CTLoc W} (hk : k ∈ rgLocs a) (q c : W) :
    k ≠ CTLoc.cl (WLoc.copy q c) := by
  cases a <;> simp only [rgLocs, List.mem_cons, List.not_mem_nil, or_false] at hk <;>
    rcases hk with rfl | rfl <;> simp

variable [Fintype W] [DecidableEq W]

/-- The wait of no qubit has a measurement-free gadget. -/
theorem idle_empty_ok (bit : W → Bool) : (CTLoc.cl (WLoc.idle ∅) : CTLoc W).Ok bit :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => nomatch h⟩

/-- The locations of a gate on qubits are well typed. -/
theorem rgLocs_ok {bit : W → Bool} {a : RGate W}
    (ha : ∀ w ∈ MemTower.FProg.gateQs a, bit w = false) {k : CTLoc W} (hk : k ∈ rgLocs a) :
    k.Ok bit := by
  cases a with
  | had j =>
    obtain rfl := List.mem_singleton.1 hk
    exact ⟨ha j (by simp [MemTower.FProg.gateQs]), fun _ _ h => nomatch h⟩
  | t j =>
    obtain rfl := List.mem_singleton.1 hk
    exact ha j (by simp [MemTower.FProg.gateQs])
  | tdg j =>
    rcases List.mem_pair.1 hk with rfl | rfl
    · exact ⟨⟨fun _ h => absurd h (by simp), ha j (by simp [MemTower.FProg.gateQs])⟩,
        fun _ _ h => nomatch h⟩
    · exact ha j (by simp [MemTower.FProg.gateQs])
  | cx c u h =>
    obtain rfl := List.mem_singleton.1 hk
    exact ⟨⟨h, ha c (by simp [MemTower.FProg.gateQs]),
      ha u (by simp [MemTower.FProg.gateQs])⟩,
      fun _ _ h => nomatch h⟩

omit [Fintype W] in
/-- A location of a gate of a word acts on at most two wires. -/
theorem card_supp_rgLocs_le {a : RGate W} {k : CTLoc W} (hk : k ∈ rgLocs a) :
    k.supp.card ≤ 2 := by
  cases a <;> simp only [rgLocs, List.mem_cons, List.not_mem_nil, or_false] at hk <;>
    rcases hk with rfl | rfl <;> simp [CTLoc.supp, WLoc.supp, Finset.card_le_two]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The locations of a word: those of its gates, in order. -/
def wordLocs (gl : List (RGate ι)) : List (CTLoc ι) :=
  gl.flatMap rgLocs

/-- **The circuit without measurement of a Clifford+`T` word** (Gottesman, Sections 15.1.1,
15.3.1): the wires are the qubits of the word, started in `|0…0⟩`; the locations are those
of the gates of the word, followed by two waits of no qubit; every qubit is read at the end. -/
noncomputable def wordCT (gl : List (RGate ι)) :
    CTSpec ι (wordLocs gl).length (ι → F2) where
  bit _ := false
  kind := kindOf (wordLocs gl)
  ok j := by
    rcases kindOf_mem_or (wordLocs gl) j with h | h
    · obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 h
      exact rgLocs_ok (fun _ _ => rfl) ha
    · rw [h]
      exact idle_empty_ok _
  fresh j q c h := by
    rcases kindOf_mem_or (wordLocs gl) j with h' | h'
    · obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 h'
      exact absurd h (rgLocs_ne_copy ha q c)
    · rw [h'] at h
      simp at h
  input σ := if σ = 0 then 1 else 0
  input_norm := by
    simp [dotProduct, Pi.star_apply]
  read := id

/-- **The locations of the circuit of a word act on at most two wires.** -/
theorem card_supp_wordCT_le (gl : List (RGate ι)) (j : Fin ((wordLocs gl).length + 2)) :
    ((wordCT gl).supp j).card ≤ 2 := by
  change (kindOf (wordLocs gl) j).supp.card ≤ 2
  rcases kindOf_mem_or (wordLocs gl) j with h | h
  · obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 h
    exact card_supp_rgLocs_le ha
  · rw [h]
    simp [CTLoc.supp, WLoc.supp]

-- SKEL unit=g15.me_word size=M route=wires idle after the locations of the list keep the state
/-- **The ideal state of a circuit of unitary locations**: if every location of the list `L`
is a gate reading no wire (`labFam (U i) ∅` for the member `i`), the ideal state after all
locations of `kindOf L` is the input state moved by the product of the `U i`, the first
location acting first. -/
theorem idealState_kindOf {n : ℕ} {Out : Type} (X : CTSpec W n Out) (L : List (CTLoc W))
    (hn : n = L.length)
    (hk : ∀ j : Fin (n + 2), X.kind j = L.getD j.val (CTLoc.cl (WLoc.idle ∅)))
    (U : Fin L.length → Matrix (W → F2) (W → F2) ℂ)
    (hU : ∀ i, (L.get i).fam = labFam (U i) ∅) :
    X.circuit.idealState (n + 2) =
      vecMulVec ((List.ofFn U).reverse.prod *ᵥ X.input)
        (star ((List.ofFn U).reverse.prod *ᵥ X.input)) := by
  sorry

-- SKEL unit=g15.me_word size=M route=had: on1 a hadM = Clifford.hadamard; cnot: permM of cnotMap
/-- **The matrices of the locations of a gate of a word**: the product of the ideal unitaries
of the locations of a gate, the first acting first, is the matrix of the gate up to a phase:
`T = e^{iπ/8} R_{π/8}` and `S³ T = e^{-iπ/8} R_{-π/8}`. -/
theorem exists_rgLocs_prod (a : RGate ι) :
    ∃ (V : List (Matrix (ι → F2) (ι → F2) ℂ)) (μ : ℂ), ‖μ‖ = 1 ∧
      (rgLocs a).map CTLoc.fam = V.map (fun M => labFam M ∅) ∧
      V.reverse.prod = μ • a.mat := by
  sorry

-- SKEL unit=g15.me_word size=L route=idealState_kindOf; exists_rgLocs_prod; born_circuitOut_smul
/-- **The circuit of a Clifford+`T` word has the measurement distribution of the word**
(Gottesman, Sections 15.1.1, 15.3.1): its ideal outcome distribution, with exact gates `T`,
is the distribution of the measurement of every qubit after the word is applied to
`|0…0⟩`. -/
theorem ideal_wordCT (gl : List (RGate ι)) :
    (wordCT gl).circuit.ideal = MemTower.FProg.wordLaw gl := by
  sorry

end MFGad

end HilbertMB

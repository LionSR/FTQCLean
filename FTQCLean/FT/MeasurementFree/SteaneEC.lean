/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.ClassicalRepetition

/-!
# Measurement-free Steane error correction for the seven-qubit code (Figure 15.5)

Gottesman's Figure 15.5 replaces the measurements of Steane error correction for the seven-qubit
code by classical circuits acting on the ancilla qubits as bits. For the bit-flip half, an
ancilla block is prepared in the logical `|+⟩` state, a transversal CNOT copies the bit flips of
the data onto it, and the seven ancilla qubits, read as classical bits, hold a codeword `c` of
the Hamming code plus the bit-flip pattern. For each data qubit `i` the decoder `g_i` of the
Hamming code (is the error on bit `i`?) is computed into a fresh bit, which controls an `X` gate on
qubit `i`. The phase-flip half is the same with the roles of `X` and `Z` exchanged (an ancilla in
the logical `|0⟩` state, a transversal CNOT from the ancilla to the data, Hadamard gates, and
controlled `Z` gates). Both halves use the Hamming code: the seven-qubit code is the CSS code of
the Hamming code with itself.

The analysis is in the Pauli frame. All gates of the figure are Clifford gates or classical
reversible gates on basis states, so a Pauli error at any point is pushed to the end, where it is
one Pauli error on the data. For the bit-flip half:

* the incoming data error `e` is copied onto the ancilla by the transversal CNOT, the ancilla
  preparation leaves an error `a` (a fault-tolerant preparation with `f` faults leaves an error of
  weight at most `f`), and a faulty CNOT `i` adds arbitrary errors `d i` on the data and `u i` on
  the ancilla, so the ancilla bits are `c + a + e + u`;
* the classical decoders are the gate-level circuits of `ClassicalFT.decoderCircuit` (each
  decoder reads the ancilla bits through its own copies), with arbitrary faults; and
* a faulty controlled gate `i` applies an arbitrary error to data qubit `i`.

`ClassicalFT.decoder_view` says what the faulty decoders compute. The Hamming code corrects every
single error, so if the incoming error and the faults together have weight at most one, the
outgoing error is supported on the qubits hit by the faults: the error-correction correctness
property for `t = 1` (`MeasurementFreeSteane.steaneEC_eccp`). Without faults, every incoming
error is mapped to a codeword: the error-correction recovery property
(`MeasurementFreeSteane.steaneEC_ecrp`), and with one fault the output is within one qubit of the
code space (`MeasurementFreeSteane.steaneEC_ecrp_le_one`; each half on its own is so by the
covering radius one of the Hamming code, `MeasurementFreeSteane.exists_codeword_card_le_one`, and
the two halves are combined by locating the fault). The correction does not depend on the random
codeword `c` of the ancilla, which is why the ancilla carries no information about the logical
state.

One fault in a decoder can spoil an ancilla bit that later decoders read
(`ClassicalFT.decoder_view` accounts for this): then a later decoder applies a wrong correction
to the qubit of that bit, but the decoders of the other qubits still see a syndrome of weight at
most one and apply nothing, so a single fault still costs a single qubit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.3.1, Figure 15.5 (pp. 289–290); the gadget properties are those of Section 12.1
(Definitions 10.17 and 10.18).

## Main definitions

* `MeasurementFreeSteane.decode7`: the decoders `g_j` of the Hamming code.
* `MeasurementFreeSteane.HalfFaults`: the faults of one half of the gadget.
* `MeasurementFreeSteane.xHalf`, `MeasurementFreeSteane.zHalf`,
  `MeasurementFreeSteane.steaneEC`: the Pauli frame through the gadget.

## Main statements

* `MeasurementFreeSteane.supp_halfOut_subset`: one half, with faults.
* `MeasurementFreeSteane.hamming_mulVec_halfOut`: one half, without faults.
* `MeasurementFreeSteane.halfOut_add_codeword`: one half, recovery with faults.
* `MeasurementFreeSteane.steaneEC_eccp`, `MeasurementFreeSteane.steaneEC_ecrp`,
  `MeasurementFreeSteane.steaneEC_ecrp_le_one`: Figure 15.5 is a fault-tolerant error correction
  for the seven-qubit code.
-/

open Finset Matrix ClassicalFT CoherentCorrection

namespace MeasurementFreeSteane

/-- The support of a bit vector of length 7. -/
def supp7 (v : Fin 7 → ZMod 2) : Finset (Fin 7) := univ.filter fun i => v i ≠ 0

theorem mem_supp7 {v : Fin 7 → ZMod 2} {i : Fin 7} : i ∈ supp7 v ↔ v i ≠ 0 := by
  simp [supp7]

theorem supp7_add (v w : Fin 7 → ZMod 2) : supp7 (v + w) ⊆ supp7 v ∪ supp7 w := by
  intro i hi
  rw [mem_supp7] at hi
  rw [mem_union, mem_supp7, mem_supp7]
  by_contra h
  simp only [not_or, not_not] at h
  exact hi (by simp [h.1, h.2])

/-- Every nonzero syndrome of the Hamming code is a column of its parity-check matrix: the
correction chosen by the column decoder has the observed syndrome (the Hamming code is
perfect). -/
theorem hamming_mulVec_columnDecoder (s : Fin 3 → ZMod 2) :
    hammingChecks *ᵥ columnDecoder hammingChecks s = s := by
  revert s
  unfold columnDecoder hammingChecks
  decide

/-- The column decoder recovers every error of weight at most one. -/
theorem columnDecoder_of_card_le_one {v : Fin 7 → ZMod 2} (hv : #(supp7 v) ≤ 1) :
    columnDecoder hammingChecks (hammingChecks *ᵥ v) = v := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with h0 | h1
  · have : v = 0 := funext fun i => by
      by_contra h
      have : i ∈ supp7 v := mem_supp7.mpr h
      rw [card_eq_zero.mp h0] at this
      simp at this
    subst this
    exact columnDecoder_zero hammingChecks_columnsDistinct
  · obtain ⟨j, hj⟩ := card_eq_one.mp h1
    have : v = Pi.single j 1 := funext fun i => by
      by_cases hij : i = j
      · subst hij
        have : i ∈ supp7 v := by rw [hj]; exact mem_singleton_self i
        have h := mem_supp7.mp this
        have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
        simpa using this _ h
      · have : i ∉ supp7 v := by rw [hj]; simpa using hij
        rw [mem_supp7, not_not] at this
        simp [this, hij]
    subst this
    exact columnDecoder_single hammingChecks_columnsDistinct j

/-- **The Hamming code has covering radius one**: every word is within distance one of a
codeword. -/
theorem exists_codeword_card_le_one (w : Fin 7 → ZMod 2) :
    ∃ c, hammingChecks *ᵥ c = 0 ∧ #(supp7 (w + c)) ≤ 1 := by
  refine ⟨w + columnDecoder hammingChecks (hammingChecks *ᵥ w), ?_, ?_⟩
  · rw [mulVec_add, hamming_mulVec_columnDecoder, vec_add_self]
  · have : w + (w + columnDecoder hammingChecks (hammingChecks *ᵥ w)) =
        columnDecoder hammingChecks (hammingChecks *ᵥ w) := by
      rw [← add_assoc, vec_add_self, zero_add]
    rw [this, card_le_one]
    intro i hi j hj
    rw [mem_supp7] at hi hj
    simp only [columnDecoder, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hi hj
    exact hammingChecks_columnsDistinct.2 i j (hi.trans hj.symm)

/-- The decoder `g_j` of Figure 15.5: the bit `j` is in error when the syndrome of the outcome
bits is the column `j` of the Hamming check matrix. -/
def decode7 (j : Fin 7) (w : Fin 7 → ZMod 2) : Fin 1 → ZMod 2 :=
  fun _ => columnDecoder hammingChecks (hammingChecks *ᵥ w) j

/-- The classical register with the outcome bits set to `m` and the scratch and output bits
taken from `z`. -/
def load (z : SynReg 7 7 1 → ZMod 2) (m : Fin 7 → ZMod 2) : SynReg 7 7 1 → ZMod 2
  | .meas k => m k
  | i => z i

/-- The data error after one half of the gadget: the incoming error `e`, the errors `d` of
faulty transversal CNOTs, and the corrections, which are the decoder outputs `y (syn i 0)` on the
qubits with a fault-free controlled gate and arbitrary values `κ i` on the others (`K`). -/
def halfOut (e d κ : Fin 7 → ZMod 2) (K : Finset (Fin 7)) (y : SynReg 7 7 1 → ZMod 2) :
    Fin 7 → ZMod 2 :=
  fun i => e i + d i + if i ∈ K then κ i else y (.syn i 0)

/-- **One half of Figure 15.5, with faults.** Let the ancilla bits be `c + a + e + u` for a
Hamming codeword `c`, an ancilla preparation error `a`, the incoming error `e` and errors `u` of
the faulty transversal CNOTs `C` (which also add errors `d` to the data); let the decoders run with
arbitrary faults. If the incoming error, the ancilla errors and the classical faults together
have weight at most one, the outgoing error is supported on the qubits of the ancilla error, of
the faulty CNOTs and controlled gates, and on a set `U ∪ J` of qubits no larger than the number of
classical faults. -/
theorem supp_halfOut_subset {e a c d u κ : Fin 7 → ZMod 2} {C K : Finset (Fin 7)}
    (hc : hammingChecks *ᵥ c = 0) (hd : ∀ i ∉ C, d i = 0) (hu : ∀ i ∉ C, u i = 0)
    {L : List (FStep (SynReg 7 7 1))} (hL : L.map Prod.fst = decoderCircuit decode7)
    (z : SynReg 7 7 1 → ZMod 2)
    (hsmall : #(supp7 e) + #(supp7 a ∪ C) + nfaults L ≤ 1) :
    ∃ U J : Finset (Fin 7), #U + #J ≤ nfaults L ∧
      supp7 (halfOut e d κ K (run L (load z (c + a + e + u)))) ⊆ supp7 a ∪ C ∪ U ∪ K ∪ J := by
  obtain ⟨U, J, hUJ, hview⟩ := decoder_view decode7 (by norm_num) hL (load z (c + a + e + u))
  refine ⟨U, J, hUJ, fun i hi => ?_⟩
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  obtain ⟨⟨⟨⟨hia, hiC⟩, hiU⟩, hiK⟩, hiJ⟩ := hnot
  obtain ⟨w, hw, hout⟩ := hview i hiJ
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  set v : Fin 7 → ZMod 2 := w + c
  have hvk : ∀ k ∉ U, v k = a k + e k + u k := fun k hk => by
    change w k + c k = _
    rw [hw k hk]
    change c k + a k + e k + u k + c k = _
    rw [show c k + a k + e k + u k + c k = (c k + c k) + (a k + e k + u k) by ring, h2,
      zero_add]
  have hsuppv : supp7 v ⊆ supp7 e ∪ (supp7 a ∪ C) ∪ U := by
    intro k hk
    by_cases hkU : k ∈ U
    · exact mem_union_right _ hkU
    rw [mem_supp7, hvk k hkU] at hk
    by_contra h
    simp only [mem_union, mem_supp7, not_or, not_not] at h
    have hkC : u k = 0 := hu k h.1.2.2
    exact hk (by rw [h.1.1, h.1.2.1, hkC]; ring)
  have hv1 : #(supp7 v) ≤ 1 :=
    (card_le_card hsuppv).trans ((card_union_le _ _).trans
      (by have := card_union_le (supp7 e) (supp7 a ∪ C); omega))
  have hHw : hammingChecks *ᵥ w = hammingChecks *ᵥ v := by
    change _ = hammingChecks *ᵥ (w + c)
    rw [mulVec_add, hc, add_zero]
  have hdec : run L (load z (c + a + e + u)) (.syn i 0) = v i := by
    rw [hout 0]
    change columnDecoder hammingChecks (hammingChecks *ᵥ w) i = v i
    rw [hHw, columnDecoder_of_card_le_one hv1]
  rw [mem_supp7] at hi hia
  apply hi
  change e i + d i + (if i ∈ K then κ i else _) = 0
  rw [ite_eq_right hiK, hdec, hvk i hiU, hd i hiC, hu i hiC, not_not.mp hia]
  simp only [add_zero, zero_add]
  exact h2 (e i)

/-- **One half of Figure 15.5, without faults**: every incoming error is mapped to a codeword of
the Hamming code (whatever the codeword `c` of the ancilla). -/
theorem hamming_mulVec_halfOut {e c : Fin 7 → ZMod 2} (hc : hammingChecks *ᵥ c = 0)
    {L : List (FStep (SynReg 7 7 1))} (hL : L.map Prod.fst = decoderCircuit decode7)
    (hL0 : nfaults L = 0) (z : SynReg 7 7 1 → ZMod 2) (κ : Fin 7 → ZMod 2) :
    hammingChecks *ᵥ halfOut e 0 κ ∅ (run L (load z (c + e))) = 0 := by
  obtain ⟨U, J, hUJ, hview⟩ := decoder_view decode7 (by norm_num) hL (load z (c + e))
  rw [hL0] at hUJ
  have hU : U = ∅ := card_eq_zero.mp (by omega)
  have hJ : J = ∅ := card_eq_zero.mp (by omega)
  subst hU hJ
  have hb : ∀ i, run L (load z (c + e)) (.syn i 0) =
      columnDecoder hammingChecks (hammingChecks *ᵥ e) i := by
    intro i
    obtain ⟨w, hw, hout⟩ := hview i (notMem_empty i)
    rw [hout 0]
    have : w = c + e := funext fun k => hw k (notMem_empty k)
    change columnDecoder hammingChecks (hammingChecks *ᵥ w) i = _
    rw [this, mulVec_add, hc, zero_add]
  have : halfOut e 0 κ ∅ (run L (load z (c + e))) =
      e + columnDecoder hammingChecks (hammingChecks *ᵥ e) := funext fun i => by
    simp only [halfOut, Pi.zero_apply, add_zero, notMem_empty, ↓reduceIte, hb, Pi.add_apply]
  rw [this, mulVec_add, hamming_mulVec_columnDecoder, vec_add_self]

/-- **One half of Figure 15.5, recovery with faults.** If no fault spoils a bit of the views of
the decoders (`U = ∅`), the outgoing error is a codeword up to the qubits of the ancilla error, of
the faulty CNOTs and controlled gates, and of the faulty decoders `J`, whatever the incoming
error. -/
theorem halfOut_add_codeword {e a c d u κ : Fin 7 → ZMod 2} {C K : Finset (Fin 7)}
    (hc : hammingChecks *ᵥ c = 0) (hd : ∀ i ∉ C, d i = 0) (hu : ∀ i ∉ C, u i = 0)
    {L : List (FStep (SynReg 7 7 1))} (hL : L.map Prod.fst = decoderCircuit decode7)
    (z : SynReg 7 7 1 → ZMod 2) :
    ∃ U J : Finset (Fin 7), #U + #J ≤ nfaults L ∧ (U = ∅ → ∃ c', hammingChecks *ᵥ c' = 0 ∧
      supp7 (halfOut e d κ K (run L (load z (c + a + e + u))) + c') ⊆
        supp7 a ∪ C ∪ K ∪ J) := by
  obtain ⟨U, J, hUJ, hview⟩ := decoder_view decode7 (by norm_num) hL (load z (c + a + e + u))
  refine ⟨U, J, hUJ, fun hU => ?_⟩
  subst hU
  set g := a + e + u
  refine ⟨g + columnDecoder hammingChecks (hammingChecks *ᵥ g), ?_, fun i hi => ?_⟩
  · rw [mulVec_add, hamming_mulVec_columnDecoder, vec_add_self]
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  obtain ⟨⟨⟨hia, hiC⟩, hiK⟩, hiJ⟩ := hnot
  obtain ⟨w, hw, hout⟩ := hview i hiJ
  have hw' : w = c + g := funext fun k => by
    rw [hw k (notMem_empty k)]
    change c k + a k + e k + u k = c k + (a k + e k + u k)
    ring
  have hb : run L (load z (c + a + e + u)) (.syn i 0) =
      columnDecoder hammingChecks (hammingChecks *ᵥ g) i := by
    rw [hout 0]
    change columnDecoder hammingChecks (hammingChecks *ᵥ w) i = _
    rw [hw', mulVec_add, hc, zero_add]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [mem_supp7] at hi hia
  apply hi
  change e i + d i + (if i ∈ K then κ i else _) + (a i + e i + u i + _) = 0
  rw [ite_eq_right hiK, hb, hd i hiC, hu i hiC, not_not.mp hia]
  rw [show ∀ x y : ZMod 2, x + 0 + y + (0 + x + 0 + y) = (x + x) + (y + y) by intro x y; ring,
    h2, h2, add_zero]

/-! ### The whole gadget -/

/-- The faults of one half of the gadget, in the Pauli frame: the codeword `c` read off the
ideal ancilla, the ancilla preparation error `(aX, aZ)` left by `fp` preparation faults, the
faulty transversal CNOTs `C` with the errors `(dX, dZ)` they add on the data and `(uX, uZ)` on the
ancilla, the faulty run `L` of the classical decoders with initial scratch values `z`, and the
faulty controlled corrections `K` with the errors `(κX, κZ)` they apply. -/
structure HalfFaults where
  c : Fin 7 → ZMod 2
  aX : Fin 7 → ZMod 2
  aZ : Fin 7 → ZMod 2
  fp : ℕ
  C : Finset (Fin 7)
  dX : Fin 7 → ZMod 2
  dZ : Fin 7 → ZMod 2
  uX : Fin 7 → ZMod 2
  uZ : Fin 7 → ZMod 2
  L : List (FStep (SynReg 7 7 1))
  z : SynReg 7 7 1 → ZMod 2
  K : Finset (Fin 7)
  κX : Fin 7 → ZMod 2
  κZ : Fin 7 → ZMod 2

namespace HalfFaults

/-- The conditions on the faults of one half: `c` is a codeword, the preparation error has
weight at most `fp` (the fault-tolerance of the ancilla preparation), the errors of faulty
locations sit on those locations, and `L` is a faulty run of the decoders. -/
structure Valid (F : HalfFaults) : Prop where
  hc : hammingChecks *ᵥ F.c = 0
  ha : #(supp7 F.aX ∪ supp7 F.aZ) ≤ F.fp
  hdX : ∀ i ∉ F.C, F.dX i = 0
  hdZ : ∀ i ∉ F.C, F.dZ i = 0
  huX : ∀ i ∉ F.C, F.uX i = 0
  huZ : ∀ i ∉ F.C, F.uZ i = 0
  hL : F.L.map Prod.fst = decoderCircuit decode7
  hκX : ∀ i ∉ F.K, F.κX i = 0
  hκZ : ∀ i ∉ F.K, F.κZ i = 0

/-- The number of faults of one half. -/
def nf (F : HalfFaults) : ℕ := F.fp + #F.C + nfaults F.L + #F.K

/-- The same faults with the roles of `X` and `Z` exchanged. -/
def swap (F : HalfFaults) : HalfFaults :=
  { F with
    aX := F.aZ
    aZ := F.aX
    dX := F.dZ
    dZ := F.dX
    uX := F.uZ
    uZ := F.uX
    κX := F.κZ
    κZ := F.κX }

theorem Valid.swap {F : HalfFaults} (h : F.Valid) : F.swap.Valid :=
  ⟨h.hc, by simpa [HalfFaults.swap, union_comm] using h.ha, h.hdZ, h.hdX, h.huZ, h.huX, h.hL,
    h.hκZ, h.hκX⟩

end HalfFaults

/-- A Pauli error on the seven qubits, as its bit-flip and phase-flip patterns. -/
abbrev PauliErr := (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)

/-- The support of a Pauli error. -/
def suppP (E : PauliErr) : Finset (Fin 7) := supp7 E.1 ∪ supp7 E.2

/-- The bit-flip half of Figure 15.5 in the Pauli frame: the bit flips are corrected, and the
phase flips pick up the phase-flip part of the ancilla error (propagated back by the transversal
CNOT) and the errors of faulty locations. -/
def xHalf (F : HalfFaults) (E : PauliErr) : PauliErr :=
  (halfOut E.1 F.dX F.κX F.K (run F.L (load F.z (F.c + F.aX + E.1 + F.uX))),
    E.2 + F.dZ + F.aZ + F.κZ)

/-- The phase-flip half: the bit-flip half with `X` and `Z` exchanged. -/
def zHalf (F : HalfFaults) (E : PauliErr) : PauliErr := (xHalf F.swap E.swap).swap

/-- Measurement-free Steane error correction of Figure 15.5: the bit-flip half with faults
`F₁`, then the phase-flip half with faults `F₂`. -/
def steaneEC (F₁ F₂ : HalfFaults) (E : PauliErr) : PauliErr := zHalf F₂ (xHalf F₁ E)

theorem supp7_le_of_vanish {v : Fin 7 → ZMod 2} {S : Finset (Fin 7)} (h : ∀ i ∉ S, v i = 0) :
    supp7 v ⊆ S := fun i hi => by
  by_contra h'
  exact mem_supp7.mp hi (h i h')

/-- One half with faults, in the form used for the whole gadget. -/
theorem xHalf_supp {F : HalfFaults} (hF : F.Valid) {E : PauliErr}
    (hsmall : #(supp7 E.1) + F.nf ≤ 1) :
    ∃ R : Finset (Fin 7), #R ≤ F.nf ∧ supp7 (xHalf F E).1 ⊆ R ∧
      supp7 (xHalf F E).2 ⊆ supp7 E.2 ∪ R := by
  have hsmall' : #(supp7 E.1) + #(supp7 F.aX ∪ F.C) + nfaults F.L ≤ 1 := by
    have h1 := card_union_le (supp7 F.aX) F.C
    have h2 : #(supp7 F.aX) ≤ F.fp := (card_le_card subset_union_left).trans hF.ha
    unfold HalfFaults.nf at hsmall
    omega
  obtain ⟨U, J, hUJ, hsub⟩ := supp_halfOut_subset (κ := F.κX) (K := F.K) hF.hc hF.hdX hF.huX
    hF.hL F.z hsmall' (e := E.1)
  refine ⟨(supp7 F.aX ∪ supp7 F.aZ) ∪ F.C ∪ U ∪ F.K ∪ J, ?_, ?_, ?_⟩
  · refine (card_union_le _ _).trans ?_
    have := card_union_le ((supp7 F.aX ∪ supp7 F.aZ) ∪ F.C ∪ U) F.K
    have := card_union_le ((supp7 F.aX ∪ supp7 F.aZ) ∪ F.C) U
    have := card_union_le (supp7 F.aX ∪ supp7 F.aZ) F.C
    have := hF.ha
    unfold HalfFaults.nf
    omega
  · refine hsub.trans ?_
    intro i hi
    simp only [mem_union] at hi ⊢
    tauto
  · refine (supp7_add _ _).trans ?_
    intro i hi
    have h1 := supp7_add (E.2 + F.dZ) F.aZ
    have h2 := supp7_add E.2 F.dZ
    rcases mem_union.mp hi with hi | hi
    · rcases mem_union.mp (h1 hi) with hi | hi
      · rcases mem_union.mp (h2 hi) with hi | hi
        · exact mem_union_left _ hi
        · refine mem_union_right _ ?_
          have := supp7_le_of_vanish hF.hdZ hi
          simp only [mem_union] at this ⊢
          tauto
      · refine mem_union_right _ ?_
        simp only [mem_union] at hi ⊢
        tauto
    · refine mem_union_right _ ?_
      have := supp7_le_of_vanish hF.hκZ hi
      simp only [mem_union] at this ⊢
      tauto

/-- **Figure 15.5 is a fault-tolerant error correction: the correctness property**
(Gottesman, Section 15.3.1, Figure 15.5, with the property ECCP of Definition 10.18 for `t = 1`).
If the weight of the incoming Pauli error plus the number of faults in the two halves is at
most one, the outgoing error has weight at most the number of faults: without faults the
incoming error of weight at most one is corrected, and one fault anywhere (in an ancilla
preparation, a transversal CNOT, a classical decoder or a controlled correction) leaves an error
on at most one qubit. -/
theorem steaneEC_eccp {F₁ F₂ : HalfFaults} (h₁ : F₁.Valid) (h₂ : F₂.Valid) {E : PauliErr}
    (hsmall : #(suppP E) + (F₁.nf + F₂.nf) ≤ 1) :
    #(suppP (steaneEC F₁ F₂ E)) ≤ F₁.nf + F₂.nf := by
  have hE1 : #(supp7 E.1) ≤ #(suppP E) := card_le_card subset_union_left
  have hE2 : #(supp7 E.2) ≤ #(suppP E) := card_le_card subset_union_right
  obtain ⟨R₁, hR₁, hX₁, hZ₁⟩ := xHalf_supp h₁ (E := E) (by omega)
  -- the phase-flip half sees the phase flips after the first half
  have hmid : #(supp7 (xHalf F₁ E).2) + F₂.nf ≤ 1 := by
    have := (card_le_card hZ₁).trans (card_union_le _ _)
    omega
  obtain ⟨R₂, hR₂, hX₂, hZ₂⟩ := xHalf_supp h₂.swap (E := (xHalf F₁ E).swap)
    (by simpa [HalfFaults.nf, HalfFaults.swap] using hmid)
  have hnf : F₂.swap.nf = F₂.nf := rfl
  rw [hnf] at hR₂
  have hsub : suppP (steaneEC F₁ F₂ E) ⊆ (supp7 (xHalf F₁ E).1 ∪ R₂) ∪ R₂ := by
    unfold suppP steaneEC zHalf
    exact union_subset_union (by simpa using hZ₂) (by simpa using hX₂)
  -- if the first half has a fault, the incoming error and the second half are fault-free
  by_cases hF₁ : F₁.nf = 0
  · have hR₁0 : R₁ = ∅ := card_eq_zero.mp (by omega)
    rw [hR₁0] at hX₁
    have hX₁0 : supp7 (xHalf F₁ E).1 = ∅ := subset_empty.mp hX₁
    rw [hX₁0, empty_union, union_self] at hsub
    exact (card_le_card hsub).trans (by omega)
  · have hR₂0 : R₂ = ∅ := card_eq_zero.mp (by omega)
    rw [hR₂0, union_empty, union_empty] at hsub
    exact (card_le_card (hsub.trans hX₁)).trans (by omega)

namespace HalfFaults

/-- A half without quantum faults has no quantum errors. -/
theorem Valid.eq_zero {F : HalfFaults} (hF : F.Valid) (hfp : F.fp = 0) (hC : F.C = ∅)
    (hK : F.K = ∅) :
    F.aX = 0 ∧ F.aZ = 0 ∧ F.dX = 0 ∧ F.dZ = 0 ∧ F.uX = 0 ∧ F.uZ = 0 ∧ F.κX = 0 ∧
      F.κZ = 0 := by
  have ha := hF.ha
  rw [hfp, Nat.le_zero, card_eq_zero, union_eq_empty] at ha
  have hzero : ∀ v : Fin 7 → ZMod 2, supp7 v = ∅ → v = 0 := fun v hv => funext fun i => by
    by_contra h
    have : i ∈ supp7 v := mem_supp7.mpr h
    rw [hv] at this
    simp at this
  refine ⟨hzero _ ha.1, hzero _ ha.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine funext fun i => ?_
  · exact hF.hdX i (by simp [hC])
  · exact hF.hdZ i (by simp [hC])
  · exact hF.huX i (by simp [hC])
  · exact hF.huZ i (by simp [hC])
  · exact hF.hκX i (by simp [hK])
  · exact hF.hκZ i (by simp [hK])

theorem nf_eq_zero {F : HalfFaults} (h : F.nf = 0) :
    F.fp = 0 ∧ F.C = ∅ ∧ nfaults F.L = 0 ∧ F.K = ∅ := by
  unfold nf at h
  exact ⟨by omega, card_eq_zero.mp (by omega), by omega, card_eq_zero.mp (by omega)⟩

end HalfFaults

/-- A half without quantum faults: the bit flips go through the decoders, the phase flips are
untouched. -/
theorem xHalf_of_eq_zero {F : HalfFaults} (hF : F.Valid) (hfp : F.fp = 0) (hC : F.C = ∅)
    (hK : F.K = ∅) (E : PauliErr) :
    xHalf F E = (halfOut E.1 0 F.κX ∅ (run F.L (load F.z (F.c + E.1))), E.2) := by
  obtain ⟨haX, haZ, hdX, hdZ, huX, -, -, hκZ⟩ := hF.eq_zero hfp hC hK
  simp only [xHalf, haX, add_zero, huX, hdX, hK, hdZ, haZ, hκZ]

/-- A half without faults maps the bit flips to a codeword and leaves the phase flips alone. -/
theorem xHalf_of_nf_eq_zero {F : HalfFaults} (hF : F.Valid) (h0 : F.nf = 0) (E : PauliErr) :
    hammingChecks *ᵥ (xHalf F E).1 = 0 ∧ (xHalf F E).2 = E.2 := by
  obtain ⟨hfp, hC, hL, hK⟩ := HalfFaults.nf_eq_zero h0
  rw [xHalf_of_eq_zero hF hfp hC hK]
  exact ⟨hamming_mulVec_halfOut hF.hc hF.hL hL _ _, rfl⟩

/-- **Figure 15.5 is a fault-tolerant error correction: the recovery property without faults**
(Gottesman, Section 15.3.1, Figure 15.5, with the property ECRP of Definition 10.17). Without
faults, every incoming Pauli error leaves the gadget as a pair of Hamming codewords: the output
is back in the code space. -/
theorem steaneEC_ecrp {F₁ F₂ : HalfFaults} (h₁ : F₁.Valid) (h₂ : F₂.Valid)
    (h0 : F₁.nf + F₂.nf = 0) (E : PauliErr) :
    hammingChecks *ᵥ (steaneEC F₁ F₂ E).1 = 0 ∧ hammingChecks *ᵥ (steaneEC F₁ F₂ E).2 = 0 := by
  obtain ⟨hx1, hx2⟩ := xHalf_of_nf_eq_zero h₁ (by omega) E
  obtain ⟨hz1, hz2⟩ := xHalf_of_nf_eq_zero h₂.swap (show F₂.swap.nf = 0 by
    change F₂.nf = 0; omega) (xHalf F₁ E).swap
  refine ⟨?_, hz1⟩
  change hammingChecks *ᵥ (xHalf F₂.swap (xHalf F₁ E).swap).2 = 0
  rw [hz2]
  exact hx1

/-- **Figure 15.5 is a fault-tolerant error correction: the recovery property** (Gottesman,
Section 15.3.1, Figure 15.5, with the property ECRP of Definition 10.17 for `t = 1`). With at
most one fault in the gadget, every incoming Pauli error leaves the gadget within the number of
faults of a pair of Hamming codewords: the output differs from a state of the code space on at
most one qubit. -/
theorem steaneEC_ecrp_le_one {F₁ F₂ : HalfFaults} (h₁ : F₁.Valid) (h₂ : F₂.Valid)
    (hle : F₁.nf + F₂.nf ≤ 1) (E : PauliErr) :
    ∃ cX cZ : Fin 7 → ZMod 2, hammingChecks *ᵥ cX = 0 ∧ hammingChecks *ᵥ cZ = 0 ∧
      #(supp7 ((steaneEC F₁ F₂ E).1 + cX) ∪ supp7 ((steaneEC F₁ F₂ E).2 + cZ)) ≤
        F₁.nf + F₂.nf := by
  have hself : ∀ v : Fin 7 → ZMod 2, supp7 (v + v) = ∅ := fun v => by
    rw [vec_add_self]; simp [supp7]
  by_cases hF₂ : F₂.nf = 0
  · -- the phase-flip half is fault-free
    obtain ⟨hz1, hz2⟩ := xHalf_of_nf_eq_zero h₂.swap (show F₂.swap.nf = 0 from hF₂)
      (xHalf F₁ E).swap
    have hout1 : (steaneEC F₁ F₂ E).1 = (xHalf F₁ E).1 := hz2
    by_cases hF₁ : F₁.nf = 0
    · obtain ⟨hx1, -⟩ := xHalf_of_nf_eq_zero h₁ hF₁ E
      refine ⟨(steaneEC F₁ F₂ E).1, (steaneEC F₁ F₂ E).2, by rw [hout1]; exact hx1, hz1, ?_⟩
      rw [hself, hself, union_empty]
      simp
    · obtain ⟨cX, hcX, hcX'⟩ := exists_codeword_card_le_one (steaneEC F₁ F₂ E).1
      refine ⟨cX, (steaneEC F₁ F₂ E).2, hcX, hz1, ?_⟩
      rw [hself, union_empty]
      omega
  · have hF₁ : F₁.nf = 0 := by omega
    obtain ⟨hx1, hx2⟩ := xHalf_of_nf_eq_zero h₁ hF₁ E
    obtain ⟨U, J, hUJ, hnear⟩ := halfOut_add_codeword (e := (xHalf F₁ E).2)
      (a := F₂.aZ) (κ := F₂.κZ) (K := F₂.K) h₂.hc h₂.hdZ h₂.huZ h₂.hL F₂.z
    by_cases hU : U = ∅
    · obtain ⟨cZ, hcZ, hsub⟩ := hnear hU
      refine ⟨(xHalf F₁ E).1, cZ, hx1, hcZ, ?_⟩
      have hsubX : supp7 ((steaneEC F₁ F₂ E).1 + (xHalf F₁ E).1) ⊆
          supp7 F₂.aX ∪ F₂.C ∪ F₂.K := by
        intro i hi
        have hout : (steaneEC F₁ F₂ E).1 = (xHalf F₁ E).1 + F₂.dX + F₂.aX + F₂.κX := rfl
        rw [mem_supp7, hout] at hi
        simp only [Pi.add_apply] at hi
        by_contra hnot
        simp only [mem_union, mem_supp7, not_or, not_not] at hnot
        apply hi
        rw [h₂.hdX i hnot.1.2, hnot.1.1, h₂.hκX i hnot.2]
        have h2 : ∀ x : ZMod 2, x + 0 + 0 + 0 + x = 0 := by decide
        exact h2 _
      have hsubZ : supp7 ((steaneEC F₁ F₂ E).2 + cZ) ⊆ supp7 F₂.aZ ∪ F₂.C ∪ F₂.K ∪ J := hsub
      refine (card_le_card (union_subset_union hsubX hsubZ)).trans ?_
      have hcover : (supp7 F₂.aX ∪ F₂.C ∪ F₂.K) ∪ (supp7 F₂.aZ ∪ F₂.C ∪ F₂.K ∪ J) ⊆
          (supp7 F₂.aX ∪ supp7 F₂.aZ) ∪ F₂.C ∪ F₂.K ∪ J := by
        intro i hi
        simp only [mem_union] at hi ⊢
        rcases hi with ((h | h) | h) | (((h | h) | h) | h)
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      refine (card_le_card hcover).trans ?_
      have := card_union_le ((supp7 F₂.aX ∪ supp7 F₂.aZ) ∪ F₂.C ∪ F₂.K) J
      have := card_union_le ((supp7 F₂.aX ∪ supp7 F₂.aZ) ∪ F₂.C) F₂.K
      have := card_union_le (supp7 F₂.aX ∪ supp7 F₂.aZ) F₂.C
      have := h₂.ha
      have : #J ≤ nfaults F₂.L := by omega
      unfold HalfFaults.nf at hle ⊢
      omega
    · -- a fault spoils a bit of the views: the quantum part of the second half is fault-free
      have hU1 : 1 ≤ #U := card_pos.mpr (nonempty_iff_ne_empty.mpr hU)
      have hq : F₂.fp = 0 ∧ F₂.C = ∅ ∧ F₂.K = ∅ := by
        unfold HalfFaults.nf at hle
        exact ⟨by omega, card_eq_zero.mp (by omega), card_eq_zero.mp (by omega)⟩
      obtain ⟨-, -, -, -, -, -, hκX, -⟩ := h₂.eq_zero hq.1 hq.2.1 hq.2.2
      have hxs := xHalf_of_eq_zero h₂.swap hq.1 hq.2.1 hq.2.2 (xHalf F₁ E).swap
      have hout1 : (steaneEC F₁ F₂ E).1 = (xHalf F₁ E).1 := by
        change (xHalf F₂.swap (xHalf F₁ E).swap).2 = _
        rw [hxs]
        rfl
      obtain ⟨cZ, hcZ, hcZ'⟩ := exists_codeword_card_le_one (steaneEC F₁ F₂ E).2
      refine ⟨(xHalf F₁ E).1, cZ, hx1, hcZ, ?_⟩
      rw [hout1, hself, empty_union]
      omega

end MeasurementFreeSteane

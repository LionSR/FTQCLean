/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157DevRead

/-!
# Lemma 15.7: the binary frame of `FT(E)` as a classical frame

A pattern of Pauli faults with flips of `FT(E)` has a binary frame (`QHam.gfr`): the `X` and
`Z` bits of every qubit, a flip and a sign bit at every location. The classical model of
Lemma 14.5 (`STower.frun`) keeps the bits of the qubits in two pictures and the records, with
faults acting after their locations. The two agree once the operators before a location are
pushed through it: an operator before a measurement flips its record and stays after it, an
operator before a `CNOT`, a Hadamard or a phase gate is conjugated through it, an operator
before a preparation only flips the cell and the sign bit of the preparation. The qubits of
the data blocks are never measured, and a measured ancilla is never used again, so the bits
the binary frame clears at a measurement are never read.

The readings of the \*-decoder see the records, the cells and sign bits of the preparations
of the data blocks of the preparation gadgets, the sign bits of the measured ancillas of the
measurement gadgets and the data blocks at the end. They are those of the frame
`QHam.clB` built from a classical pattern supported on the same locations, with error bits at
the faulty preparations.

## Main statements

* `QHam.sft_meas_isolated`: no data qubit of `FT(E)` is measured, and a measured qubit is not
  used afterwards.
* `QHam.exists_clF`: the binary frame agrees with `QHam.clB` at every bit the decoder reads.
* `QHam.read_congr`: the readings depend only on these bits.
* `QHam.exists_clB`: the readings of the binary frame are those of `QHam.clB`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755); Lemma 14.5; Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ld_bridge size=S route=unfold ftProg, blockProg, gadOp, pOp, hOp, ecOp
/-- **The measurements of `FT(E)` act on ancillas that are not used afterwards.** -/
theorem sft_meas_isolated (E : STower.Circuit Out)
    (A B : List ((sft E.fixC).L × Op (sft E.fixC).Q))
    (x : (sft E.fixC).L × Op (sft E.fixC).Q) (hx : (sft E.fixC).prog = A ++ x :: B)
    (u : (sft E.fixC).Q) (hu : x.2 = Op.meas u) :
    (∀ q : E.Q, u.1 ≠ Sum.inl q) ∧ ∀ y ∈ B, u ∉ y.2.supp := by
  sorry

-- SKEL unit=g15.ld_bridge size=L route=push before-operators through each location; gRun vs frun
/-- **The binary frame of `FT(E)` agrees with a classical frame** at every bit the decoder
reads: the cells of the measurements, the cells and sign bits of the preparations of the data
blocks of the preparations of `E`, the sign bits of the measurements of `E` and the data
qubits. The classical pattern `F` and the error bits `ε` vanish off the support of `G₁`. -/
theorem exists_clF (E : STower.Circuit Out) (σ : E.L → ℕ) {Φ₁ : Finset (sft E.fixC).L}
    {G₁ : (sft E.fixC).L → GFault (sft E.fixC).Q} (hG : GSupp (sft E.fixC) Φ₁ G₁) :
    ∃ (F : Site E.fixC.prog → Fault) (ε : Site E.fixC.prog → Bool × Bool),
      (∀ s, s ∉ Φ₁ → F s = 0) ∧ (∀ s, s ∉ Φ₁ → ε s = (false, false)) ∧
      (∀ (s : (sft E.fixC).L) (u : (sft E.fixC).Q), (s, Op.meas u) ∈ (sft E.fixC).prog →
        ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).c (.inl s) = (clB E σ F ε).c (.inl s)) ∧
      (∀ (l : E.L) (q : E.Q) (i : Fin 7), (l, Op.prep q) ∈ E.fixC.prog →
        ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).c (prepCell E σ l i) =
            (clB E σ F ε).c (prepCell E σ l i) ∧
          ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).a (prepCell E σ l i) =
            (clB E σ F ε).a (prepCell E σ l i)) ∧
      (∀ (l : E.L) (q : E.Q) (i : Fin 7), (l, Op.meas q) ∈ E.fixC.prog →
        ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).a (measCell E σ l i) =
          (clB E σ F ε).a (measCell E σ l i)) ∧
      ∀ (q : E.Q) (i : Fin 7),
        ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).x (dataQub E σ q i) =
            (clB E σ F ε).x (dataQub E σ q i) ∧
          ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ).z (dataQub E σ q i) =
            (clB E σ F ε).z (dataQub E σ q i) := by
  sorry

-- SKEL unit=g15.ld_bridge size=M route=unfold Dread, Sread, starFam, liveDec, recS; regRec congr
/-- **The readings of a frame depend only on the bits the decoder reads**: the cells of the
measurements, the cells and sign bits of the preparations of the data blocks, the sign bits
of the measurements of `E` and the data qubits. -/
theorem read_congr (E : STower.Circuit Out) (σ : E.L → ℕ) {W W' : BFr (ftW E σ).L (ftW E σ).Q}
    (hm : ∀ (s : (sft E.fixC).L) (u : (sft E.fixC).Q), (s, Op.meas u) ∈ (sft E.fixC).prog →
      W.c (.inl s) = W'.c (.inl s))
    (hp : ∀ (l : E.L) (q : E.Q) (i : Fin 7), (l, Op.prep q) ∈ E.fixC.prog →
      W.c (prepCell E σ l i) = W'.c (prepCell E σ l i) ∧
        W.a (prepCell E σ l i) = W'.a (prepCell E σ l i))
    (ha : ∀ (l : E.L) (q : E.Q) (i : Fin 7), (l, Op.meas q) ∈ E.fixC.prog →
      W.a (measCell E σ l i) = W'.a (measCell E σ l i))
    (hd : ∀ (q : E.Q) (i : Fin 7),
      W.x (dataQub E σ q i) = W'.x (dataQub E σ q i) ∧
        W.z (dataQub E σ q i) = W'.z (dataQub E σ q i)) :
    Dread E σ W = Dread E σ W' ∧ Sread E σ W = Sread E σ W' := by
  sorry

/-- **The readings of the binary frame of `FT(E)` are those of a classical frame** with faults
and error bits supported on the support of the pattern. -/
theorem exists_clB (E : STower.Circuit Out) (σ : E.L → ℕ) {Φ₁ : Finset (sft E.fixC).L}
    {G₁ : (sft E.fixC).L → GFault (sft E.fixC).Q} (hG : GSupp (sft E.fixC) Φ₁ G₁) :
    ∃ (F : Site E.fixC.prog → Fault) (ε : Site E.fixC.prog → Bool × Bool),
      (∀ s, s ∉ Φ₁ → F s = 0) ∧ (∀ s, s ∉ Φ₁ → ε s = (false, false)) ∧
      Dread E σ ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ) = Dread E σ (clB E σ F ε) ∧
      Sread E σ ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ) = Sread E σ (clB E σ F ε) := by
  obtain ⟨F, ε, hF, hε, hm, hp, ha, hd⟩ := exists_clF E σ hG
  exact ⟨F, ε, hF, hε, read_congr E σ hm hp ha hd⟩

end QHam

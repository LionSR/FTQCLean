/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitIndependentClose
import FTQCLean.FT.Generic.KitStabPrepHam

/-!
# The threshold theorem for independent coherent errors and universal computations

Gottesman, Section 15.8.2: every location of the simulation performs a quantum operation of its own
within `δ` of the ideal one in diamond norm (eq. (15.31)), for example a gate that rotates by a
wrong angle (eq. (15.32)). There is a threshold for `δ` below which the final outcome distribution
goes to the correct one with the number of levels.

This file proves this for the simulation of a circuit over a finite gate set by the concatenation of
a stabilizer code, with the preparation of the input, the distillation of the magic states and the
measurements by the noisy gadgets, starting in any pure state of the physical qubits. The program of
the word has a wait location on every idle qubit after each of its locations (`StabKit.magicSpec`,
Definition 10.1), and every location of the simulation, the waits included, has a channel of its
own. The threshold for the amplitude `q` is `StabKit.towThreshold S t`, the same as for Hamiltonian
noise. An over-rotation by the angle `δ` about a Hamiltonian of norm `1` has the amplitude `δ`; an
operation within `δ` of the ideal one in diamond norm has the amplitude `2 √δ`.

The classical computer is without error, as in the source.

## Main definitions

* `StabKit.PrepNoisyClose`: the outcome distributions of the simulation with independent noise of
  the amplitude `q` are close to a distribution.

## Main statements

* `StabKit.threshold_coherent_prep_cliffordT`, `StabKit.threshold_coherent_prep_gateSet`: **the
  threshold theorem for independent coherent errors**, for Clifford + `T` words and for circuits
  over a finite gate set.
* `StabKit.threshold_coherent_prep_shared_gateSet`: the same with raw magic states that share
  registers.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.31)-(15.42), Theorems 15.1 and 15.5, Sections 13.3-13.5.
-/

open Finset Matrix

namespace HilbertMB.StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh
  CoherentTower Compile DistillTower CDist DiamondKraus

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- **The outcome distributions with independent coherent errors are within `ε` of `τ`**: for the
simulation of the program with the preparation of its qubits, every pure initial state `ψ` of the
physical qubits and all trace-preserving channels of the locations, chosen by the classical memory.
The channels have Kraus operators within the amplitude `q` of the ideal ones (eq. (15.33)), or
their diamond distance from the ideal locations is at most `q ^ 2 / 4` (eq. (15.31)). -/
def PrepNoisyClose (hk : 0 < S.numLogical) (t : ℕ) (gl : List (RGate κ)) (r L : ℕ) {V : Type}
    [Fintype V] [DecidableEq V] (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L) (q : ℝ)
    (τ : (κ → F2) → ℝ) (ε : ℝ) : Prop :=
  ∀ (ψ : ((levSeq (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e)).B →
      TowLb S.numLogical 0) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (T : ((levSeq (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e)).circ.withInput
      ψ hψ).Chans) (hT : ∀ i m, (T i m).IsTP),
    (T.AmpClose q ∨ ∀ i m, IndependentNoise.diamondNorm ((T i m).map -
      (instrFamily ((towA S.numLogical True 0).gate _ (((levSeq (towK hk t True) (L + 1)
        (towPlace (prepSpec gl r) L e)).circ.withInput ψ hψ).prog.sel i m))).map) ≤ q ^ 2 / 4) →
      statDist (ACircuit.noisy T hT).out τ ≤ ε

/-- A physical location acts on at most two qubits. -/
theorem card_locY_le {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] {k : ℕ} {u : Prop}
    (C : ACircuit (towA k u 0) n B M Out) (i : Fin (n + 2)) : Fintype.card (C.LocY i) ≤ 4 := by
  change Fintype.card (Fin ((towA k u 0).ar (C.prog.sh i)) → F2) ≤ 4
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact (Nat.pow_le_pow_right two_pos (ar_le_two (C.prog.sh i))).trans_eq (by norm_num)

/-- **From the coherent families to independent coherent errors.** -/
theorem PrepCohClose.noisyClose {hk : 0 < S.numLogical} {gl : List (RGate κ)} {r L : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] {e : (magicSpec gl r).B ↪ V × Lam S.numLogical L} {q : ℝ}
    {τ : (κ → F2) → ℝ} {ε : ℝ} (h : PrepCohClose.{0} hk t gl r L e q τ ε) (hq : 0 ≤ q) :
    PrepNoisyClose hk t gl r L e q τ ε := by
  intro ψ hψ T hT hc
  have hcut := cutSeq_le (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e)
    (two_mul_card_le gl r L e)
  have h1 := h.withInput ψ hψ
  refine hc.elim (fun hc => h1.statDist_noisy_of_ampClose hcut hq hT hc hT fun _ _ _ _ => rfl)
    fun hc => h1.statDist_noisy hcut hq hT fun i m => ?_
  refine (mul_le_mul (Nat.cast_le.2 (card_locY_le _ i)) (hc i m)
    (IndependentNoise.diamondNorm_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
  rw [Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)]

/-- **The threshold theorem for independent coherent errors and Clifford + `T` words** (Gottesman,
Section 15.8.2 with Sections 13.3-13.5). Let `S` be a stabilizer code with a logical qubit and
distance at least `2 t + 1`, `t ≥ 1`, and let `0 ≤ q ≤ StabKit.towThreshold S t`. For every
Clifford + `T` word and every `ε > 0` there is a number of rounds of distillation such that, from
some level of concatenation on, for every placement of the qubits of the program at logical qubits
of blocks of the highest level in which the raw magic states are alone in their blocks, the
simulation in which every location performs a quantum operation of its own, within the amplitude `q`
of the ideal one or within `q ^ 2 / 4` in diamond norm, gives an outcome distribution within `ε` of
the measurement distribution of the word applied to `|0…0⟩`, from every pure state of the physical
qubits. All gadgets are subject to the noise, those of the preparation of
the input, of the magic states and of the final measurement included. -/
theorem threshold_coherent_prep_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {q : ℝ} (hq : 0 ≤ q) (hle : q ≤ towThreshold S t) (gl : List (RGate κ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        PrepNoisyClose hk t gl r L e q (wordLaw gl) ε := by
  obtain ⟨r, L₀, h⟩ := threshold_prep_cliffordT.{0} hk hd ht hq hle gl hε
  exact ⟨r, L₀, fun L hL V _ _ e he => (h L hL V e he).noisyClose hq⟩

/-- **The threshold theorem for independent coherent errors and circuits over a finite gate set**
(Gottesman, Section 15.8.2 with Sections 13.3-13.5, 15.1.1 and Theorem 15.1): under the hypotheses
of `StabKit.threshold_coherent_prep_cliffordT`, for every finite family of unitary gates, every
circuit `c` of gates of the family and every `ε > 0` there are a word over `H`, `T`, `T†` and
`CNOT`, a number of rounds and a number of levels from which on the outcome distribution of the
simulation of the program of the word, with the preparation of its qubits, is within `ε` of the
measurement distribution of `c` on `|0…0⟩`. -/
theorem threshold_coherent_prep_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {q : ℝ} (hq : 0 ≤ q) (hle : q ≤ towThreshold S t)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        PrepNoisyClose hk t gl r L e q (gateSetLaw U c) ε := by
  obtain ⟨gl, r, L₀, h⟩ := threshold_prep_gateSet.{0} hk hd ht hq hle U c hε
  exact ⟨gl, r, L₀, fun L hL V _ _ e he => (h L hL V e he).noisyClose hq⟩

/-- **The threshold theorem for independent coherent errors and circuits over a finite gate set
with raw magic states that share registers**: the statement of
`StabKit.threshold_coherent_prep_gateSet` for the placements and the threshold of
`StabKit.threshold_prep_shared_cliffordT`, with at most `a` raw magic states in one block. -/
theorem threshold_coherent_prep_shared_gateSet (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {q : ℝ} (hq : 0 ≤ q) {a : ℕ}
    (hle : q ≤ shareThreshold S t a)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Apart e isInj a →
        PrepNoisyClose hk t gl r L e q (gateSetLaw U c) ε := by
  obtain ⟨gl, r, L₀, h⟩ := threshold_prep_shared_gateSet.{0} hk hd ht hq hle U c hε
  exact ⟨gl, r, L₀, fun L hL V _ _ e he => (h L hL V e he).noisyClose hq⟩

end HilbertMB.StabKit

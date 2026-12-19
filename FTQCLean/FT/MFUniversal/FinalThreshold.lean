/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.DistThreshold
import FTQCLean.FT.MFUniversal.FinalAdaptive
/-!
# The threshold for universal computation without measurement (Section 15.3.1)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1
(pp. 286–291): there is a threshold for fault-tolerant universal quantum computation in
which the measurements and the classical processing of the protocol are replaced by quantum
circuits; nothing is measured before the end of the computation, and the classical data is
kept in repetition codes and processed by gates that fail like all other gates.

The two statements of this file replace `HilbertMB.MemTower.FProg.threshold_gateSet_wait_mf`
and `CRec.threshold_adaptive_mf`, in which the classical processing is a noiseless register
with coherently controlled gates of unbounded size. Here every location of the final circuit
is one of the measurement-free tower (`MFGad.towerT`): preparations of `|0⟩`, `CNOT`,
Hadamard and phase gates, bottom magic states, resets of bits, copies, reversible gates on
bits and Pauli and phase gates controlled by bits; the magic states are distilled by
factories without measurement (`MFGad.distN`), their decisions taken on bits.

* A circuit over a finite gate set is compiled to a Clifford+`T` word (Solovay–Kitaev,
  Section 15.1.1) and the word to a circuit without measurement (`MFGad.wordCT`).
* An ideal adaptive circuit (measurements at any time, every gate chosen by a function of
  the earlier outcomes) is compiled to an adaptive word and the word to a circuit without
  measurement (`MFGad.awCT`): outcomes are copied onto bits, and the function choosing a
  gate is computed by a reversible gate on bits.

**Restrictions.** Distance 3 (the 7-qubit code); the final readout of all wires is ideal;
the accuracy is reached for some number `k` of rounds of distillation and all large levels
`l`, both depending on the index type of the noise, and no bound on the size of the final
circuit is stated; the threshold `min (1 / (2 C), 1 / (420 (2 M + 3)))` is not optimized.
For adaptive circuits the function choosing a gate is one reversible gate on the bits it
reads, so the constant `C` depends on the number `d` of outcomes a choice may depend on.

## Main definitions

* `MFGad.mfThreshold`: the threshold rate for locations on at most `m` wires.

## Main statements

* `MFGad.threshold_gateSet_mfT`: the threshold theorem without measurement for circuits
  over a finite gate set.
* `MFGad.threshold_adaptive_mfT`: the same for ideal adaptive circuits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 15.1.1, Theorems 10.4, 15.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MagicRealize CRec MemTower.FProg

namespace MFGad

universe u

/-- **The threshold rate of the measurement-free universal protocol** for circuits whose
locations act on at most `m` wires: `min (1 / (2 C), 1 / (420 (2 M + 3)))`, for the constant
`C = C(2 max(m, 15) N + M + 1, 2)` of the level reduction and the number `M + 1` of
locations of a gadget. -/
noncomputable def mfThreshold (m : ℕ) : ℝ :=
  min (1 / (2 * (thrC m : ℝ))) (1 / (420 * (2 * (mfM : ℝ) + 3)))

/-- The constant of the level reduction is positive: a gadget has more than `112`
locations. -/
theorem thrC_pos (m : ℕ) : 0 < thrC m := by
  have hM : 112 ≤ mfM := Nat.le_add_left 112 _
  exact Nat.choose_pos ((show 2 ≤ mfM + 1 by omega).trans (Nat.le_add_left _ _))

/-- The threshold rate is positive. -/
theorem mfThreshold_pos (m : ℕ) : 0 < mfThreshold m := by
  have h := thrC_pos m
  have h' : (0 : ℝ) < thrC m := by exact_mod_cast h
  exact lt_min (by positivity) (by positivity)

/-- A rate at most the threshold satisfies the two conditions of the measurement-free
tower. -/
theorem le_mfThreshold {m : ℕ} {p : ℝ} (hp : p ≤ mfThreshold m) :
    (thrC m : ℝ) * p ≤ 1 / 2 ∧ 420 * (2 * (mfM : ℝ) + 3) * p ≤ 1 := by
  have h1 := hp.trans (min_le_left _ _)
  have h2 := hp.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  refine ⟨?_, by linarith⟩
  rcases Nat.eq_zero_or_pos (thrC m) with h0 | h0
  · rw [h0]
    norm_num
  · have h' : (0 : ℝ) < thrC m := by exact_mod_cast h0
    rw [le_div_iff₀ (by positivity)] at h1
    linarith

/-- **The threshold theorem for universal computation without measurement, circuits over a
finite gate set** (Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1 and
Theorem 15.1; restricted to distance 3 and an ideal final readout). For a finite family of
gates there is a constant `K` such that for every rate `p ≤ mfThreshold 2`, every circuit
`c` of gates of the family applied to `|0…0⟩` and followed by the measurement of every
qubit, and every `ε > 0`, there are a Clifford+`T` word `gl` of at most
`K n log (2 + 2 n / ε) ^ 4` gates and a number `k` of rounds of distillation such that for
all sufficiently high levels `l` of the measurement-free tower the final circuit (the word
compiled to magic state injections, its magic states distilled `k` times by factories
without measurement, concatenated `l` times), under every adversarial noise of rate at
most `p` at every location, gives an outcome distribution within `ε` of the outcome law of
`c`. Nothing is measured before the final readout, and all classical processing is done by
locations of the circuit on bits. -/
theorem threshold_gateSet_mfT {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ mfThreshold 2 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, κ g ↪ ι))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound K 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (towerT (distN (wordCT gl).comp k) l).Ws.noisy I,
            (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := exists_word_approx U
  refine ⟨K, hK0, fun {p} hp0 hp ι _ _ c I _ ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hK c (half_pos hε)
  obtain ⟨h1, h2⟩ := le_mfThreshold hp
  obtain ⟨k, l₀, hkl⟩ := (wordCT gl).exists_statDist_le (card_supp_wordCT_le gl) I hp0 h1 h2
    (half_pos hε)
  refine ⟨gl, k, l₀, hlen, fun l hl ν hν => ?_⟩
  have h3 := hkl l hl ν hν
  rw [ideal_wordCT] at h3
  linarith [statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c)]

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)]

/-- **The threshold theorem for universal computation without measurement, ideal adaptive
circuits** (Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1; restricted to
distance 3, an ideal final readout and choices depending on at most `d` outcomes). For
gates `V k a` chosen among finitely many kinds and parameters and every `d` there is a
constant `Kc` such that for every rate `p ≤ mfThreshold (max 2 (d + 1))`, every ideal
adaptive circuit `c` (measurements at any time, the parameter of every gate a function of
at most `d` earlier outcomes) and every `ε > 0`, there are words `w` of the controlled
unitaries, of total size at most `Kc T log (2 + 2 T / ε) ^ 4`, and a number `k` of rounds of
distillation such that for all sufficiently high levels `l` the final circuit (the compiled
adaptive word with its measurements replaced by copies onto bits and its choices computed by
reversible gates on bits, compiled to magic state injections, distilled `k` times,
concatenated `l` times), under every adversarial noise of rate at most `p` at every
location, gives the final outcomes and the records of `c` within `ε`. Nothing is measured
before the final readout. -/
theorem threshold_adaptive_mfT (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (d : ℕ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ mfThreshold (max 2 (d + 1)) →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R), (∀ a ∈ c.layers.flatten, aiFan a ≤ d) →
        ∀ (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (k l₀ : ℕ),
          (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound Kc 4 c.size (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise (towerT (distN (awCT (cword c w).get cRd).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (aLaw V c) ≤ ε := by
  obtain ⟨Kc, hK0, hK⟩ := exists_cword V
  refine ⟨Kc, hK0, fun {p} hp0 hp ι R _ _ _ _ _ c hc I _ ε hε => ?_⟩
  obtain ⟨w, hlen, hw⟩ := hK c (half_pos hε)
  obtain ⟨h1, h2⟩ := le_mfThreshold hp
  obtain ⟨k, l₀, hkl⟩ := (awCT (cword c w).get cRd).exists_statDist_le
    (card_supp_awCT_le _ _ (alFan_cword_le c w hc)) I hp0 h1 h2 (half_pos hε)
  refine ⟨w, k, l₀, hlen, fun l hl ν hν => ?_⟩
  have h3 := hkl l hl ν hν
  rw [ideal_awCT _ (slotsInj_cword c w)] at h3
  linarith [statDist_triangle ν.out (awLaw (cword c w).get cRd) (aLaw V c)]

end MFGad

end HilbertMB

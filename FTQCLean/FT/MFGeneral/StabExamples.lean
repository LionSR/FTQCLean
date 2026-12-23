/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.StabThreshold
import FTQCLean.Stabilizer.HGP
/-!
# Measurement-free fault tolerance with surface codes (Section 15.3.1)

Gottesman, Section 15.3.1. The theorems of `FTQCLean.FT.MFGeneral.StabThreshold` hold for every
stabilizer code with one logical qubit and distance at least `2 t + 1`. For every number `t` of
faults there is such a code: the surface code with `(2 t + 1) ^ 2 + (2 t) ^ 2` qubits. This file
states the result for these codes.

## Main statements

* `distGE_surfaceCode`: the surface codes have distance at least `2 t + 1`.
* `threshold_gateSet_surfaceCode`: the threshold theorem without measurement for surface codes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Theorem 15.1.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire KitCode MFGad MFGen MagicRealize CRec MemTower.FProg

universe u

/-- **The surface code with `(2 t + 1) ^ 2 + (2 t) ^ 2` qubits has distance at least
`2 t + 1`.** -/
theorem distGE_surfaceCode (t : ℕ) : (surfaceCode (2 * t)).toStabCode.DistGE (2 * t + 1) :=
  StabCode.le_distance_iff.1 (distance_surfaceCode (2 * t)).ge

/-- **The threshold theorem without measurement for surface codes** (Gottesman, Section 15.3.1,
pp. 286–291, with Theorem 15.1). For every `t ≥ 1` there is a threshold for universal computation
with noisy gates and noisy classical processing and no measurement before the end, when the
qubits are encoded in the concatenated surface code of distance `2 t + 1`. -/
theorem threshold_gateSet_surfaceCode {t : ℕ} (ht : 1 ≤ t) {G : Type} [Finite G] {κ : G → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    0 < stabThreshold (numLogical_surfaceCode (2 * t)) (distGE_surfaceCode t) 2 ∧
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {p : ℝ}, 0 ≤ p →
      p ≤ stabThreshold (numLogical_surfaceCode (2 * t)) (distGE_surfaceCode t) 2 →
      ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (c : List (Σ g, κ g ↪ Q))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate Q)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l → ∀ ν : AdvNoise ((stabKit (numLogical_surfaceCode (2 * t))
            (distGE_surfaceCode t)).toMFKit.tower (distN (wordMF gl).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε :=
  ⟨stabThreshold_pos _ _ _, threshold_gateSet_stabCode _ ht _ U⟩

end StabKit

end HilbertMB

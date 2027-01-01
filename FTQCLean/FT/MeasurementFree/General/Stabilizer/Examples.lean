/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.CanonicalCodes
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Threshold
import FTQCLean.Stabilizer.ProductCodes.HGP

/-!
# Measurement-free fault tolerance with CSS codes and surface codes (Section 15.3.1)

Gottesman, Section 15.3.1. The theorems of
`FTQCLean.FT.MeasurementFree.General.Stabilizer.Threshold` hold for every stabilizer code with a
logical qubit and distance at least `2 t + 1`, `t ≥ 1`. This file states them for two classes of
codes.

* Every CSS code with a logical qubit and distance at least `2 t + 1`, so for `t = 1` every CSS code
  of distance at least `3`, as the 7-qubit code. No transversal gate of the code is assumed: the
  gadgets measure logical operators with verified cat states. The 7-qubit code with its transversal
  gates `CNOT`, `H`, `S` is treated in `FTQCLean.FT.MeasurementFree.Universal.Wires.FinalThreshold`.
* The surface codes with `(2 t + 1) ^ 2 + (2 t) ^ 2` qubits: there is a code for every number `t` of
  faults.

## Main statements

* `threshold_gateSet_css`, `threshold_adaptive_css`: the threshold theorems without measurement for
  CSS codes, for circuits over a finite gate set and for ideal adaptive circuits.
* `stabThreshold_steane_pos`: the threshold rate for the gadgets of the 7-qubit code.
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

section CSS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : CSSCode ι} {t : ℕ}

/-- **The threshold theorem without measurement for every CSS code** (Gottesman, Section 15.3.1, pp.
286–291, with Theorem 15.1). Let `C` be a CSS code with a logical qubit and distance at least
`2 t + 1`, `t ≥ 1`. For every finite set of gates there is a threshold for universal computation
with noisy gates, noisy classical processing and noisy copies of the qubits onto bits at the end,
and no measurement before, the qubits being kept in the code `C` at every level of the
concatenation, one logical qubit in each block, the others in fixed states (`S'`). -/
theorem threshold_gateSet_css (hk : 0 < C.toStabCode.numLogical) (ht : 1 ≤ t)
    (hd : C.toStabCode.DistGE (2 * t + 1)) {G : Type} [Finite G] {κ : G → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ (S' : StabCode ι) (hk' : S'.numLogical = 1) (hd' : S'.DistGE (2 * t + 1)) (Ks : ℝ),
      0 < stabThreshold hk' hd' 2 ∧ 0 ≤ Ks ∧
      ∀ {p : ℝ}, 0 ≤ p → p ≤ stabThreshold hk' hd' 2 →
      ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (c : List (Σ g, κ g ↪ Q))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate Q)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise
            ((stabKit hk' hd').toMFKit.tower (distN (wordMF gl).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε :=
  threshold_gateSet_stabCode_of_pos hk ht hd U

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

-- The decidable equality of the wires is a nested sum over the qubits and the record slots; its
-- instance is larger than the default bound on the size of instances.
set_option synthInstance.maxSize 1024 in
/-- **The threshold theorem without measurement for every CSS code and adaptive ideal circuits**
(Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1 and Theorem 15.1): the statement of
`threshold_gateSet_css` for a circuit `c` that may measure at any time and choose the parameter of a
gate by any function of the earlier outcomes. The threshold does not depend on these functions. -/
theorem threshold_adaptive_css (hk : 0 < C.toStabCode.numLogical) (ht : 1 ≤ t)
    (hd : C.toStabCode.DistGE (2 * t + 1)) (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ (S' : StabCode ι) (hk' : S'.numLogical = 1) (hd' : S'.DistGE (2 * t + 1)) (Kc : ℝ),
      0 < stabThreshold hk' hd' 3 ∧ 0 ≤ Kc ∧
      ∀ {p : ℝ}, 0 ≤ p → p ≤ stabThreshold hk' hd' 3 →
      ∀ {Q R : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A Q R) (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (k l₀ : ℕ),
          (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound Kc 4 c.size (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise ((stabKit hk' hd').toMFKit.tower
              (distN (awMFF (cword c w) cRd).comp k) l).Ws.noisy I,
                (∀ x, ν.rate x ≤ p) → statDist ν.out (aLaw V c) ≤ ε :=
  threshold_adaptive_stabCode_of_pos hk ht hd V

/-- **The 7-qubit code as an instance**: it is a CSS code with one logical qubit and distance `3`,
so `threshold_gateSet_stabCode` and `threshold_adaptive_stabCode` hold for it with `t = 1` and a
positive threshold rate. -/
theorem stabThreshold_steane_pos (m : ℕ) :
    0 < stabThreshold (t := 1) Steane713.numLogical_code Steane713.distGE_code m :=
  stabThreshold_pos _ _ m

end CSS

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

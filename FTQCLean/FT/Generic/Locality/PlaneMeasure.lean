/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Locality.PlaneThreshold
import FTQCLean.FT.Universal.Schedule.ParMeasure

/-!
# The threshold with gates between neighbours for circuits with intermediate measurements

Gottesman, Sections 15.2.2 and 15.2.3 with Theorem 10.4 and Definition 10.1: the ideal circuit
may measure qubits before its end, and the outcomes may decide which gates act later
(`MemTower.FProg.MCircuit`). The fault-tolerant circuit is that of
`StabKit.exists_plane_threshold` for the deferred circuit, on one more qubit for every record
slot (Section 15.3.1): its measurement distribution is the outcome law of the ideal circuit,
final measurement and records (`MemTower.FProg.mLaw_eq_gateSetLaw`).

The threshold is chosen before the gates, so the family of gates may be made for the circuit: a
location whose gate is a function of earlier outcomes is a gate of its own kind that reads the
record slots written before it, a wait location is the identity gate, and a preparation of `|0⟩`
after the start is a measurement followed by the `X` gate controlled by its outcome. So the ideal
circuits of Definition 10.1 with unitary gates and measurements in the standard basis, the
classical computation flawless (item 5), are of this form.

## Main statements

* `StabKit.exists_plane_threshold_meas`: **the threshold theorem with gates between neighbours
  in two dimensions for ideal circuits with intermediate measurements**, for every stabilizer
  code with one logical qubit and distance at least `2 t + 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Theorem 10.4, Sections 15.2.2, 15.2.3 and 15.3.1.
-/

namespace HilbertMB

namespace StabKit

open HilbertStrip Kit KitMeas SteaneKit MemTower FProg MagicRealize

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- **The threshold theorem with gates between neighbours in two dimensions for ideal circuits
with intermediate measurements** (Gottesman, Theorem 10.4 with Definition 10.1 and Sections
15.2.2, 15.2.3, 15.3.1). Let `S` be a stabilizer code with one logical qubit and distance at
least `2 t + 1`, `t ≥ 1`. There is a rate `p₀ > 0` such that for all rates `p < p₀`, every finite
family of gates `V g b` chosen by the contents `b` of record slots, every ideal circuit `c` on a
register `Q` with record slots `R` (gates of the family, measurements of qubits into the slots,
started on `|0…0⟩`, every qubit measured at the end) and every `ε > 0` there are circuits which

* act on one qubit or on two neighbours of the square grid in every location,
* run in time steps with a wait location on every idle qubit, and
* have, under block-local CP noise of rate `p` on all locations, an outcome distribution within
  `ε` of the outcome law of `c`, final measurement and records:

the simulations of a word on `Q ⊕ R`, with enough rounds of distillation, at all high levels of
the concatenation of the code. -/
theorem exists_plane_threshold_meas (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p, 0 ≤ p → p < p₀ → ∀ {Q R : Type} [Fintype Q] [DecidableEq Q]
      [Fintype R] [DecidableEq R] {G : Type} [Finite G] {κ lam : G → Type} [∀ g, Fintype (κ g)]
      [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] [∀ g, Fintype (lam g)]
      [∀ g, DecidableEq (lam g)] (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ)
      (c : MCircuit κ lam Q R) {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate (Q ⊕ R))) (r l₀ : ℕ),
        ∀ l, l₀ ≤ l → (planeProtocol (stabKit hk hd) gl r l).OnGrid ∧
          (planeProtocol (stabKit hk hd) gl r l).InTimeSteps ∧
          ∀ (I : Type) [Fintype I] (ν : AdvNoise (planeProtocol (stabKit hk hd) gl r l).noisy I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (mLaw V c.instrs) ≤ ε := by
  obtain ⟨p₀, hp₀, h⟩ := exists_plane_threshold hk hd ht
  refine ⟨p₀, hp₀, fun p hp0 hp Q R _ _ _ _ G _ κ lam _ _ _ _ _ V c ε hε => ?_⟩
  rw [mLaw_eq_gateSetLaw]
  exact h p hp0 hp (deferU V) (c.instrs.map defer) hε

end StabKit

end HilbertMB

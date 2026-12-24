/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.Tower
import FTQCLean.FT.RoutedCP.Hamiltonian

/-!
# The threshold theorem for Hamiltonian noise on two lines

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 15.5
(Section 15.8.3) for the fault-tolerant circuits of Section 15.2.2 on two lines of qubits with
nearest-neighbour gates: the tower `ltower` over any circuit without injections and with one
noiseless run, its qubits at distinct columns of the bottom line. The noise is given by a
Hamiltonian that couples the computer to one bath (`HamNoise.HamModel`), wait locations and moves
of the qubits included.

## Main statements

* `threshold_hamiltonian_local`: the threshold theorem.
* `lHThreshold_eq`: the value of the threshold rate.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.Hamiltonian`.
-/

namespace HilbertMB

open HilbertStrip SteaneCh Kit MemEC SteaneKit

universe w

namespace MemTower

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The threshold for Hamiltonian noise on two lines**, for the number of coupling terms at a
location times their norm. -/
noncomputable def lHThreshold : ℝ := 1 / rH 147 2754

/-- The threshold on two lines is `1 / 13381698294634030779840384000`,
about `7 · 10⁻²⁹`. -/
theorem lHThreshold_eq : lHThreshold = 1 / 13381698294634030779840384000 := by
  unfold lHThreshold rH rD
  norm_num

/-- **The threshold theorem for Hamiltonian noise on two lines with nearest-neighbour gates**
(Gottesman, Theorem 15.5 with Section 15.2.2). Let the circuit `A` have no injections and one
noiseless run, its qubits at the distinct columns `col`, with lanes of `r₀` ancillas long enough for
its `CNOT`s, and let `m η < lHThreshold`. For every `ε > 0`, from some level on, the fault-tolerant
circuit on two lines, listed in the order of its time steps, is a circuit in time steps without idle
qubits, placed on two lines with nearest-neighbour `CNOT`s, and for every Hamiltonian model of it
with coupling terms of norm at most `η` and at most `m` of them at each location, wait locations
included, and every mixed state of the bath, the outcome distribution is within `ε` of the ideal
one of `A`.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.Hamiltonian`. -/
theorem threshold_hamiltonian_local {A : QSpec Q n Out} (hA : A.NoInj)
    (hP : (circOf (u := False) A (injOK_of_noInj hA)).IsPure) {col : Q → ℕ}
    (hcol : Function.Injective col) {r₀ : ℕ}
    (hr : ∀ j a b, A.kind j = .cx a b → walkDist col a b + 1 ≤ r₀) {η : ℝ} (hη : 0 ≤ η) {m : ℕ}
    (hlt : m * η < lHThreshold) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ l ≥ L₀, ∃ hT : (ltower (lbase A col r₀) l).listed.spec.NoInj,
      Monotone (ltower (lbase A col r₀) l).listed.time ∧
      (ltower (lbase A col r₀) l).listed.spec.IsSched (ltower (lbase A col r₀) l).listed.time ∧
      (ltower (lbase A col r₀) l).listed.spec.IsFull (ltower (lbase A col r₀) l).listed.time ∧
      LSpec.Placed (ltower (lbase A col r₀) l).listed ∧
      SiteSpec.HamClose.{w} (ltower (lbase A col r₀) l).listed hT η m A.circuit.ideal ε :=
  threshold_hamiltonian_tower laneLayout fits_laneLayout hA hP A.isSched_val _ _
    (placed_lbase A col hcol r₀ hr) hη hlt hε

end MemTower

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GridCP.Levels
import FTQCLean.FT.RoutedCP.Hamiltonian

/-!
# The threshold theorem for Hamiltonian noise on a square grid

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 15.5
(Section 15.8.3) for the fault-tolerant circuits of Section 15.2.2, Figures 15.2 and 15.3, on a
square grid of qubits with nearest-neighbour gates: the tower `gtower` over any circuit without
injections and with one noiseless run, its qubits at distinct positions of a square. The noise is
given by a Hamiltonian that couples the computer to one bath (`HamNoise.HamModel`), wait locations
and routed gates included.

## Main statements

* `threshold_hamiltonian_grid`: the threshold theorem.
* `gHThreshold_eq`: the value of the threshold rate.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.Hamiltonian`.
-/

namespace HilbertMB

open HilbertStrip SteaneCh Kit MemEC SteaneKit

universe w

namespace MemTower

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The threshold for Hamiltonian noise on the grid**, for the number of coupling terms at a
location times their norm. -/
noncomputable def gHThreshold : ℝ := 1 / rH 41 916

/-- The threshold on the grid is `1 / 9075294180393285329879040`, about `1 · 10⁻²⁵`. -/
theorem gHThreshold_eq : gHThreshold = 1 / 9075294180393285329879040 := by
  unfold gHThreshold rH rD
  norm_num

/-- **The threshold theorem for Hamiltonian noise on a square grid with nearest-neighbour gates**
(Gottesman, Theorem 15.5 with Section 15.2.2). Let the circuit `A` have no injections and one
noiseless run, its qubits at the distinct positions `pos` of a square of side `s`, and let
`m η < gHThreshold`. For every `ε > 0`, from some level on, the fault-tolerant circuit on the grid,
listed in the order of its time steps, is a circuit in time steps without idle qubits, placed on the
grid with nearest-neighbour `CNOT`s, and for every Hamiltonian model of it with coupling terms of
norm at most `η` and at most `m` of them at each location, wait locations included, and every mixed
state of the bath, the outcome distribution is within `ε` of the ideal one of `A`.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.Hamiltonian`. -/
theorem threshold_hamiltonian_grid {A : QSpec Q n Out} (hA : A.NoInj)
    (hP : (circOf (u := False) A (injOK_of_noInj hA)).IsPure) {pos : Q → ℕ × ℕ}
    (hpos : Function.Injective pos) {s : ℕ} (hs : ∀ q, (pos q).1 < s ∧ (pos q).2 < s) {η : ℝ}
    (hη : 0 ≤ η) {m : ℕ} (hlt : m * η < gHThreshold) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ l ≥ L₀, ∃ hT : (gtower (gbase A pos s) l).listed.spec.NoInj,
      Monotone (gtower (gbase A pos s) l).listed.time ∧
      (gtower (gbase A pos s) l).listed.spec.IsSched (gtower (gbase A pos s) l).listed.time ∧
      (gtower (gbase A pos s) l).listed.spec.IsFull (gtower (gbase A pos s) l).listed.time ∧
      GSpec.Placed (gtower (gbase A pos s) l).listed ∧
      SiteSpec.HamClose.{w} (gtower (gbase A pos s) l).listed hT η m A.circuit.ideal ε :=
  threshold_hamiltonian_tower gridLayout fits_gridLayout hA hP A.isSched_val _ _
    (placed_gbase A hpos hs) hη hlt hε

end MemTower

end HilbertMB

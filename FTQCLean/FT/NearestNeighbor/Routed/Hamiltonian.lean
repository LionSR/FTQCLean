/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.HamiltonianShared
import FTQCLean.FT.NearestNeighbor.Routed.CoherentTower

/-!
# Hamiltonian noise on a circuit with sites

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 15.5
(Section 15.8.3) for the fault-tolerant circuits of Section 15.2.2, whose `CNOT`s act on
neighbouring sites. The noise is given by a Hamiltonian that couples the computer to one bath, with
terms local at the locations (Definition 15.2), the wait locations and the moves of the qubits
included; the model is `HamNoise.HamModel` on the data of the circuit over the alphabet of the
Steane kit.

The threshold theorems are `SteaneKit.threshold_hamiltonian_layout` (`FTQCLean.FT.LocalCP`), for
circuits without injections, and `threshold_hamiltonian_layers_safeSwap` (`FTQCLean.FT.SafeSwap`),
for a universal gate set. `FTQCLean.FT.NearestNeighbor.Routed.HamiltonianExists` gives Hamiltonian
models with the time steps of the circuit.

## Main definitions

* `MemTower.SiteSpec.kitCirc`: the circuit over the alphabet of the Steane kit.
* `MemTower.SiteSpec.HamClose`: the statement that Hamiltonian noise of the strength `η` with at
  most `m` coupling terms at each location gives an outcome distribution within `ε` of `ν`.

## Main statements

* `SiteSpec.HamClose.trans`: the triangle inequality for the ideal law.
* `SteaneKit.hasOneLaw_of_subsingleton_op`: a circuit of unitary gates has one outcome law.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1; Section 15.8.3, Definition 15.2 and Theorem 15.5.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Kit QHam QCoh MemEC CoherentTower NonMarkovianModel

universe w

namespace MemTower

open SteaneKit

variable {S Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- **A circuit as a circuit over the alphabet of the Steane kit**: the same locations on the same
qubits, with the same memory, input and readout. The alphabet has injections of magic states if
`u` holds; for a circuit without injections `u` is `False` and `h` is `injOK_of_noInj`. -/
noncomputable abbrev SiteSpec.kitCirc {u : Prop} (T : SiteSpec S Q Out)
    (h : ∀ j, InjOK u (T.spec.kind j).op) : ACircuit (alphabet u) T.n Q (Q → F2) Out :=
  circOf T.spec h

/-- **Hamiltonian noise changes the outcome distribution by at most `ε`** (Definition 15.2,
Theorem 15.5): for every bath, every Hamiltonian model on the data of the circuit whose terms are
integrable in time, with coupling terms of norm at most `η` and at most `m` of them at each
location, and every mixed state of the bath, the outcome distribution of the evolution from the
input state is within statistical distance `ε` of `ν`. The definition of the model states no
regularity; integrable terms are what the time-ordered evolution needs. -/
def SiteSpec.HamClose [Fintype Out] [DecidableEq Out] {u : Prop} (T : SiteSpec S Q Out)
    (h : ∀ j, InjOK u (T.spec.kind j).op) (η : ℝ) (m : ℕ) (ν : Out → ℝ) (ε : ℝ) : Prop :=
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (b : (T.kitCirc h).Rec) (M : HamNoise.HamModel (HamNoise.kitData (T.kitCirc h) b) H r),
    M.IsRegular → (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η) →
    (∀ i, locCount M.cloc M.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
      statDist (ρ.law fun h₀ => outDistQ (T.kitCirc h).readR
        (M.evolution (tensV (HamNoise.kitInput (T.kitCirc h) b) h₀))) ν ≤ ε

/-- **The triangle inequality for the ideal law** of `SiteSpec.HamClose`. -/
theorem SiteSpec.HamClose.trans [Fintype Out] [DecidableEq Out] {u : Prop} {T : SiteSpec S Q Out}
    {h : ∀ j, InjOK u (T.spec.kind j).op} {η : ℝ} {m : ℕ} {ν ν' : Out → ℝ} {ε ε' : ℝ}
    (hT : SiteSpec.HamClose.{w} T h η m ν ε) (hν : statDist ν ν' ≤ ε') :
    SiteSpec.HamClose.{w} T h η m ν' (ε + ε') :=
  fun H _ _ _ _ b M hs hη hm _ ρ =>
    (statDist_triangle _ ν _).trans (add_le_add (hT H b M hs hη hm ρ) hν)

end MemTower

namespace SteaneKit

open MemTower ACircuit

/-- **A circuit of unitary gates has one outcome law**, its ideal one, for every input state: every
location but the last one has one outcome. -/
theorem hasOneLaw_of_subsingleton_op {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
    [Finite Out] [DecidableEq Out] {u : Prop} {A : QSpec Q n Out}
    (h : ∀ j, InjOK u (A.kind j).op) (hO : ∀ j, Subsingleton (A.kind j).op.O) :
    (circOf A h).HasOneLaw A.circuit.ideal := by
  have hP : (circOf A h).IsPure := isPure_of_subsingleton _ fun j => by
    change Subsingleton (shOf (A.kind j).op (h j)).O
    rw [O_shOf]
    exact hO j
  have := hP.hasOneLaw
  rwa [cm_circOf] at this

end SteaneKit

end HilbertMB

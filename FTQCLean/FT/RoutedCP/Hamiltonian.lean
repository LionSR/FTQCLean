/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.RoutedCP.CoherentTower
import FTQCLean.FT.RoutedCP.Placed

/-!
# The threshold theorem for Hamiltonian noise on a local architecture

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 15.5
(Section 15.8.3) for the fault-tolerant circuits of Section 15.2.2, whose `CNOT`s act on
neighbouring sites. The noise is given by a Hamiltonian that couples the computer to one bath, with
terms local at the locations (Definition 15.2), the wait locations and the moves of the qubits
included; the model is `HamNoise.HamModel` on the data of the circuit over the alphabet of the
Steane kit.

The circuit is a level of a tower (`LevelLayout.tower`), its locations listed in the order of their
time steps (`SiteSpec.listed`), as in the definition of the model. The proof is that of Theorem 15.5
for a kit: the fault-path operators of the model are a coherent family, Lemma 15.7 is applied level
by level (`SteaneKit.cohClose_tower`), and the level `0` has one noiseless run.

## Main definitions

* `MemTower.SiteSpec.kitCirc`: the circuit over the alphabet of the Steane kit.
* `MemTower.SiteSpec.HamClose`: the statement that Hamiltonian noise of the strength `η` with at
  most `m` coupling terms at each location gives an outcome distribution within `ε` of `ν`.

## Main statements

* `SteaneKit.threshold_hamiltonian_tower`: the threshold theorem for a layout of the levels.
* `SteaneKit.isPure_of_subsingleton_op`: circuits of unitary gates have one noiseless run.

The instances are `threshold_hamiltonian_local` (two lines, `FTQCLean.FT.LocalCP.Hamiltonian`) and
`threshold_hamiltonian_grid` (the square grid, `FTQCLean.FT.GridCP.Hamiltonian`).
`FTQCLean.FT.RoutedCP.HamiltonianExists` gives Hamiltonian models with the time steps of the
circuit.

**Scope restriction** (as for `Kit.exists_level_statDist_of_hamModel`): the circuits have no
injection of magic states, and one noiseless run up to a factor, for instance unitary Clifford
gates on any input state followed by the readout; the terms of the model are continuous during each
time step. The threshold rate is not optimized.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1; Sections 15.2.2, 15.2.3; Section 15.8.3, Definition 15.2, Lemma 15.7 and
Theorem 15.5.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Kit QHam QCoh MemEC CoherentTower NonMarkovianModel

universe w

namespace MemTower

open SteaneKit

variable {S Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- **A circuit without injections as a circuit over the alphabet of the Steane kit**: the same
locations on the same qubits, with the same memory, input and readout. -/
noncomputable abbrev SiteSpec.kitCirc (T : SiteSpec S Q Out) (h : T.spec.NoInj) :
    ACircuit (alphabet False) T.n Q (Q → F2) Out :=
  circOf T.spec (injOK_of_noInj h)

/-- **Hamiltonian noise changes the outcome distribution by at most `ε`** (Definition 15.2,
Theorem 15.5): for every bath, every Hamiltonian model on the data of the circuit that is continuous
during each time step, with coupling terms of norm at most `η` and at most `m` of them at each
location, and every mixed state of the bath, the outcome distribution of the evolution from the
input state is within statistical distance `ε` of `ν`. -/
def SiteSpec.HamClose [Fintype Out] [DecidableEq Out] (T : SiteSpec S Q Out) (h : T.spec.NoInj)
    (η : ℝ) (m : ℕ) (ν : Out → ℝ) (ε : ℝ) : Prop :=
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (b : (T.kitCirc h).Rec) (M : HamNoise.HamModel (HamNoise.kitData (T.kitCirc h) b) H r),
    M.IsStepwise → (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η) →
    (∀ i, locCount M.cloc M.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
      statDist (ρ.law fun h₀ => outDistQ (T.kitCirc h).readR
        (M.evolution (tensV (HamNoise.kitInput (T.kitCirc h) b) h₀))) ν ≤ ε

end MemTower

namespace SteaneKit

open MemTower ACircuit

variable {S Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **A circuit of unitary gates has one noiseless run**, for every input state. -/
theorem isPure_of_subsingleton_op {u : Prop} {A : QSpec Q n Out}
    (h : ∀ j, InjOK u (A.kind j).op) (hO : ∀ j, Subsingleton (A.kind j).op.O) :
    (circOf A h).IsPure :=
  isPure_of_subsingleton _ fun j => by
    change Subsingleton (shOf (A.kind j).op (h j)).O
    rw [O_shOf]
    exact hO j

variable [Fintype Out] [DecidableEq Out] {R K G : ℕ}

/-- **The threshold theorem for Hamiltonian noise on a local architecture** (Gottesman,
Theorem 15.5 with Section 15.2.3). Let the layout `E` of the levels fit the adjacency `Adj` of the
sites, let the circuit `A` have no injections and one noiseless run, and let the level `0`, which is
`A` in a valid schedule with its `CNOT`s routed and wait locations added, be placed on the sites.
Let `m η < 1 / rH K G`. For every `ε > 0`, from some level on, the circuit of the level, listed in
the order of its time steps, is a circuit in time steps without idle qubits, every `CNOT` acts on
neighbours, a site holds one qubit in use at a time, and for every Hamiltonian model of the circuit
with coupling terms of norm at most `η` and at most `m` of them at each location, wait locations
included, and every mixed state of the bath, the outcome distribution is within `ε` of the ideal
one of `A`.

**Scope restriction:** as the module docstring. -/
theorem threshold_hamiltonian_tower (E : LevelLayout S R K G) {Adj : S → S → Prop}
    (hE : E.Fits Adj) {A : QSpec Q n Out} (hA : A.NoInj)
    (hP : (circOf (u := False) A (injOK_of_noInj hA)).IsPure) {τ : Fin (n + 2) → ℕ}
    (hS : A.IsSched τ) {R₀ K₀ : ℕ} (rt : Routes Q R₀ K₀) (site : LQ Q R₀ → S)
    (hPl : (A.routed rt τ site).Placed Adj) {η : ℝ} (hη : 0 ≤ η) {m : ℕ}
    (hlt : m * η < 1 / rH K G) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ l ≥ L₀, ∃ hT : (E.tower (A.routed rt τ site) l).listed.spec.NoInj,
      Monotone (E.tower (A.routed rt τ site) l).listed.time ∧
      (E.tower (A.routed rt τ site) l).listed.spec.IsSched
        (E.tower (A.routed rt τ site) l).listed.time ∧
      (E.tower (A.routed rt τ site) l).listed.spec.IsFull
        (E.tower (A.routed rt τ site) l).listed.time ∧
      (E.tower (A.routed rt τ site) l).listed.Placed Adj ∧
      SiteSpec.HamClose.{w} (E.tower (A.routed rt τ site) l).listed hT η m A.circuit.ideal ε := by
  obtain ⟨L₀, hL⟩ := exists_level_cohClose_tower.{w} E hA hP hS rt site
    (mul_nonneg m.cast_nonneg hη) hlt hε
  have hS₀ := QSpec.isSched_routed hS rt site
  have hSl := E.isSched_tower hS₀
  refine ⟨L₀, fun l hl => ⟨SiteSpec.noInj_listed (E.noInj_tower (noInj_routed hA rt τ site) l),
    SiteSpec.monotone_listed _, SiteSpec.isSched_listed (hSl l),
    SiteSpec.isFull_listed (hSl l) (E.isFull_tower hS₀ (QSpec.isFull_routed hS rt site) l),
    SiteSpec.placed_listed (hSl l) (LevelLayout.placed_tower hE hS₀ hPl l), ?_⟩⟩
  exact fun H _ _ _ _ _ _ hM hη hm _ ρ => (hL l hl).statDist_of_hamNoise hM hη hm ρ

end SteaneKit

end HilbertMB

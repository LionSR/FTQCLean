/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.TwirledHamiltonianThreshold
import FTQCLean.FT.Assumptions.TwirledHamiltonianCounterexample

/-!
# Solution: Pauli twirling turns amplitudes of Hamiltonian noise into probabilities

The threshold theorems for coherent or non-Markovian Hamiltonian noise (Aliferis, Gottesman and
Preskill, `arXiv:quant-ph/0504218`, Section 11, eq. (59)) bound the norms of sums of fault-path
operators, `‖∑_{Ω ⊇ S} W_Ω‖ ≤ ∏_{κ ∈ S} ε_κ`: the threshold condition is on an amplitude `ε`,
not on a probability. Ng and Preskill (`arXiv:0810.4953`, Section 2.C) name putting a
"phase-randomization hypothesis on a rigorous footing" an important open problem. The statements
below show that ideal Pauli twirls at the boundaries of the time steps turn such noise, with any
bath and any bath memory, into Pauli faults that are local stochastic with the squared rates
`ε_κ ^ 2`, and that the assumption of ideal twirl gates cannot be dropped.

The model (in `FTQCLean.FT.Assumptions.TwirledHamiltonianDefs`): a computer `ℂ^n` with a Hermitian
error basis `F` (the Pauli operators `σ_v`, `v : V`) and a bath `ℂ^B`; `D` steps, the step `i`
with the error operator `∑_Ω W i Ω` on computer and bath, a sum over the sets `Ω` of locations
`K`; the location `κ` belongs to the step `step κ` and is tested by the Pauli operators `T κ`.
`pathWeight F W ψ σ = ‖A_{D-1, σ_{D-1}} ⋯ A_{0, σ_0} ψ‖²` is the weight of the Pauli fault path
`σ`, where `A_{i, v}` is the bath coefficient of `σ_v` in the error operator of the step `i` and
`ψ` the bath state; `faultSet F T step σ` is the set of locations faulty in `σ`, and
`faultLaw F T step W ψ` its law. That the twirled run is the mixture of the Pauli fault paths with
these weights is proved for one step in the library (`TwirledHamiltonian.sum_twirl_sandwich`) and
for the whole run on paper only (`docs/new-results/twirled-hamiltonian.tex`).

**`IsLocalExpansion` is a hypothesis**, as in the library: the fault-path operator `W i Ω` acts
trivially at the locations of the step `i` outside `Ω` (Gottesman, *Surviving as a Quantum
Computer in a Classical World*, Lemma 15.6). It is not derived here from a Hamiltonian.
`IsLocallyBounded` is in `FTQCLean.FT.Noise.Amplitude`, `IsLocalStochastic` in
`FTQCLean.FT.Noise.LocalStochastic`. The Steane tower `STower.towerS` and its threshold
`CSSTower.towerThreshold = 1 / 327645` come from `FTQCLean.FT.Tower.PhaseThreshold`, which also
holds the proof of the threshold theorem of the tower (Gottesman, Theorem 14.7); `Amplitude` also
holds two lemmas on locally bounded weights. The counterexample uses only the definitions of
`FTQCLean.FT.Assumptions.TwirledHamiltonianCounterexampleDefs` and Mathlib.

Each statement is copied from `Challenge.lean` and proved by the theorem of the library.
-/

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

namespace FTQCComparator

open TwirledHamiltonian

open scoped Classical in
/-- **Twirled amplitudes become probabilities.** Let every step `i` have a fault-path expansion
`∑_Ω W i Ω` that is local (`IsLocalExpansion`, a hypothesis) and locally bounded with the
amplitudes `ε` (Aliferis, Gottesman, Preskill, quant-ph/0504218, Section 11, eq. (59)). With
ideal Pauli twirls between the steps, the Pauli fault paths that make every location of `S`
faulty have total weight at most `∏_{κ ∈ S} ε_κ ^ 2 ‖ψ‖²`, for every bath state `ψ` and every
bath dynamics: `P(S ⊆ faults) ≤ ∏ ε²`. -/
theorem twirled_sum_pathWeight_le {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n]
    [DecidableEq n] [Fintype B] [DecidableEq B] (F : HermitianErrorBasis V n) {K : Type}
    [Fintype K] [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    (W : Fin D → Finset K → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ) [Nonempty n]
    (hloc : IsLocalExpansion F T step W) {ε : K → ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) ε) (S : Finset K) :
    ∑ σ with S ⊆ faultSet F T step σ, pathWeight F W ψ σ ≤ (∏ κ ∈ S, ε κ ^ 2) * sumSq ψ :=
  TwirledHamiltonian.sum_pathWeight_le F T step W ψ hloc hε S

/-- **The fault sets of the twirled run are local stochastic with the squared rates.** For
unitary steps whose fault-path expansions are local (`IsLocalExpansion`, a hypothesis) and
locally bounded with the amplitudes `ε`, and a unit bath state `ψ`, the law of the fault set of
the twirled run is a probability distribution with `P(S ⊆ faults) ≤ ∏_{κ ∈ S} ε_κ ^ 2`
(`IsLocalStochastic`, Gottesman, Definition 14.1). This answers, for ideal twirls, the
phase-randomization question of Ng and Preskill, arXiv:0810.4953, Section 2.C. -/
theorem twirled_isLocalStochastic_faultLaw {V n B : Type} [Fintype V] [DecidableEq V]
    [Fintype n] [DecidableEq n] [Fintype B] [DecidableEq B] (F : HermitianErrorBasis V n)
    {K : Type} [Fintype K] [DecidableEq K] (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    (W : Fin D → Finset K → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ) [Nonempty n]
    (hloc : IsLocalExpansion F T step W) {ε : K → ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) ε)
    (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1) (hψ : sumSq ψ = 1) :
    IsLocalStochastic (faultLaw F T step W ψ) fun κ => ε κ ^ 2 :=
  TwirledHamiltonian.isLocalStochastic_faultLaw F T step W ψ hloc hε hU hψ

/-- **The Steane Clifford tower under twirled Hamiltonian noise of amplitude `η ≤ 1 / 573`.** Let
`C` be a Clifford circuit whose Hadamard and phase gates act on prepared qubits and `l` a level.
Run the level-`l` circuit `STower.towerS C l` with a joint system–bath evolution in `D` unitary
steps whose fault-path expansions are local (`IsLocalExpansion`, a hypothesis) with amplitudes
`|ε_κ| ≤ η ≤ 1 / 573`, a unit bath state and ideal Pauli twirls; attach to each Pauli path `σ` a
Pauli fault `fault σ` of the circuit confined to the fault set of `σ`. Then the mixture of the
Born-rule outcome distributions of the faulty circuits, weighted by the path weights, is within
`|C.L| · p_th · (η² / p_th) ^ (2 ^ l)` of the ideal outcome distribution, `p_th = 1 / 327645`.
The coherent threshold of Aliferis, Gottesman and Preskill (quant-ph/0504218, Section 11) is a
condition on the amplitude; here the amplitude enters squared. -/
theorem twirled_steane_statDist_le_of_amp {V n B : Type} [Fintype V] [DecidableEq V]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype B] [DecidableEq B]
    (F : HermitianErrorBasis V n) {Out : Type} [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (hC : HTower.PrepFirstH C.gates ∅ C.prog) (l : ℕ)
    (T : (STower.towerS C l).L → Finset V) {D : ℕ} (step : (STower.towerS C l).L → Fin D)
    (W : Fin D → Finset (STower.towerS C l).L → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (STower.towerS C l).L → CSSTower.Fault)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hloc : IsLocalExpansion F T step W) {ε : (STower.towerS C l).L → ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) ε) (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1)
    (hψ : sumSq ψ = 1) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 573) (hεη : ∀ κ, |ε κ| ≤ η) :
    statDist (fun x => ∑ σ, pathWeight F W ψ σ * (STower.towerS C l).bornLaw (fault σ) x)
        (C.bornLaw 0) ≤
      Fintype.card C.L *
        (CSSTower.towerThreshold * (η ^ 2 / CSSTower.towerThreshold) ^ (2 ^ l)) :=
  TwirledHamiltonian.steane_statDist_le_of_amp F C hC l T step W ψ fault hfault hloc hε hU hψ hη0 hη
    hεη

/-- **Pauli-dependent noise on the twirl gates undoes the twirl.** On one qubit let each step have
the coherent error `R(θ) = exp(-i θ X)`, let the twirl draw `σ_u ∈ {1, X, Y, Z}`, and let the
closing twirl gate be `R((1 - s_u) θ) σ_u`, an error of size at most `2 |θ|` depending on `u`
(`s_u = ±1` is the sign of `σ_u` against `X`). Whatever Pauli operators `u_0, …, u_{N-1}` the
twirl draws, the qubit prepared in `|0⟩` is flipped with probability `sin² (N θ)`, which is `1`
for `N θ = π / 2`. So the hypothesis of ideal twirl gates in the statements above cannot be
dropped: this is the boundary of the answer to the phase-randomization question of Ng and
Preskill, arXiv:0810.4953, Section 2.C. -/
theorem twirl_gate_counterexample_flip_prob (θ : ℝ) (N : ℕ) (u : Fin N → Fin 4) :
    Complex.normSq ((List.ofFn fun k =>
      Counterexample.rotX ((1 - Counterexample.sgn (u k)) * θ) * Counterexample.pauli (u k) *
        Counterexample.rotX θ * Counterexample.pauli (u k)).prod 1 0) =
      Real.sin (N * θ) ^ 2 :=
  TwirledHamiltonian.Counterexample.flip_prob θ N u

end FTQCComparator

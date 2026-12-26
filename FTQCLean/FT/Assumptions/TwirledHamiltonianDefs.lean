/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Twirling

/-!
# Definitions of the twirled Hamiltonian noise model

The definitions that the statements of `TwirledHamiltonian.sum_pathWeight_le` and
`TwirledHamiltonian.isLocalStochastic_faultLaw` use, kept apart from the proofs in
`FTQCLean.FT.Assumptions.TwirledHamiltonian` so that a reader can check the statements in
`comparator/FTQCComparator/TwirledHamiltonian/Challenge.lean` against this file alone.

The computer is `ℂ^n` with a Hermitian error basis `σ_v`, `v : V` (`HermitianErrorBasis`, for
instance the Pauli operators), the bath `ℂ^B`; operators on both are matrices indexed by `n × B`.
A step of the circuit has an error operator `E = ∑_Ω W_Ω`, a sum of fault-path operators over the
sets `Ω` of locations. After ideal Pauli twirls at the boundaries of the steps, the run is (on
paper) a mixture of Pauli fault paths `σ` with the weights `pathWeight`.

## Main definitions

* `TwirledHamiltonian.sumSq`: the squared Euclidean norm of a vector.
* `TwirledHamiltonian.block`, `TwirledHamiltonian.bathCoeff`: the bath coefficients `A_v` of a
  joint operator `E = ∑_v σ_v ⊗ A_v`.
* `TwirledHamiltonian.Nontriv`: a location is faulty in a Pauli fault.
* `TwirledHamiltonian.ActsTriviallyAt`: a fault-path operator acts trivially at a location.
* `TwirledHamiltonian.pathVec`, `TwirledHamiltonian.pathWeight`: the bath vector and the weight of
  a Pauli fault path.
* `TwirledHamiltonian.faultSet`, `TwirledHamiltonian.faultLaw`: the fault set of a path and its
  law.
* `TwirledHamiltonian.IsLocalExpansion`: the fault-path expansions are local (a hypothesis of the
  theorems, not derived from a Hamiltonian).

Source: P. Aliferis, D. Gottesman, J. Preskill, `arXiv:quant-ph/0504218`, Section 11; H. K. Ng,
J. Preskill, `arXiv:0810.4953`, Section 2.C; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (2026 draft), Lemmas 15.6 and 15.7.
-/

open Matrix Finset
open scoped Kronecker

namespace TwirledHamiltonian

section SumSq

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The squared Euclidean norm `∑_i |f i|²` of a vector. -/
noncomputable def sumSq (f : ι → ℂ) : ℝ := ∑ i, ‖f i‖ ^ 2

end SumSq

section BathCoeff

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype B]
  [DecidableEq B] (F : HermitianErrorBasis V n)

/-- The block `⟨b| E |b'⟩` of a joint operator on computer and bath: an operator on the
computer. -/
def block (E : Matrix (n × B) (n × B) ℂ) (b b' : B) : Matrix n n ℂ :=
  fun x y => E (x, b) (y, b')

/-- **The bath coefficient** `A_v` of a joint operator `E = ∑_v σ_v ⊗ A_v`: the bath operator
with entries `tr(σ_v ⟨b| E |b'⟩) / |n|`. -/
noncomputable def bathCoeff (E : Matrix (n × B) (n × B) ℂ) (v : V) : Matrix B B ℂ :=
  fun b b' => F.coeff (block E b b') v

end BathCoeff

section Step

open scoped Classical in
/-- The location `κ`, tested by the operators `T κ`, is **faulty** in the Pauli fault `σ_v`: some
test operator does not commute with `σ_v`. For a location acting on the qubits `Q`, with `T κ`
the Pauli operators supported on `Q`, this says that `σ_v` is not the identity on `Q`. -/
def Nontriv {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
    (F : HermitianErrorBasis V n) {K : Type} (T : K → Finset V) (κ : K) (v : V) : Prop :=
  ∃ u ∈ T κ, F.sign u v ≠ 1

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype B]
  [DecidableEq B] (F : HermitianErrorBasis V n) {K : Type} [Fintype K] [DecidableEq K]
  (T : K → Finset V)

/-- The fault-path operator `W Ω` **acts trivially at the location `κ`**: it commutes with the
test operators of `κ` (tensored with the identity of the bath). -/
def ActsTriviallyAt (W : Matrix (n × B) (n × B) ℂ) (κ : K) : Prop :=
  ∀ u ∈ T κ, (F.op u ⊗ₖ (1 : Matrix B B ℂ)) * W = W * (F.op u ⊗ₖ (1 : Matrix B B ℂ))

end Step

section Path

variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

/-- The bath vector after the Pauli fault path `σ`: `A_{D-1, σ_{D-1}} ⋯ A_{0, σ_0} ψ`, the step
`0` acting first. -/
noncomputable def pathVec : (D : ℕ) → (Fin D → V → Matrix B B ℂ) → (Fin D → V) → (B → ℂ) →
    B → ℂ
  | 0, _, _, ψ => ψ
  | D + 1, A, σ, ψ => pathVec D (fun i => A i.succ) (fun i => σ i.succ) (A 0 (σ 0) *ᵥ ψ)

end Path

section Run

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype B]
  [DecidableEq B] (F : HermitianErrorBasis V n) {K : Type} [Fintype K] [DecidableEq K]
  (T : K → Finset V) {D : ℕ} (step : K → Fin D)
  (W : Fin D → Finset K → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ)

/-- **The weight of the Pauli fault path `σ` in the twirled run**:
`‖A_{D-1, σ_{D-1}} ⋯ A_{0, σ_0} ψ‖²`, with `A_{i, v}` the bath coefficients of the error operator
`E_i = ∑_Ω W i Ω` of the step `i` and `ψ` the initial bath state. By `sum_twirl_sandwich` (in
`FTQCLean.FT.Assumptions.TwirledHamiltonian`), applied at every step with independent twirls, the
twirled run is the mixture of the circuits with the Pauli faults `σ_i` inserted, with these
weights. -/
noncomputable def pathWeight (σ : Fin D → V) : ℝ :=
  sumSq (pathVec D (fun i v => bathCoeff F (∑ Ω, W i Ω) v) σ ψ)

open scoped Classical in
/-- The fault set of the path `σ`: the locations faulty at their step. -/
noncomputable def faultSet (σ : Fin D → V) : Finset K :=
  univ.filter fun κ => Nontriv F T κ (σ (step κ))

/-- The fault-path expansions are **local** (Gottesman, Lemma 15.6: "`W_Ω` performs the correct
ideal operation at locations `L ∉ Ω`", here in the frame of the ideal step): the operator of a
fault path of the step of `κ` acts trivially at `κ` if `κ` is not in the path. -/
def IsLocalExpansion : Prop :=
  ∀ κ Ω, κ ∉ Ω → ActsTriviallyAt F T (W (step κ) Ω) κ

/-- The law of the fault set of the twirled run. -/
noncomputable def faultLaw (Φ : Finset K) : ℝ :=
  ∑ σ with faultSet F T step σ = Φ, pathWeight F W ψ σ

end Run

end TwirledHamiltonian

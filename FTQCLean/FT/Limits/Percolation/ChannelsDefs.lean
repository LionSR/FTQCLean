/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.NoiseThreshold.UpperBounds

/-!
# Definitions of Pauli channels, measure-and-prepare channels and entanglement fidelity

The qubit-channel definitions that the statements of `PercolationUpperBound.pauliChannel_eq`,
`PercolationUpperBound.dephasing_eq` and
`PercolationUpperBound.MultiGraph.re_entFid_le_of_coupling` use, kept apart from the proofs in
`FTQCLean.FT.Limits.Percolation.Channels` so that a reader can check the statements in
`comparator/FTQCComparator/PercolationUpperBound/Challenge.lean` against this file. The qubit
matrices `M2`, the Pauli matrices `pauli` (`pauli 0 = I`, then `X`, `Y`, `Z`) and `IsState` are
those of `UpperBounds.TwoQubit` in `FTQCLean.FT.Limits.NoiseThreshold.UpperBounds`.

The channels are plain functions `M2 → M2`, linear in the weights, so that the decompositions
below hold for all real weights. The library has the same channels as Kraus families on the basis
`ZMod 2` (`pauliChannel`, `dephasingChannel` in `FTQCLean.Quantum.Channel.Noise`), which need
nonnegative weights, and the entanglement fidelity of a linear map (`Capacity.entFidelity` in
`FTQCLean.Quantum.Channel.Capacity`); `(entFid E).re` is `Capacity.entFidelity E` for a
linear qubit map `E`.

## Main definitions

* `PercolationUpperBound.pauliChannel`, `dephaseAxis`, `dephasing`.
* `PercolationUpperBound.nonId`, `ebPart`: the entanglement-breaking part of a Pauli channel.
* `PercolationUpperBound.IsMeasurePrepare`, `entFid`.
-/

open Matrix Finset
open scoped ComplexOrder

namespace PercolationUpperBound

open UpperBounds.TwoQubit

/-- The Pauli channel with probabilities `p a` of the Pauli matrices `σ_a` (`σ_0 = I`). -/
noncomputable def pauliChannel (p : Fin 4 → ℝ) (ρ : M2) : M2 :=
  ∑ a, (p a : ℂ) • (pauli a * ρ * pauli a)

/-- Complete dephasing along the Pauli axis `a`: `Δₐ ρ = (ρ + σₐ ρ σₐ) / 2`. -/
noncomputable def dephaseAxis (a : Fin 4) (ρ : M2) : M2 := (1 / 2 : ℂ) • (ρ + pauli a * ρ * pauli a)

/-- A qubit channel is *measure-and-prepare* (entanglement breaking): it measures a POVM
`F` and prepares the state `σ j` on outcome `j`. -/
def IsMeasurePrepare (E : M2 → M2) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (F σ : κ → M2), (∀ j, (F j).PosSemidef) ∧ ∑ j, F j = 1 ∧
    (∀ j, IsState (σ j)) ∧ ∀ ρ, E ρ = ∑ j, (F j * ρ).trace • σ j

/-- The non-identity Pauli indices `1, 2, 3`. -/
def nonId : Finset (Fin 4) := univ.erase 0

/-- The entanglement-breaking part `∑_{a ≠ 0} cₐ Δₐ` of a Pauli channel. -/
noncomputable def ebPart (c : Fin 4 → ℝ) (ρ : M2) : M2 := ∑ a ∈ nonId, (c a : ℂ) • dephaseAxis a ρ

/-- The dephasing channel `(1 - p) ρ + p Z ρ Z`. -/
noncomputable def dephasing (p : ℝ) (ρ : M2) : M2 :=
  ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • (pauli 3 * ρ * pauli 3)

/-- The entanglement fidelity `⟨Φ| (id ⊗ E)(Φ) |Φ⟩` of a qubit map with the maximally
entangled state `Φ`: `(1 / 4) ∑_{i j} ⟨i| E(|i⟩⟨j|) |j⟩`. -/
noncomputable def entFid (E : M2 → M2) : ℂ := (1 / 4 : ℂ) * ∑ i, ∑ j, E (single i j 1) i j

end PercolationUpperBound

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157Bath
import FTQCLean.FT.Hamiltonian.UniformDecoder.Gadget
/-!
# Lemma 15.7: one decoder for all `Ω`

In the proof of Gottesman's Lemma 15.7 the operators of the simulated circuit are
`W' Ω = 𝒟 ∘ ∑ Φ ↦ Ω, W Φ` (eq. (15.67)) with one decoder `𝒟`, the ideal \*-decoder, for all sets
`Ω` of locations: the three conclusions of the lemma, the ideal operation outside `Ω`
(eq. (15.63)), the distribution of the decoded outcomes (eq. (15.62)) and the bound of the sums
over the supersets (eqs. (15.64) and (15.65)), concern one family `W'`, and the last two follow
from the corresponding facts of the simulation only because `𝒟` is one isometry.
`FTQCLean.FT.Hamiltonian.Coherent.Coherent157Bath` chooses the decoder after `Ω`.

This file derives the existence of a decoder that serves all `Ω` (`QHam.IsUniformDecoder`,
defined in `FTQCLean.FT.Hamiltonian.UniformDecoder.Star`) from the \*-decoder data of the gadgets
for one level of the Steane simulation with its waiting steps (`QHam.exists_uniformDecoder`).
Lemma 15.7 for one family `W'` follows for every noise with a fault-path expansion
(`QHam.exists_uniformReduction`) and for the noise of Definition 15.2
(`HamNoise.HamModel.exists_uniformReduction`), in
`FTQCLean.FT.Hamiltonian.Model.NoiseModelLevelReduction`. The junk space is existentially
quantified: the junk of the book's decoder consists of the syndrome registers of the \*-decoder and
of the registers of the simulation that are not decoded.

## Main definitions

* `QHam.IsUniformDecoder`: a record decoder sending, for every `Ω`, the fault runs of the
  simulation with bad locations in `Ω` into the fault runs of `E` on `Ω` with junk.

## Main statements

* `QHam.exists_uniformDecoder`: the existence of a uniform decoder.
* `QHam.IsUniformDecoder.liftH_mem_slicesH`: the uniform decoder on states with a bath.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.59)-(15.67); Section 14.4.2 (the \*-decoder).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 15.7, the ideal operation outside `Ω`, with one decoder** (eq. (15.67)): one level
of the Steane simulation with its waiting steps has a decoder for all sets of locations, the
decoder of its \*-decoder data.

**Local fix (waits on unprepared qubits):** every location of `E`, waits included, acts on a
qubit already prepared (`hW`), as in the book, where a qubit enters the circuit at its
preparation; a wait on an unprepared qubit, which `CSSTower.fixC` turns into a preparation in
the basis of the wait, is excluded. -/
theorem exists_uniformDecoder (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsUniformDecoder E σ J Dec :=
  (exists_starShiftB E σ hW hσ).elim fun S _ =>
    S.exists_uniformDecoder (QLocal.prepFirstH_of_prepFirstS hW)

section Lift

variable {X Y : Type} [Fintype X] [DecidableEq X]

omit [CompleteSpace H] in
/-- The lift of a linear map to states with a bath commutes with finite sums. -/
theorem liftH_sum {ι : Type*} (D : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (s : Finset ι)
    (v : ι → StateSp X H) : liftH D (∑ i ∈ s, v i) = ∑ i ∈ s, liftH D (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, liftH_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, liftH_add, ih]

end Lift

variable {E : STower.Circuit Out} {σ : E.L → ℕ} {J : Type} [Fintype J]
  {Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)}

omit [CompleteSpace H] in
/-- **A uniform decoder on states with a bath** (Lemma 15.7, eq. (15.63)): its lift sends, for
every fault path `Φ` of the simulation, the fault runs on `Φ` with a bath into the fault runs of
`E` on the bad locations of `Φ` with junk and bath. -/
theorem IsUniformDecoder.liftH_mem_slicesH (hDec : IsUniformDecoder E σ J Dec)
    {Ω : Finset E.L} {Φ : Finset (ftW E σ).L} (hΦ : badW E σ Φ ⊆ Ω) {v : StateSp _ H}
    (hv : v ∈ runSpanP (H := H) (ftW E σ) Φ (ftW E σ).prog) :
    liftH Dec v ∈ slicesH (H := H) J (runSpanC E Ω) := by
  refine QHam.liftH_mem_slicesH (hDec.2 Ω) (Submodule.span_mono ?_ hv)
  rintro _ ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩
  exact ⟨_, runSpanC_le_badRuns E σ hΦ (Submodule.subset_span ⟨M, hM, rfl⟩), h, rfl⟩

end QHam

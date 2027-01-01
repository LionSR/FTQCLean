/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157Bath
import FTQCLean.FT.Hamiltonian.UniformDecoder.Algebra
/-!
# Lemma 15.7: the \*-decoder of one level as decoded values and logical shifts

In the proof of Gottesman's Lemma 15.7 the decoder `𝒟` of eq. (15.67) is the ideal \*-decoder of
Section 14.4.2, one fixed operation for all sets `Ω` of locations. This file gives its data for
one level of the Steane simulation with its waiting steps (`QHam.StarShift`): the decoded
configuration of every configuration of the simulation, the logical shifts, and the statement
that the fault runs of the simulation with bad locations in `Ω` are fixed by the logical image
of every spacetime stabilizer of `E` avoiding `Ω`. It defines the decoders that serve all `Ω`
(`QHam.IsUniformDecoder`) and derives one from the data (`QHam.StarShift.exists_uniformDecoder`).

## Main definitions

* `QHam.IsUniformDecoder`: a record decoder sending, for every `Ω`, the fault runs of the
  simulation with bad locations in `Ω` into the fault runs of `E` on `Ω` with junk.
* `QHam.StarShift`: the decoded configurations and the logical shifts of the \*-decoder.

## Main statements

* `QHam.StarShift.exists_uniformDecoder`: the \*-decoder data give a uniform decoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.59)-(15.67); Section 14.4.2 (the \*-decoder).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **A decoder for all sets of locations** (Lemma 15.7, eq. (15.67), the decoder `𝒟`): a record
decoder from the amplitude vectors of the simulation `QHam.ftW E σ` to the amplitude vectors of
`E` with junk `J` that sends, for every set `Ω` of locations of `E`, every fault run of the
simulation with bad locations in `Ω` to a vector all of whose slices are combinations of fault
runs of `E` on `Ω`. -/
def IsUniformDecoder (E : STower.Circuit Out) (σ : E.L → ℕ) (J : Type) [Fintype J]
    (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)) : Prop :=
  IsRecDecoder (decR E σ) (fun q : Cfg E.L E.Q => regRec E.prog q.1) Dec ∧
    ∀ Ω : Finset E.L, ∀ ξ ∈ badRuns E σ Ω, Dec ξ ∈ slices J (runSpanC E Ω)

/-- **The \*-decoder of one level in Heisenberg form** (Section 14.4.2; Lemma 15.7, eq. (15.67)):
the decoded configuration `dC p` of `E` of every configuration `p` of the simulation, with
values in a subgroup `T` of the configurations of `E`, and the logical shifts `sh t`, a
representation of `T` by isometries of the amplitude vectors of the simulation moving the
decoded configuration by `t`, such that

* the decoded configuration carries the decoded record of the simulation;
* the shift of every spacetime stabilizer of `E` lies in `T`;
* every fault run of the simulation whose bad locations lie in `Ω` is fixed by the logical
  image `ξ ↦ ω(dC ·) · sh t ξ` of every spacetime stabilizer `ξ ↦ ω(·) · ξ(· + t)` of `E`
  avoiding `Ω`. -/
structure StarShift (E : STower.Circuit Out) (σ : E.L → ℕ) where
  /-- The subgroup of the decoded configurations. -/
  T : AddSubgroup (Cfg E.L E.Q)
  /-- The decoded configuration. -/
  dC : Cfg (ftW E σ).L (ftW E σ).Q → Cfg E.L E.Q
  /-- The logical shifts. -/
  sh : Cfg E.L E.Q →
    (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
  dC_mem : ∀ p, dC p ∈ T
  sh_add : ∀ t ∈ T, ∀ t' ∈ T, sh (t + t') = sh t ∘ₗ sh t'
  sh_inner : ∀ t ∈ T, ∀ ξ ξ' : Cfg (ftW E σ).L (ftW E σ).Q → ℂ,
    ∑ p, star (sh t ξ p) * sh t ξ' p = ∑ p, star (ξ p) * ξ' p
  sh_fibre : ∀ t ∈ T, ∀ p p', sh t (Pi.single p 1) p' ≠ 0 → dC p' + t = dC p
  /-- The decoded configuration carries the decoded record. -/
  rec_dC : ∀ p, regRec E.prog (dC p).1 = decR E σ p
  /-- The shifts of the spacetime stabilizers are decoded shifts. -/
  stab_mem : ∀ (Ω : Finset E.L) (V : PFrame E.L E.Q), Stab E Ω V → (V.flip, V.pauli.x) ∈ T
  /-- The fault runs with bad locations in `Ω` are fixed by the logical stabilizers avoiding
  `Ω` (Lemma 15.7, eq. (15.63), in Heisenberg form). -/
  fix : ∀ (Ω : Finset E.L) (V : PFrame E.L E.Q), Stab E Ω V →
    ∀ Φ : Finset (ftW E σ).L, badW E σ Φ ⊆ Ω → ∀ M ∈ Frames (ftW E σ) Φ,
      (fun p => V.mono (dC p) * sh (V.flip, V.pauli.x) (runC (ftW E σ).prog M) p) =
        runC (ftW E σ).prog M

/-- **The \*-decoder data give a decoder for all sets of locations** (Lemma 15.7, eq. (15.67)):
the junk is the space of the configurations of the simulation. -/
theorem StarShift.exists_uniformDecoder {E : STower.Circuit Out} {σ : E.L → ℕ}
    (S : StarShift E σ) (hE : PrepFirstH E.gates ∅ E.prog) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsUniformDecoder E σ J Dec := by
  obtain ⟨Dec, hin, hsup, hsh, hmul⟩ :=
    exists_shiftDecoder S.T S.dC S.sh S.dC_mem S.sh_add S.sh_inner S.sh_fibre
  refine ⟨Cfg (ftW E σ).L (ftW E σ).Q, inferInstance, Dec, ⟨hin, fun p q h => ?_⟩,
    fun Ω ξ hξ => ?_⟩
  · rw [hsup p q h]
    exact S.rec_dC p
  · rw [badRuns_eq_span] at hξ
    refine (Submodule.span_le (p := (slices _ (runSpanC E Ω)).comap Dec)).mpr ?_ hξ
    rintro _ ⟨Φ, hΦ, M, hM, rfl⟩
    refine slices_mono _ (stabFix_le_runSpanC E hE Ω) fun j => mem_stabFix.mpr fun V hV => ?_
    rw [PFrame.act_eq_mono]
    funext y
    have e := congrArg (fun η => Dec η (y, j)) (S.fix Ω V hV Φ hΦ M hM)
    simp only [hmul (fun y => V.mono y)] at e
    rw [hsh _ (S.stab_mem Ω V hV)] at e
    exact e

end QHam

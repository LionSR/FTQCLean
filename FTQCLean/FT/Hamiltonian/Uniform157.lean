/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent157Bath
import FTQCLean.FT.Hamiltonian.Uniform157Gadget
/-!
# Lemma 15.7: one decoder for all `Ω`

In the proof of Gottesman's Lemma 15.7 the operators of the simulated circuit are
`W' Ω = 𝒟 ∘ ∑ Φ ↦ Ω, W Φ` (eq. (15.67)) with one decoder `𝒟`, the ideal \*-decoder, for all sets
`Ω` of locations: the three conclusions of the lemma, the ideal operation outside `Ω`
(eq. (15.63)), the distribution of the decoded outcomes (eq. (15.62)) and the bound of the sums
over the supersets (eqs. (15.64) and (15.65)), concern one family `W'`, and the last two follow
from the corresponding facts of the simulation only because `𝒟` is one isometry.
`FTQCLean.FT.Hamiltonian.Coherent157Bath` chooses the decoder after `Ω`.

This file derives the existence of a decoder that serves all `Ω` (`QHam.IsUniformDecoder`,
defined in `FTQCLean.FT.Hamiltonian.Uniform157Star`) from the \*-decoder data of the gadgets
for one level of the Steane simulation with its waiting steps (`QHam.exists_uniformDecoder`),
and derives from it Lemma 15.7 for one family `W'` (`QHam.HamModel.uniformReduction`). The junk
space is existentially quantified: the junk of the book's decoder consists of the syndrome
registers of the \*-decoder and of the registers of the simulation that are not decoded.

## Main definitions

* `QHam.IsUniformDecoder`: a record decoder sending, for every `Ω`, the fault runs of the
  simulation with bad locations in `Ω` into the fault runs of `E` on `Ω` with junk.

## Main statements

* `QHam.exists_uniformDecoder`: the existence of a uniform decoder.
* `QHam.IsUniformDecoder.liftH_mem_slicesH`: the uniform decoder on states with a bath.
* `QHam.HamModel.uniformReduction`: Lemma 15.7 for one level of a Hamiltonian model, with one
  family `W'`.
* `QHam.HamModel.exists_uniformReduction`: the same with the decoder of
  `QHam.exists_uniformDecoder`, one decoder for all Hamiltonian models.

**Scope restriction (regularity and bath):** `QHam.HamModel.uniformReduction` and
`QHam.HamModel.exists_uniformReduction` are stated for the models `QHam.HamModel`, whose terms are
continuous during each time step and whose Hamiltonian of the bath is a bounded operator;
Definition 15.2 assumes neither. The decoder `QHam.exists_uniformDecoder` does not depend on the
model.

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
    (hv : v ∈ runSpan (H := H) (ftW E σ) Φ (ftW E σ).prog) :
    liftH Dec v ∈ slicesH (H := H) J (runSpanC E Ω) := by
  refine QHam.liftH_mem_slicesH (hDec.2 Ω) (Submodule.span_mono ?_ hv)
  rintro _ ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩
  exact ⟨_, runSpanC_le_badRuns E σ hΦ (Submodule.subset_span ⟨M, hM, rfl⟩), h, rfl⟩

/-- **Lemma 15.7 for one level of a Hamiltonian model, with one family `W'`** (Gottesman,
p. 312, eqs. (15.59)-(15.67), with the corrected rate of `QHam.HamModel.levelReduction`). Let
`Dec` be a decoder for all sets of locations and `W' Ω` the decoded sum of the fault-path
operators of the simulation whose bad extended rectangles are those of `Ω`, applied to the
initial state. Then

* `W' Ω` is a combination of fault runs of `E` on `Ω` with junk and bath (the ideal operation
  outside `Ω`, eq. (15.63));
* the `W' Ω` sum to the decoded evolution of the simulation, a state of the norm of the
  evolution whose records have the distribution of the decoded records of the simulation
  (eq. (15.62));
* `‖∑ Ξ ⊇ Ω, W' Ξ‖ ≤ p' ^ |Ω|` with `p' = QHam.levelRateW p` (eqs. (15.64)-(15.66)). -/
theorem HamModel.uniformReduction (hDec : IsUniformDecoder E σ J Dec) (hσ : IsSched E.prog σ)
    (hfull : IsFull E.prog σ) {r : ℕ} (M : HamModel (ftW E σ) H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) (hsmall : cohW * (m * η) ≤ 1) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    (∀ Ω, liftH Dec (levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω) ∈
        slicesH (H := H) J (runSpanC E Ω)) ∧
      (∑ Ω, liftH Dec (levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω) =
        liftH Dec (M.evolution (initVec _ _ h₀))) ∧
      ‖liftH Dec (M.evolution (initVec _ _ h₀))‖ = ‖M.evolution (initVec _ _ h₀)‖ ∧
      (∀ o, outDistQ (fun q : Cfg E.L E.Q × J => regRec E.prog q.1.1)
          (liftH Dec (M.evolution (initVec _ _ h₀))) o =
        outDistQ (decR E σ) (M.evolution (initVec _ _ h₀)) o) ∧
      IsLocallyBounded (fun Ω => liftH Dec (levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω))
        (fun _ => levelRateW (m * η)) := by
  obtain ⟨hsum, -, hbd, -⟩ := M.levelReduction E σ hσ hfull hη hm hsmall h₀ hn₀
  refine ⟨fun Ω => ?_, ?_, norm_liftH Dec hDec.1.1 _, fun o => outDistQ_liftH hDec.1 _ o,
    fun S => ?_⟩
  · unfold levelW
    rw [liftH_sum]
    exact Submodule.sum_mem _ fun Φ hΦ =>
      hDec.liftH_mem_slicesH (mem_filter.mp hΦ).2.subset (M.W_mem_runSpan Φ h₀)
  · rw [← liftH_sum, hsum]
  · rw [← liftH_sum, norm_liftH Dec hDec.1.1]
    exact hbd S

/-- **Lemma 15.7 for one level of the Steane simulation**: `QHam.HamModel.uniformReduction` with
the decoder of `QHam.exists_uniformDecoder`. The decoder depends only on the circuit `E` and the
schedule `σ`, not on the Hamiltonian model, its rate or the initial state of the bath.

**Local fix (waits on unprepared qubits):** as in `QHam.exists_uniformDecoder` (`hW`). -/
theorem HamModel.exists_uniformReduction (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) (hfull : IsFull E.prog σ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsUniformDecoder E σ J Dec ∧
      ∀ {r : ℕ} (M : HamModel (ftW E σ) H r) {η : ℝ} {m : ℕ},
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → cohW * (m * η) ≤ 1 →
        ∀ h₀ : H, ‖h₀‖ = 1 →
        (∀ Ω, liftH Dec (levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω) ∈
            slicesH (H := H) J (runSpanC E Ω)) ∧
          (∑ Ω, liftH Dec (levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω) =
            liftH Dec (M.evolution (initVec _ _ h₀))) ∧
          ‖liftH Dec (M.evolution (initVec _ _ h₀))‖ = ‖M.evolution (initVec _ _ h₀)‖ ∧
          (∀ o, outDistQ (fun q : Cfg E.L E.Q × J => regRec E.prog q.1.1)
              (liftH Dec (M.evolution (initVec _ _ h₀))) o =
            outDistQ (decR E σ) (M.evolution (initVec _ _ h₀)) o) ∧
          IsLocallyBounded
            (fun Ω => liftH Dec (levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω))
            (fun _ => levelRateW (m * η)) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_uniformDecoder E σ hW hσ
  exact ⟨J, hJ, Dec, hDec, fun M _ _ hη hm hsmall h₀ hn₀ =>
    HamModel.uniformReduction hDec hσ hfull M hη hm hsmall h₀ hn₀⟩

end QHam

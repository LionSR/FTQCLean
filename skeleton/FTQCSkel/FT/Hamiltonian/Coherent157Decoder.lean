/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Coherent157Sector
import FTQCSkel.FT.Hamiltonian.Coherent157Support

/-!
# Lemma 15.7: the decoder of one level of the Steane simulation

Gottesman's Lemma 15.7, eq. (15.63), the ideal operation outside `Ω`, for amplitude vectors of
one level of the Steane simulation `QHam.ftW E σ` with its waiting steps: for every set `Ω` of
locations of `E` there is an isometry `Dec` from the amplitude vectors of the simulation to the
amplitude vectors of `E` with junk, respecting the decoded records, that sends every fault run
of the simulation with bad locations in `Ω` into the vectors fixed by the spacetime stabilizers
of `E` avoiding `Ω`, tensored with the junk space.

**Scope restriction (decoder depending on `Ω`):** the book has one decoder for all `Ω`; here the
isometry is chosen after `Ω`. The record map `QHam.decR`, which determines the outcome
distribution, does not depend on `Ω`.

## Main definitions

* `QHam.decR`: the decoded record, cleared at the locations that are not measurements.
* `QHam.badRuns`: the span of the fault runs of the simulation with bad locations in `Ω`.

## Main statements

* `QHam.gramQ_decR_recFlips`, `QHam.gramQ_stabFix_recFlips`: the two Gram forms are invariant
  under the record flips of the stabilizers of `E` avoiding `Ω`.
* `QHam.indicator_mem_stabFix`: the fixed vectors are closed under restriction to a class of
  records.
* `QHam.exists_decoder_stabFix`: the decoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63) and (15.67).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

/-- **The decoded record, cleared at the locations that are not measurements.** On the support
of a fault run it is the decoded record (`QHam.regRec_decP_of_runC_ne_zero`). -/
noncomputable def decR (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : E.L → Bool :=
  regRec E.prog (decP E σ p)

/-- **The span of the fault runs of the simulation whose bad locations lie in `Ω`.** -/
noncomputable def badRuns (E : STower.Circuit Out) (σ : E.L → ℕ) (Ω : Finset E.L) :
    Submodule ℂ (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) :=
  ⨆ Φ ∈ {Φ : Finset (ftW E σ).L | badW E σ Φ ⊆ Ω}, runSpanC (ftW E σ) Φ

theorem runSpanC_le_badRuns (E : STower.Circuit Out) (σ : E.L → ℕ) {Ω : Finset E.L}
    {Φ : Finset (ftW E σ).L} (h : badW E σ Φ ⊆ Ω) : runSpanC (ftW E σ) Φ ≤ badRuns E σ Ω :=
  le_biSup (fun Φ => runSpanC (ftW E σ) Φ) (show Φ ∈ {Φ | badW E σ Φ ⊆ Ω} from h)

-- SKEL unit=g15.lc_decoder size=M route=gramQ_decP_add on generators, closure_induction
/-- **The decoded Gram form of the fault runs with bad locations in `Ω` is invariant under the
record flips of the stabilizers of `E` avoiding `Ω`.** -/
theorem gramQ_decR_recFlips (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {ξ ξ' : Cfg (ftW E σ).L (ftW E σ).Q → ℂ} (hξ : ξ ∈ badRuns E σ Ω)
    (hξ' : ξ' ∈ badRuns E σ Ω) {t : E.L → Bool} (ht : t ∈ recFlips E Ω) (r : E.L → Bool) :
    gramQ (decR E σ) ξ ξ' (r + t) = gramQ (decR E σ) ξ ξ' r := by
  sorry

-- SKEL unit=g15.lc_decoder size=S route=gramQ_stabFix_add, AddSubgroup.closure_induction
/-- **The Gram form of the vectors fixed by the stabilizers avoiding `A` is invariant under
their record flips.** -/
theorem gramQ_stabFix_recFlips (D : STower.Circuit Out) {A : Finset D.L}
    {η η' : Cfg D.L D.Q → ℂ} (hη : η ∈ stabFix D A) (hη' : η' ∈ stabFix D A) {t : D.L → Bool}
    (ht : t ∈ recFlips D A) (r : D.L → Bool) :
    gramQ (fun q : Cfg D.L D.Q => regRec D.prog q.1) η η' (r + t) =
      gramQ (fun q : Cfg D.L D.Q => regRec D.prog q.1) η η' r := by
  sorry

-- SKEL unit=g15.lc_decoder size=S route=act_eq_mono; a stabilizer shifts records in a class
/-- **The fixed vectors are closed under restriction to a class of records.** -/
theorem indicator_mem_stabFix (D : STower.Circuit Out) {A : Finset D.L} {η : Cfg D.L D.Q → ℂ}
    (hη : η ∈ stabFix D A) (r₀ : D.L → Bool) :
    Set.indicator {q : Cfg D.L D.Q | regRec D.prog q.1 - r₀ ∈ recFlips D A} η ∈
      stabFix D A := by
  sorry

-- SKEL unit=g15.lc_decoder size=S route=some generator is nonzero at p; exists_stabFix_of_runC_ne_zero
/-- **The decoded records of the fault runs are reached by the fixed vectors.** -/
theorem exists_stabFix_of_badRuns_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {ξ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ} (hξ : ξ ∈ badRuns E σ Ω)
    {p : Cfg (ftW E σ).L (ftW E σ).Q} (hp : ξ p ≠ 0) :
    ∃ η ∈ stabFix E Ω, ∃ q : Cfg E.L E.Q, regRec E.prog q.1 = decR E σ p ∧ η q ≠ 0 := by
  sorry

/-- **Lemma 15.7, the ideal operation outside `Ω`, with a decoder depending on `Ω`.** For every
set `Ω` of locations of `E` there is an isometry `Dec` from the amplitude vectors of the
simulation to the amplitude vectors of `E` with junk that respects the decoded records and sends
every fault run of the simulation with bad locations in `Ω` to a vector all of whose slices are
fixed by the spacetime stabilizers of `E` avoiding `Ω`. -/
theorem exists_decoder_stabFix (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) (Ω : Finset E.L) :
    ∃ Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ]
        (Cfg E.L E.Q × Cfg (ftW E σ).L (ftW E σ).Q → ℂ),
      IsRecDecoder (decR E σ) (fun q : Cfg E.L E.Q => regRec E.prog q.1) Dec ∧
        ∀ ξ ∈ badRuns E σ Ω, Dec ξ ∈ slices _ (stabFix E Ω) :=
  exists_recDecoder_of_gram (decR E σ) (fun q : Cfg E.L E.Q => regRec E.prog q.1)
    (recFlips E Ω) (badRuns E σ Ω) (stabFix E Ω)
    (fun _ hξ _ hξ' _ ht r => gramQ_decR_recFlips E σ hE hσ hξ hξ' ht r)
    (fun _ hη _ ht r => gramQ_stabFix_recFlips E hη hη ht r)
    (fun _ hη r₀ => indicator_mem_stabFix E hη r₀)
    (fun _ hξ _ hp => exists_stabFix_of_badRuns_ne_zero E σ hE hσ hξ hp)
    fun p => ⟨(decP E σ p, 0), rfl⟩

end QHam

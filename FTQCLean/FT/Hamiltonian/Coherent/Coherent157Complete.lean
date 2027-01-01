/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157Decoder
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157CompleteAux

/-!
# Lemma 15.7: the vectors fixed by the stabilizers avoiding `Ω` are fault runs on `Ω`

The completeness of the spacetime stabilizers: a vector of configurations of a Clifford circuit
fixed by every spacetime stabilizer avoiding a set `A` of locations is a combination of fault
runs on `A`, that is, of runs with the ideal operation outside `A`. With it the decoder of
`QHam.exists_decoder_stabFix` sends the fault runs of the simulation with bad locations in `Ω`
to fault runs of `E` on `Ω` tensored with junk, which is the statement of Gottesman's
Lemma 15.7, eq. (15.63), for amplitude vectors.

## Main statements

* `QHam.stabFix_le_runSpanC`, `QHam.stabFix_eq_runSpanC`: completeness.
* `QHam.exists_decoder_runSpanC`: Lemma 15.7 with fault runs of `E` on `Ω` as the target.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

/-- **Completeness of the spacetime stabilizers**: a vector fixed by every spacetime stabilizer
of `D` avoiding `A` is a combination of fault runs of `D` on `A`. The proof does not use the
order of the preparations: the averaging family of the program (`QHam.stabAvg_prog`) fixes `ξ`
member by member, and its sum maps `ξ` into the span of the fault runs. -/
theorem stabFix_le_runSpanC (D : STower.Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog)
    (A : Finset D.L) : stabFix D A ≤ runSpanC D A := by
  have _ := hD
  intro ξ hξ
  obtain ⟨ι, _, V, i₀, hst, -, -, -, hsum⟩ := stabAvg_prog D A
  have hclear : ClearOff D.prog ξ := fun _ l hl _ => absurd (D.complete l) hl
  have e : ∑ i, (V i).act ξ = (Fintype.card ι : ℂ) • ξ := by
    rw [sum_congr rfl fun i _ => mem_stabFix.mp hξ (V i) (hst i), sum_const, card_univ,
      Nat.cast_smul_eq_nsmul]
  have hc : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩).ne'
  have h := hsum ξ hclear
  rw [e] at h
  exact (Submodule.smul_mem_iff _ hc).mp h

/-- The vectors fixed by the spacetime stabilizers avoiding `A` are the combinations of the
fault runs on `A`. -/
theorem stabFix_eq_runSpanC (D : STower.Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog)
    (A : Finset D.L) : stabFix D A = runSpanC D A :=
  le_antisymm (stabFix_le_runSpanC D hD A) (runSpanC_le_stabFix D (subset_refl A))

/-- **Lemma 15.7, the ideal operation outside `Ω`, for amplitude vectors, with a decoder
depending on `Ω`.** For every set `Ω` of locations of `E` there is an isometry `Dec` from the
amplitude vectors of the simulation to the amplitude vectors of `E` with junk that respects the
decoded records and sends every fault run of the simulation with bad locations in `Ω` to a
vector all of whose slices are combinations of fault runs of `E` on `Ω`. -/
theorem exists_decoder_runSpanC (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) (Ω : Finset E.L) :
    ∃ Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ]
        (Cfg E.L E.Q × Cfg (ftW E σ).L (ftW E σ).Q → ℂ),
      IsRecDecoder (decR E σ) (fun q : Cfg E.L E.Q => regRec E.prog q.1) Dec ∧
        ∀ ξ ∈ badRuns E σ Ω, Dec ξ ∈ slices _ (runSpanC E Ω) := by
  obtain ⟨Dec, h1, h2⟩ := exists_decoder_stabFix E σ hE hσ Ω
  exact ⟨Dec, h1, fun ξ hξ => slices_mono _ (stabFix_le_runSpanC E hE Ω) (h2 ξ hξ)⟩

end QHam

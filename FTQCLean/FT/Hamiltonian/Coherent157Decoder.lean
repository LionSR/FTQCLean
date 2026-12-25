/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent157Sector
import FTQCLean.FT.Hamiltonian.Coherent157Support

/-!
# Lemma 15.7: the decoder of one level of the Steane simulation

Gottesman's Lemma 15.7, eq. (15.63), the ideal operation outside `Ω`, for amplitude vectors of
one level of the Steane simulation `QHam.ftW E σ` with its waiting steps: for every set `Ω` of
locations of `E` there is an isometry `Dec` from the amplitude vectors of the simulation to the
amplitude vectors of `E` with junk, respecting the decoded records, that sends every fault run
of the simulation with bad locations in `Ω` into the vectors fixed by the spacetime stabilizers
of `E` avoiding `Ω`, tensored with the junk space.

**Scope restriction (decoder depending on `Ω`):** the book has one decoder for all `Ω`; here the
isometry is chosen after `Ω`. This concerns `QHam.exists_decoder_stabFix` and the theorems derived
from it; the record map `QHam.decR`, which determines the outcome distribution, the spans
`QHam.badRuns` and the other lemmas of this file do not depend on `Ω`, and
`QHam.exists_uniformDecoder` gives one decoder for all `Ω`.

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

/-- **Invariance under the generated group**: a function on an additive group invariant under
translation by the members of a set is invariant under translation by the subgroup they
generate. -/
theorem apply_add_eq_of_mem_closure {G β : Type*} [AddGroup G] {S : Set G} {F : G → β}
    (h : ∀ t ∈ S, ∀ r, F (r + t) = F r) {t : G} (ht : t ∈ AddSubgroup.closure S) (r : G) :
    F (r + t) = F r := by
  induction ht using AddSubgroup.closure_induction generalizing r with
  | mem t ht => exact h t ht r
  | zero => rw [add_zero]
  | add t t' _ _ ih ih' => rw [← add_assoc, ih', ih]
  | neg t _ ih => rw [← ih (r + -t), neg_add_cancel_right]

/-- **Invariance of the Gram form extends to spans**: if the Gram forms of any two vectors of a
set are invariant under the shift by `t`, so are those of any two vectors of its span. -/
theorem gramQ_add_of_mem_span {X R : Type} [Fintype X] [Add R] [DecidableEq R] (f : X → R)
    {S : Set (X → ℂ)} {t : R}
    (h : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ r, gramQ f ξ ξ' (r + t) = gramQ f ξ ξ' r) {ξ ξ' : X → ℂ}
    (hξ : ξ ∈ Submodule.span ℂ S) (hξ' : ξ' ∈ Submodule.span ℂ S) (r : R) :
    gramQ f ξ ξ' (r + t) = gramQ f ξ ξ' r := by
  have h1 : ∀ ξ ∈ S, ∀ r, gramQ f ξ ξ' (r + t) = gramQ f ξ ξ' r := by
    intro ξ hξ
    induction hξ' using Submodule.span_induction with
    | mem ξ' hξ' => exact h ξ hξ ξ' hξ'
    | zero => exact fun r => by rw [gramQ_zero_right, gramQ_zero_right]
    | add a b _ _ ha hb => exact fun r => by rw [gramQ_add_right, gramQ_add_right, ha, hb]
    | smul c a _ ha => exact fun r => by rw [gramQ_smul_right, gramQ_smul_right, ha]
  induction hξ using Submodule.span_induction generalizing r with
  | mem ξ hξ => exact h1 ξ hξ r
  | zero => rw [gramQ_zero_left, gramQ_zero_left]
  | add a b _ _ ha hb => rw [gramQ_add_left, gramQ_add_left, ha, hb]
  | smul c a _ ha => rw [gramQ_smul_left, gramQ_smul_left, ha]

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

/-- **`badRuns` is spanned by fault runs**: the span of the fault runs of the simulation on the
fault paths whose bad locations lie in `Ω`. -/
theorem badRuns_eq_span (E : STower.Circuit Out) (σ : E.L → ℕ) (Ω : Finset E.L) :
    badRuns E σ Ω = Submodule.span ℂ {ξ | ∃ Φ : Finset (ftW E σ).L, badW E σ Φ ⊆ Ω ∧
      ∃ M ∈ Frames (ftW E σ) Φ, runC (ftW E σ).prog M = ξ} := by
  refine le_antisymm (iSup₂_le fun Φ hΦ => Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨M, hM, rfl⟩
    exact ⟨Φ, hΦ, M, hM, rfl⟩
  · rintro _ ⟨Φ, hΦ, M, hM, rfl⟩
    exact runSpanC_le_badRuns E σ hΦ (Submodule.subset_span ⟨M, hM, rfl⟩)

/-- **The decoded Gram form of the fault runs with bad locations in `Ω` is invariant under the
record flips of the stabilizers of `E` avoiding `Ω`.** -/
theorem gramQ_decR_recFlips (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {ξ ξ' : Cfg (ftW E σ).L (ftW E σ).Q → ℂ} (hξ : ξ ∈ badRuns E σ Ω)
    (hξ' : ξ' ∈ badRuns E σ Ω) {t : E.L → Bool} (ht : t ∈ recFlips E Ω) (r : E.L → Bool) :
    gramQ (decR E σ) ξ ξ' (r + t) = gramQ (decR E σ) ξ ξ' r := by
  rw [badRuns_eq_span] at hξ hξ'
  refine apply_add_eq_of_mem_closure (F := gramQ (decR E σ) ξ ξ') ?_ ht r
  rintro _ ⟨V, hV, rfl⟩ r
  refine gramQ_add_of_mem_span _ ?_ hξ hξ' r
  rintro _ ⟨Φ, hΦ, M, hM, rfl⟩ _ ⟨Φ', hΦ', M', hM', rfl⟩ r
  obtain ⟨V', hV', hdec⟩ := exists_stab_ftW E σ hE hσ hV Φ Φ' (union_subset hΦ hΦ')
  have hsh : ∀ p, decR E σ (V'.shiftE p) = decR E σ p + regRec E.prog V.flip := fun p => by
    rw [decR, decR, hdec, regRec_add, regRec_regRec]
  have e1 := hV'.act_runC subset_union_left hM
  have e2 := hV'.act_runC subset_union_right hM'
  rw [PFrame.act_eq_mono] at e1 e2
  have h := gramQ_symm (decR E σ) V'.shiftE V'.mono (PFrame.star_mul_self_mono hV'.cph_unit)
    (regRec E.prog V.flip) hsh (runC (ftW E σ).prog M) (runC (ftW E σ).prog M') r
  rw [e1, e2] at h
  exact h.symm

/-- **The Gram form of the vectors fixed by the stabilizers avoiding `A` is invariant under
their record flips.** -/
theorem gramQ_stabFix_recFlips (D : STower.Circuit Out) {A : Finset D.L}
    {η η' : Cfg D.L D.Q → ℂ} (hη : η ∈ stabFix D A) (hη' : η' ∈ stabFix D A) {t : D.L → Bool}
    (ht : t ∈ recFlips D A) (r : D.L → Bool) :
    gramQ (fun q : Cfg D.L D.Q => regRec D.prog q.1) η η' (r + t) =
      gramQ (fun q : Cfg D.L D.Q => regRec D.prog q.1) η η' r := by
  refine apply_add_eq_of_mem_closure
    (F := gramQ (fun q : Cfg D.L D.Q => regRec D.prog q.1) η η') ?_ ht r
  rintro _ ⟨V, hV, rfl⟩ r
  exact gramQ_stabFix_add D hV hη hη' r

/-- **The fixed vectors are closed under restriction to a class of records.** -/
theorem indicator_mem_stabFix (D : STower.Circuit Out) {A : Finset D.L} {η : Cfg D.L D.Q → ℂ}
    (hη : η ∈ stabFix D A) (r₀ : D.L → Bool) :
    Set.indicator {q : Cfg D.L D.Q | regRec D.prog q.1 - r₀ ∈ recFlips D A} η ∈
      stabFix D A := by
  set S := {q : Cfg D.L D.Q | regRec D.prog q.1 - r₀ ∈ recFlips D A}
  intro V hV
  have hmem : regRec D.prog V.flip ∈ recFlips D A := AddSubgroup.subset_closure ⟨V, hV, rfl⟩
  have hS : ∀ p, V.shiftE p ∈ S ↔ p ∈ S := fun p => by
    simp only [S, Set.mem_ofPred_eq, PFrame.shiftE, Equiv.coe_addRight, Prod.fst_add, regRec_add]
    rw [add_sub_right_comm, AddSubgroup.add_mem_cancel_right _ hmem]
  have e := hη V hV
  rw [PFrame.act_eq_mono] at e ⊢
  funext p
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((hS p).mpr hp)]
    exact congrFun e p
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt (hS p).mp hp), mul_zero]

/-- **The decoded records of the fault runs are reached by the fixed vectors.** -/
theorem exists_stabFix_of_badRuns_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {ξ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ} (hξ : ξ ∈ badRuns E σ Ω)
    {p : Cfg (ftW E σ).L (ftW E σ).Q} (hp : ξ p ≠ 0) :
    ∃ η ∈ stabFix E Ω, ∃ q : Cfg E.L E.Q, regRec E.prog q.1 = decR E σ p ∧ η q ≠ 0 := by
  rw [badRuns_eq_span] at hξ
  obtain ⟨_, ⟨Φ, hΦ, M, hM, rfl⟩, hMp⟩ : ∃ ζ ∈ {ξ | ∃ Φ : Finset (ftW E σ).L,
      badW E σ Φ ⊆ Ω ∧ ∃ M ∈ Frames (ftW E σ) Φ, runC (ftW E σ).prog M = ξ}, ζ p ≠ 0 := by
    by_contra! h
    exact hp ((Submodule.span_le (p := LinearMap.ker (LinearMap.proj p)).mpr h) hξ)
  obtain ⟨η, hη, q, hq, hηq⟩ := exists_stabFix_of_runC_ne_zero E σ hE hσ hΦ hM hMp
  refine ⟨η, hη, q, ?_, hηq⟩
  rw [hq, decR, regRec_decP_of_runC_ne_zero E σ hE hσ hM hMp]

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

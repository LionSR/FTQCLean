/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSDecoder

/-!
# The decoders of the AGP exRecs read the records

The exRecs of the simulation pass the checks of `AGP.OneBlock.Spec.ReadsRecords` in both
pictures: the verifier fields read only measured qubits, and the tape is invisible to the features
(for a measurement exRec in the picture that it does not read, to the verifier fields, while the
rectangle is never decided incorrect there). The tape checks run in the kernel on blocks of `32`
locations, one block per call, which keeps the memory of each call small.

## Main statements

* `AGP.OneBlock.readsRecords_cnotSSpec`, `AGP.OneBlock.readsRecords_restSSpec`,
  `AGP.OneBlock.readsRecords_measSSpec`, `AGP.OneBlock.readsRecords_prepSSpec`: the exRecs with
  switch locations.
* `AGP.OneBlock.readsRecords_restSpec`, `AGP.OneBlock.readsRecords_measSpec`,
  `AGP.OneBlock.readsRecords_prepSpec`: the exRecs with one attempt per ancilla.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Section 12.3, Definition 14.1.
-/

namespace AGP

open FrameCircuit

namespace OneBlock

/-- The decoder of the rest exRec reads the records. -/
theorem readsRecords_restSpec (p : Pic) : restSpec.ReadsRecords p := by
  refine ⟨by cases p <;> decide +kernel,
    .inl (Spec.tapeInv_of_chunks 32 10 (by decide +kernel) fun a ha => ?_)⟩
  cases p <;> interval_cases a <;> decide +kernel

/-- Blocks `0, …, 4` of the tape check of the `CNOT` exRec with switch locations, in
the `X` picture. -/
theorem tapeCheckOn_cnotSSpec_X0 :
    ∀ a < 5, cnotSSpec.tapeCheckOn .X (fsig (cnotSSpec.feats .X)) (32 * (5 * 0 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `5, …, 9` of the tape check of the `CNOT` exRec with switch locations, in
the `X` picture. -/
theorem tapeCheckOn_cnotSSpec_X1 :
    ∀ a < 5, cnotSSpec.tapeCheckOn .X (fsig (cnotSSpec.feats .X)) (32 * (5 * 1 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `10, …, 14` of the tape check of the `CNOT` exRec with switch locations, in
the `X` picture. -/
theorem tapeCheckOn_cnotSSpec_X2 :
    ∀ a < 5, cnotSSpec.tapeCheckOn .X (fsig (cnotSSpec.feats .X)) (32 * (5 * 2 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `15, …, 19` of the tape check of the `CNOT` exRec with switch locations, in
the `X` picture. -/
theorem tapeCheckOn_cnotSSpec_X3 :
    ∀ a < 5, cnotSSpec.tapeCheckOn .X (fsig (cnotSSpec.feats .X)) (32 * (5 * 3 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `0, …, 4` of the tape check of the `CNOT` exRec with switch locations, in
the `Z` picture. -/
theorem tapeCheckOn_cnotSSpec_Z0 :
    ∀ a < 5, cnotSSpec.tapeCheckOn .Z (fsig (cnotSSpec.feats .Z)) (32 * (5 * 0 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `5, …, 9` of the tape check of the `CNOT` exRec with switch locations, in
the `Z` picture. -/
theorem tapeCheckOn_cnotSSpec_Z1 :
    ∀ a < 5, cnotSSpec.tapeCheckOn .Z (fsig (cnotSSpec.feats .Z)) (32 * (5 * 1 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `10, …, 14` of the tape check of the `CNOT` exRec with switch locations, in
the `Z` picture. -/
theorem tapeCheckOn_cnotSSpec_Z2 :
    ∀ a < 5, cnotSSpec.tapeCheckOn .Z (fsig (cnotSSpec.feats .Z)) (32 * (5 * 2 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- Blocks `15, …, 19` of the tape check of the `CNOT` exRec with switch locations, in
the `Z` picture. -/
theorem tapeCheckOn_cnotSSpec_Z3 :
    ∀ a < 5, cnotSSpec.tapeCheckOn .Z (fsig (cnotSSpec.feats .Z)) (32 * (5 * 3 + a)) 32 =
      true := by
  intro a ha
  interval_cases a <;> decide +kernel

/-- The decoder of the `CNOT` exRec with switch locations reads the records. -/
theorem readsRecords_cnotSSpec (p : Pic) : cnotSSpec.ReadsRecords p := by
  refine ⟨by cases p <;> decide +kernel, .inl (Spec.tapeInv_of_chunks 32 (5 * 4)
    (by decide +kernel) (Spec.forall_lt_mul_of_blocks fun j hj => ?_))⟩
  cases p <;> interval_cases j
  exacts [tapeCheckOn_cnotSSpec_X0, tapeCheckOn_cnotSSpec_X1, tapeCheckOn_cnotSSpec_X2,
    tapeCheckOn_cnotSSpec_X3, tapeCheckOn_cnotSSpec_Z0, tapeCheckOn_cnotSSpec_Z1,
    tapeCheckOn_cnotSSpec_Z2, tapeCheckOn_cnotSSpec_Z3]

/-- The decoders of the measurement exRecs read the records; in the picture that a measurement
does not read, they never decide that the rectangle is incorrect. -/
theorem readsRecords_measSpec (x : Bool) (p : Pic) : (measSpec x).ReadsRecords p := by
  refine ⟨by cases x <;> cases p <;> decide +kernel, ?_⟩
  by_cases hp : p = ownPic x
  · subst hp
    refine .inl (Spec.tapeInv_of_chunks 32 5 (by cases x <;> decide +kernel) fun a ha => ?_)
    cases x <;> interval_cases a <;> decide +kernel
  · refine .inr ⟨fun i hi => Spec.tapeInv_of_chunks 32 5 (by cases x <;> decide +kernel)
      fun a ha => ?_, fun vs => by simp [measSpec, hp]⟩
    have hi : i = 0 := by simpa [measSpec] using hi
    subst hi
    cases x <;> cases p <;> simp [ownPic] at hp <;> interval_cases a <;> decide +kernel

/-- The decoders of the preparation exRecs read the records. -/
theorem readsRecords_prepSpec (plus : Bool) (p : Pic) : (prepSpec plus).ReadsRecords p := by
  refine ⟨by cases plus <;> cases p <;> decide +kernel,
    .inl (Spec.tapeInv_of_chunks 32 7 (by cases plus <;> decide +kernel) fun a ha => ?_)⟩
  cases plus <;> cases p <;> interval_cases a <;> decide +kernel

/-- The decoder of the rest exRec with switch locations reads the records. -/
theorem readsRecords_restSSpec (p : Pic) : restSSpec.ReadsRecords p := by
  refine ⟨by cases p <;> decide +kernel,
    .inl (Spec.tapeInv_of_chunks 32 10 (by decide +kernel) fun a ha => ?_)⟩
  cases p <;> interval_cases a <;> decide +kernel

/-- The decoders of the measurement exRecs with switch locations read the records; in the picture
that a measurement does not read, they never decide that the rectangle is incorrect. -/
theorem readsRecords_measSSpec (x : Bool) (p : Pic) : (measSSpec x).ReadsRecords p := by
  refine ⟨by cases x <;> cases p <;> decide +kernel, ?_⟩
  by_cases hp : p = ownPic x
  · subst hp
    refine .inl (Spec.tapeInv_of_chunks 32 6 (by cases x <;> decide +kernel) fun a ha => ?_)
    cases x <;> interval_cases a <;> decide +kernel
  · refine .inr ⟨fun i hi => Spec.tapeInv_of_chunks 32 6 (by cases x <;> decide +kernel)
      fun a ha => ?_, fun vs => by simp [measSSpec, measSpec, hp]⟩
    have hi : i = 0 := by simpa [measSSpec, measSpec] using hi
    subst hi
    cases x <;> cases p <;> simp [ownPic] at hp <;> interval_cases a <;> decide +kernel

/-- The decoders of the preparation exRecs with switch locations read the records. -/
theorem readsRecords_prepSSpec (plus : Bool) (p : Pic) : (prepSSpec plus).ReadsRecords p := by
  refine ⟨by cases plus <;> cases p <;> decide +kernel,
    .inl (Spec.tapeInv_of_chunks 32 7 (by cases plus <;> decide +kernel) fun a ha => ?_)⟩
  cases plus <;> cases p <;> interval_cases a <;> decide +kernel

end OneBlock

end AGP

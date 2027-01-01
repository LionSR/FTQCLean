/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.Decoder

/-!
# The decoders of the AGP exRecs read the records

The exRecs of the simulation pass the checks of `AGP.OneBlock.Spec.ReadsRecords` in both
pictures: the verifier fields read only measured qubits, and the tape is invisible to the features
(for a measurement exRec in the picture that it does not read, to the verifier fields, while the
rectangle is never decided incorrect there). The tape checks run in the kernel on blocks of `32`
locations, one block per call, which keeps the memory of each call small.

## Main statements

* `AGP.OneBlock.readsRecords_restSpec`, `AGP.OneBlock.readsRecords_measSpec`,
  `AGP.OneBlock.readsRecords_prepSpec`: the rest, measurement and preparation exRecs.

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

/-- The decoders of the measurement exRecs read the records; in the picture that a measurement
does not read, they never decide that the rectangle is incorrect. -/
theorem readsRecords_measSpec (x : Bool) (p : Pic) : (measSpec x).ReadsRecords p := by
  refine ⟨by cases x <;> cases p <;> decide +kernel, ?_⟩
  by_cases hp : p = AGP.Compile.readPic x
  · subst hp
    refine .inl (Spec.tapeInv_of_chunks 32 5 (by cases x <;> decide +kernel) fun a ha => ?_)
    cases x <;> interval_cases a <;> decide +kernel
  · refine .inr ⟨fun i hi => Spec.tapeInv_of_chunks 32 5 (by cases x <;> decide +kernel)
      fun a ha => ?_, fun vs => by simp [measSpec, hp]⟩
    have hi : i = 0 := by simpa [measSpec] using hi
    subst hi
    cases x <;> cases p <;> simp [AGP.Compile.readPic] at hp <;> interval_cases a <;> decide +kernel

/-- The decoders of the preparation exRecs read the records. -/
theorem readsRecords_prepSpec (plus : Bool) (p : Pic) : (prepSpec plus).ReadsRecords p := by
  refine ⟨by cases plus <;> cases p <;> decide +kernel,
    .inl (Spec.tapeInv_of_chunks 32 7 (by cases plus <;> decide +kernel) fun a ha => ?_)⟩
  cases plus <;> cases p <;> interval_cases a <;> decide +kernel

end OneBlock

end AGP

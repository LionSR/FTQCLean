/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.LogicalClifford
import FTQCLean.Stabilizer.Generators

/-!
# Clifford gadgets: checking on generators (Corollary 11.4)

**Corollary 11.4** (Gottesman, p. 183): a Clifford circuit `U` maps codewords of `S` to
codewords of `S` iff `U M U† ∈ S` for every generator `M` of `S`. Conjugation by `U` is a group
homomorphism, so the image of a product of generators is the product of the images, which is
again in `S`; Theorem 11.3 (`Clifford.map_codeSpace_eq_iff`) then applies.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 11.2.2, Corollary 11.4.

## Main statements

* `StabCode.mapAut_eq_iff_of_isGeneratedBy`: a phase-fixing automorphism preserves `S` iff it
  sends every member of a generating family of `S` into `S`.
* `Clifford.map_codeSpace_eq_iff_of_isGeneratedBy`: Corollary 11.4 on the code space.
-/

namespace StabCode

open Pauli

variable {ι κ : Type*} [Fintype ι]

/-- **Corollary 11.4**, on the stabilizer (Gottesman, p. 183): for a family `M` generating `S`,
a phase-fixing automorphism `φ` of the Pauli group preserves `S` iff `φ (M i) ∈ S` for every
generator `M i`. -/
theorem mapAut_eq_iff_of_isGeneratedBy {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) (φ : PauliAut ι) :
    S.mapAut φ = S ↔ ∀ i, φ (M i) ∈ S := by
  refine ⟨fun h i => (apply_mem_iff_of_mapAut_eq h).2 (hM.mem i), fun h => ?_⟩
  refine mapAut_eq_of_forall_apply_mem fun P hP => ?_
  rw [← mem_toSubgroup, ← hM] at hP
  induction hP using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | one => rw [map_one]; exact one_mem S
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv]; exact inv_mem hx

end StabCode

namespace Clifford

open Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- **Corollary 11.4** (Gottesman, p. 183): for a family `M` generating the stabilizer `S`, a
Clifford unitary `U` maps the code space of `S` onto itself iff `U (M i) U† ∈ S` for every
generator `M i`. -/
theorem map_codeSpace_eq_iff_of_isGeneratedBy (U : Clifford ι) {S : StabCode ι}
    {M : κ → Pauli ι} (hM : S.IsGeneratedBy M) :
    S.codeSpace.map
        ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).mulVecLin =
      S.codeSpace ↔ ∀ i, conjAut U (M i) ∈ S := by
  rw [map_codeSpace_eq_iff, StabCode.mapAut_eq_iff_of_isGeneratedBy hM]

end Clifford

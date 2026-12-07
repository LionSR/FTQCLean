/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Stabilizer.Hilbert.Decomposition

/-!
# The filter and the ideal decoder of a stabilizer code

Two objects of the theory of fault tolerance are read off the decomposition of the physical
space by logical state and syndrome.

The *`r`-filter* is the projector onto the space of the code states with at most `r` errors.
In logical and syndrome coordinates it is the identity on the logical qubits tensored with the
diagonal projector `syndromeFilter` onto the syndromes of the Pauli operators of weight at most
`r`.

The *ideal decoder* measures the syndrome `s`, undoes the coset representative `dec s` and
undoes the encoder. Its Kraus operators are the blocks of rows of the adjoint of the unitary
`embed`. Applied after a Pauli error `E` on an encoded state it returns the state acted on by
the logical Pauli operator `logicalAction E 0`, which is a phase when the table is of least
weight and the error is within the correction radius of the code.

What is constructed from which choice: the space `errorSpace` and its projector from the
stabilizer alone; `syndromeFilter` from the generators; the ideal decoder from the frame and
the encoded zero state. The filter and the decoder refer to the same table `dec` exactly when
the table is of least weight (`syndromeFilter_eq_of_isMinWeight`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.4 (pp. 52-55) and Section 10.2.1 (Definition 10.7, the `r`-filter, and
Definition 10.8, the ideal decoder), pp. 166-167.

## Main definitions

* `Pauli.syndromeFilter`: the projector onto the syndromes of the errors of weight at most `r`.
* `StabCode.errorSpace`: the code states with at most `r` errors.
* `StabCode.Frame.decodeKraus`: the Kraus operators of the ideal decoder.

## Main statements

* `StabCode.IsGeneratedBy.errorSpace_eq`: the code states with at most `r` errors are a sum of
  syndrome spaces.
* `StabCode.Frame.projMatrix_errorSpace`: the filter is `1 ⊗ syndromeFilter` in logical and
  syndrome coordinates.
* `StabCode.Frame.sum_conjTranspose_decodeKraus_mul_self`: the ideal decoder is trace
  preserving.
* `StabCode.Frame.decodeKraus_mul_toMatrix_mul_encoderMatrix`: the ideal decoder after an
  error returns the logical action of the error.
-/

open Matrix Module
open scoped Kronecker

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Classical in
/-- The diagonal projector, on the space of syndromes of the family `M`, onto the syndromes of
the Pauli operators of weight at most `r` (the `r`-filter of Gottesman, Definition 10.7,
p. 166, in syndrome coordinates). -/
noncomputable def syndromeFilter (M : κ → Pauli ι) (r : ℕ) : Matrix (κ → F2) (κ → F2) ℂ :=
  Matrix.diagonal fun s => if ∃ E : Pauli ι, E.weight ≤ r ∧ syndrome M E = s then 1 else 0

end Pauli

namespace StabCode

open Pauli

section ErrorSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}

/-- The space of the code states with at most `r` errors: the span of the states `E ψ` with `ψ`
in the code space and `E` a Pauli operator of weight at most `r` (Gottesman, Definition 10.7,
p. 166, the range of the `r`-filter). -/
def errorSpace (S : StabCode ι) (r : ℕ) : QCode (ι → F2) :=
  Submodule.span ℂ {φ | ∃ E : Pauli ι, E.weight ≤ r ∧ ∃ ψ ∈ S.codeSpace, φ = toMatrix E *ᵥ ψ}

theorem toMatrix_mulVec_mem_errorSpace {E : Pauli ι} {r : ℕ} (hE : E.weight ≤ r)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) : toMatrix E *ᵥ ψ ∈ S.errorSpace r :=
  Submodule.subset_span ⟨E, hE, ψ, hψ, rfl⟩

theorem errorSpace_mono (S : StabCode ι) {r r' : ℕ} (h : r ≤ r') :
    S.errorSpace r ≤ S.errorSpace r' :=
  Submodule.span_mono fun _ ⟨E, hE, ψ, hψ, hφ⟩ => ⟨E, hE.trans h, ψ, hψ, hφ⟩

-- SKEL unit=stab.decoder size=S route=`toMatrix E` maps the code space onto the
--   syndrome space of `syndrome M E` (`map_syndromeSpace`, `IsGeneratedBy.syndromeSpace_zero`);
--   `Submodule.span_le` and `iSup_le`
/-- The code states with at most `r` errors are the sum of the syndrome spaces of the syndromes
of the Pauli operators of weight at most `r` (Gottesman, Definition 10.7, p. 166). -/
theorem IsGeneratedBy.errorSpace_eq {M : κ → Pauli ι} (h : S.IsGeneratedBy M) (r : ℕ) :
    S.errorSpace r =
      ⨆ s ∈ {s : κ → F2 | ∃ E : Pauli ι, E.weight ≤ r ∧ syndrome M E = s}, syndromeSpace M s := by
  sorry

end ErrorSpace

namespace Frame

/-- For a correction table of least weight the filter selects the syndromes whose coset
representative has weight at most `r`: the filter and the ideal decoder are built from the same
table. -/
theorem syndromeFilter_eq_of_isMinWeight {ι lam κ : Type*} [Fintype ι] [Fintype lam]
    [Fintype κ] {S : StabCode ι} (F : S.Frame lam κ) (h : F.IsMinWeight) (r : ℕ) :
    syndromeFilter F.gen r =
      Matrix.diagonal fun s => if (F.dec s).weight ≤ r then (1 : ℂ) else 0 := by
  classical
  unfold syndromeFilter
  congr 1
  funext s
  exact if_congr (F.weight_dec_le_iff h (s := s) (r := r)).symm rfl rfl

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

/-- The Kraus operators of the ideal decoder: on the syndrome `s`, undo the coset
representative `dec s` and then the encoder (Gottesman, Definition 10.8, p. 167). -/
noncomputable def decodeKraus (s : κ → F2) : Matrix (lam → F2) (ι → F2) ℂ :=
  (F.encoderMatrix z)ᴴ * toMatrix (F.dec s)⁻¹

-- SKEL unit=stab.decoder size=S route=entrywise from the definitions with
--   `conjTranspose_toMatrix` and `Matrix.conjTranspose_mul`
/-- The Kraus operators of the ideal decoder are the blocks of rows of the adjoint of `embed`:
the ideal decoder is the change to logical and syndrome coordinates followed by the measurement
of the syndrome coordinate (Gottesman, Definition 10.8, p. 167). -/
theorem decodeKraus_eq_submatrix (s : κ → F2) :
    F.decodeKraus z s = ((F.embed z)ᴴ).submatrix (fun x : lam → F2 => (x, s)) id := by
  sorry

variable [Fintype κ]

-- SKEL unit=stab.decoder size=M route=`toMatrix_mul_embed` at the syndrome zero with
--   `embed_submatrix_zero`, then `decodeKraus_eq_submatrix` and
--   `conjTranspose_embed_mul_embed` select the block of rows with syndrome `s`
/-- The ideal decoder applied after the Pauli error `E` on an encoded state observes the
syndrome of `E` and returns the state acted on by the logical operator `logicalAction E 0`
(Gottesman, Section 3.4.3, p. 55). With `Frame.logicalAction_toSymp_eq_zero` this is the
correction of the errors of weight at most `t` by a code of distance at least `2 t + 1`. -/
theorem decodeKraus_mul_toMatrix_mul_encoderMatrix (E : Pauli ι) (s : κ → F2) :
    F.decodeKraus z s * toMatrix E * F.encoderMatrix z =
      if s = F.syndrome E then toMatrix (F.logicalAction E 0) else 0 := by
  sorry

variable [DecidableEq κ]

-- SKEL unit=stab.decoder size=S route=`decodeKraus_eq_submatrix` and
--   `embed_mul_conjTranspose`, summing the entries over the pairs `(x, s)`
/-- The ideal decoder is trace preserving (Gottesman, Definition 10.8, p. 167). -/
theorem sum_conjTranspose_decodeKraus_mul_self :
    ∑ s, (F.decodeKraus z s)ᴴ * F.decodeKraus z s = 1 := by
  sorry

-- SKEL unit=stab.decoder size=M route=by `IsGeneratedBy.errorSpace_eq` the space is the
--   sum of the syndrome spaces of the selected syndromes, and the columns `(x, s)` of `embed`
--   form an orthonormal basis of the syndrome space of `s`; so `embed * (1 ⊗ filter) * embedᴴ`
--   is Hermitian, idempotent, with that range, and the orthogonal projector is unique
/-- In logical and syndrome coordinates the projector onto the code states with at most `r`
errors is the identity on the logical qubits tensored with the filter on the syndromes
(Gottesman, Definition 10.7, p. 166). -/
theorem projMatrix_errorSpace (r : ℕ) :
    (S.errorSpace r).projMatrix =
      F.embed z * ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ syndromeFilter F.gen r) *
        (F.embed z)ᴴ := by
  sorry

end Frame

end StabCode

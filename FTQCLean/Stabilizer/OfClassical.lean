/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Concatenation.Decoding

/-!
# Classical linear codes as stabilizer codes

A classical linear code `C` with parity check matrix `H` is the stabilizer code whose stabilizer
consists of the `Z`-type operators `Z^h = Z_1^{h_1} ⋯ Z_n^{h_n}` for `h` in the row space of
`H`, that is, in the dual code `C^⊥`; the rows of `H` give the generators
`Z_1^{H_{i,1}} ⋯ Z_n^{H_{i,n}}`. Its code space is the span of the basis states `|c⟩`, `c ∈ C`,
it encodes `dim C` qubits, and an `X`-type error `X^e` anticommutes with the generator of row
`i` exactly when the bit `i` of the classical syndrome `H e` is `1`.

This is the CSS code `CSSCode.zType C` of `FTQCLean.Stabilizer.Concatenation.Decoding`, with no
`X`-type stabilizer and `Z`-type code `C^⊥`. That file proves the generators
(`CSSCode.zType_ofCheck_isGeneratedBy`), the number of encoded qubits (`CSSCode.numLogical_zType`)
and the code space (`CSSCode.span_basisVec_eq_codeSpace_zType`); this file adds the description of
the stabilizer as `{Z^h : h ∈ C^⊥}`, its rank, and the syndrome of a bit flip.

Source: R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
Part 1, Section 4.1, the last remark before Section 4.2.

## Main statements

* `CSSCode.mem_zType_toStabCode_iff_exists`: the stabilizer is `{Z^h : h ∈ C^⊥}`.
* `CSSCode.rank_zType_toStabCode`: it has `dim C^⊥ = n - k` independent generators.
* `StabCode.commute_ofX_ofZ_row_iff`: the quantum syndrome of `X^e` is the classical syndrome
  `H e`.
-/

open Matrix Module

variable {ι κ : Type*} [Fintype ι]

namespace CSSCode

open Pauli

/-- **The stabilizer of a classical code is `{Z^h : h ∈ C^⊥}`** (Trivedi, NAT3045 (2026),
Part 1, Section 4.1). -/
theorem mem_zType_toStabCode_iff_exists {C : LinearCode F2 ι} {P : Pauli ι} :
    P ∈ (zType C).toStabCode ↔ ∃ h ∈ C.dual, ofZ h = P := by
  rw [mem_zType_toStabCode]
  constructor
  · rintro ⟨hx, hz, hp⟩
    exact ⟨P.z, hz, GenPauli.ext hx.symm rfl hp.symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨rfl, hh, rfl⟩

/-- `Z^h` stabilizes the code of a classical code `C` exactly when `h` is in the dual code. -/
@[simp] theorem ofZ_mem_zType_toStabCode_iff {C : LinearCode F2 ι} {h : ι → F2} :
    (ofZ h : Pauli ι) ∈ (zType C).toStabCode ↔ h ∈ C.dual :=
  ofZ_mem_toStabCode_iff

/-- The stabilizer of a classical code `C` has rank `dim C^⊥ = n - k` (Trivedi, NAT3045 (2026),
Part 1, Section 4.1, with Theorem 4.7). -/
theorem rank_zType_toStabCode (C : LinearCode F2 ι) :
    (zType C).toStabCode.rank = finrank F2 C.dual := by
  rw [rank_toStabCode, zType_C_X, zType_C_Z, finrank_bot, zero_add]

end CSSCode

namespace StabCode

open Pauli

/-- **The quantum syndrome of a bit flip is the classical syndrome**: `X^e` commutes with the
generator `Z^{H_i}` exactly when the bit `i` of `H e` vanishes (Trivedi, NAT3045 (2026), Part 1,
Section 4.1, and Section 3.2 for the classical syndrome). -/
theorem commute_ofX_ofZ_row_iff (H : Matrix κ ι F2) (e : ι → F2) (i : κ) :
    Commute (ofX e : Pauli ι) (ofZ (H.row i)) ↔ (H *ᵥ e) i = 0 := by
  rw [CSSCode.commute_ofX_ofZ_iff, dotProduct_comm]
  rfl

end StabCode

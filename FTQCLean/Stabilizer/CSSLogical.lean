/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Logical
import FTQCLean.FT.Transversal.CSSGates
import FTQCLean.ForMathlib.Symplectic.Counting

/-!
# Logical operators and codewords of CSS codes

For a CSS code the logical `X` operators can be chosen to be products of Pauli `X`'s and the
logical `Z` operators products of Pauli `Z`'s: there are words `x_1, …, x_k` with `X^{x_j}`
commuting with the `Z` checks, and words `z_1, …, z_k` with `Z^{z_i}` commuting with the `X`
checks, such that `Z^{z_i}` anticommutes with `X^{x_j}` exactly when `i = j`. Here `k` is the
number of encoded qubits. The construction extends a basis of the code of the `X` checks to a
basis of the words commuting with the `Z` checks, and takes for `z_i` a word whose dot product
with the basis is the indicator of `x_i`.

The code space of a CSS code is spanned by the coset states `∑_{h ∈ C_X} |c + h⟩` of the
computational basis (`CSSCode.cosetState`, `CSSCode.span_cosetState_eq_codeSpace`). Applying
the transversal Hadamard gate to the coset states `∑_{h ∈ C_Z} |c + h⟩` of the dual code gives a
second orthogonal family spanning the code space: the codewords in the Hadamard basis.

**Conventions.** The library's `C.C_X`, `C.C_Z` are the codes spanned by the checks, the notes'
`C_X⊥`, `C_Z⊥`; the notes' conditions `H_Z e = 0` and `e ∉ span (rows H_X)` read
`e ∈ C.C_Z.dual` and `e ∉ C.C_X`.

Source: R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
Part 2, §2.2 (CSS code words, the Hadamard-basis states `|ϕ_{c_x}⟩`) and §2.4 (logical Paulis).

## Main definitions

* `CSSCode.logicalFrameOfVectors`: the logical frame `X^{x_j}`, `Z^{z_j}` given by words with
  `z_i ⬝ᵥ x_j = δ_ij`.

## Main statements

* `CSSCode.exists_logicalVectors`: words `x_j ∈ C_Z.dual`, `z_j ∈ C_X.dual` with
  `z_i ⬝ᵥ x_j = δ_ij`, one pair for each encoded qubit.
* `CSSCode.exists_cssLogicalFrame`: every CSS code has a logical frame of `X`-type logical `X`
  operators and `Z`-type logical `Z` operators (§2.4).
* `CSSCode.transversalH_mulVec_cosetState_mem_codeSpace`,
  `CSSCode.star_transversalH_cosetState_dotProduct_eq_zero`,
  `CSSCode.span_transversalH_cosetState_eq_codeSpace`: the Hadamard-basis codewords lie in the
  code space, are orthogonal for distinct cosets, and span the code space (§2.2).
-/

open Matrix Module

namespace CSSCode

variable {ι lam : Type*} [Fintype ι] [Fintype lam]

/-! ### Logical operators of `X` type and `Z` type -/

/-- The logical frame of a CSS code given by words `x j ∈ C_Z.dual` and `z j ∈ C_X.dual` with
`z i ⬝ᵥ x j = δ_ij`: the logical operators are `X̄_j = X^{x j}` and `Z̄_j = Z^{z j}`
(Trivedi, NAT3045 (2026), Part 2, §2.4). -/
def logicalFrameOfVectors (C : CSSCode ι) (x z : lam → ι → F2) (hx : ∀ j, x j ∈ C.C_Z.dual)
    (hz : ∀ j, z j ∈ C.C_X.dual) (hself : ∀ j, z j ⬝ᵥ x j = 1)
    (hne : ∀ i j, i ≠ j → z i ⬝ᵥ x j = 0)
    (hcard : Fintype.card lam = C.toStabCode.numLogical) : C.toStabCode.LogicalFrame lam where
  xbar j := Pauli.ofX (x j)
  zbar j := Pauli.ofZ (z j)
  isHermitian_xbar j := by rw [Pauli.isHermitian_iff_phase]; simp
  isHermitian_zbar j := by rw [Pauli.isHermitian_iff_phase]; simp
  xbar_mem j := ofX_mem_normalizer_toStabCode_iff.2 (hx j)
  zbar_mem j := ofZ_mem_normalizer_toStabCode_iff.2 (hz j)
  isSymplecticFamily :=
    { apply_x_x := fun i j ↦ by simp [GenPauli.toSymp_ofX]
      apply_z_z := fun i j ↦ by simp [GenPauli.toSymp_ofZ]
      apply_z_x_self := fun j ↦ by simp [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, hself]
      apply_z_x_of_ne := fun i j hij ↦ by
        simp [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, hne i j hij] }
  card_eq := hcard

/-- The logical `X` operators of `logicalFrameOfVectors` are `X^{x j}`. -/
@[simp] theorem logicalFrameOfVectors_xbar (C : CSSCode ι) (x z : lam → ι → F2) (hx hz hself hne
    hcard) (j : lam) :
    (C.logicalFrameOfVectors x z hx hz hself hne hcard).xbar j = Pauli.ofX (x j) :=
  rfl

/-- The logical `Z` operators of `logicalFrameOfVectors` are `Z^{z j}`. -/
@[simp] theorem logicalFrameOfVectors_zbar (C : CSSCode ι) (x z : lam → ι → F2) (hx hz hself hne
    hcard) (j : lam) :
    (C.logicalFrameOfVectors x z hx hz hself hne hcard).zbar j = Pauli.ofZ (z j) :=
  rfl

/-- **Trivedi, NAT3045 (2026), Part 2, §2.4 (picking the `X` and `Z` Paulis).** For every CSS
code with `k` encoded qubits there are words `x_1, …, x_k` in `C_Z.dual` (so `X^{x_j}` commutes
with the `Z` checks) and `z_1, …, z_k` in `C_X.dual` (so `Z^{z_i}` commutes with the `X` checks)
with `z_i ⬝ᵥ x_j = δ_ij`. -/
theorem exists_logicalVectors (C : CSSCode ι) :
    ∃ x z : Fin C.toStabCode.numLogical → ι → F2, (∀ j, x j ∈ C.C_Z.dual) ∧
      (∀ j, z j ∈ C.C_X.dual) ∧ (∀ j, z j ⬝ᵥ x j = 1) ∧ ∀ i j, i ≠ j → z i ⬝ᵥ x j = 0 := by
  classical
  obtain ⟨s, hsC, hspan, hs⟩ := exists_linearIndependent F2 (C.C_X : Set (ι → F2))
  rw [Submodule.span_eq] at hspan
  obtain ⟨b, hbA, hsb, hAb, hb⟩ := exists_linearIndepOn_id_extension (K := F2)
    (t := (C.C_Z.dual : Set (ι → F2))) hs (hsC.trans C.orth)
  have hspanb : Submodule.span F2 b = C.C_Z.dual :=
    le_antisymm (Submodule.span_le.2 hbA) (fun v hv ↦ hAb hv)
  -- the number of encoded qubits is `|b \ s|`
  have hcard : Nat.card ↥(b \ s) = C.toStabCode.numLogical := by
    have h1 := finrank_span_set_eq_ncard hb
    have h2 := finrank_span_set_eq_ncard hs
    rw [hspanb] at h1
    rw [hspan] at h2
    have h3 := Set.ncard_sdiff hsb (Set.toFinite s)
    have h4 := LinearCode.finrank_dual_add_finrank C.C_Z
    have h5 := C.numLogical_toStabCode_add
    have h6 : s.ncard ≤ b.ncard := Set.ncard_le_ncard hsb (Set.toFinite b)
    rw [Nat.card_coe_set_eq, h3]
    omega
  let e : Fin C.toStabCode.numLogical ≃ ↥(b \ s) := (Finite.equivFinOfCardEq hcard).symm
  -- the dual words, one for each element of `b \ s`
  have hb' : LinearIndependent F2 ((↑) : b → ι → F2) := hb
  have hdual : ∀ j : ↥(b \ s), ∃ w : ι → F2,
      ∀ v ∈ b, w ⬝ᵥ v = if v = (j : ι → F2) then 1 else 0 := by
    intro j
    obtain ⟨f, hf⟩ := LinearMap.BilinForm.exists_dual_apply_eq _ hb'
      (fun v ↦ if (v : ι → F2) = (j : ι → F2) then 1 else 0)
    refine ⟨fun k ↦ f (Pi.single k 1), fun v hv ↦ ?_⟩
    rw [← hf ⟨v, hv⟩, LinearCode.dual_apply_eq_sum f v]
    rfl
  choose w hw using hdual
  refine ⟨fun j ↦ (e j : ι → F2), fun j ↦ w (e j), fun j ↦ hbA (e j).property.1, fun j ↦ ?_,
    fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [LinearCode.mem_dual]
    intro c hc
    rw [← hspan] at hc
    rw [dotProduct_comm]
    have hker : s ⊆ LinearMap.ker (dotProductBilin F2 F2 (w (e j))) := by
      intro v hv
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change w (e j) ⬝ᵥ v = 0
      rw [hw _ v (hsb hv), ite_eq_right_iff]
      rintro rfl
      exact absurd hv (e j).property.2
    exact (Submodule.span_le.2 hker) hc
  · rw [hw _ _ (e j).property.1]
    simp
  · rw [hw _ _ (e j).property.1, ite_eq_right_iff]
    intro h
    exact absurd (e.injective (Subtype.ext h.symm)) hij

/-- **Trivedi, NAT3045 (2026), Part 2, §2.4.** Every CSS code has a logical frame whose logical
`X` operators are products of Pauli `X`'s and whose logical `Z` operators are products of Pauli
`Z`'s. -/
theorem exists_cssLogicalFrame (C : CSSCode ι) :
    ∃ L : C.toStabCode.LogicalFrame (Fin C.toStabCode.numLogical),
      (∀ j, ∃ x, L.xbar j = Pauli.ofX x) ∧ ∀ j, ∃ z, L.zbar j = Pauli.ofZ z := by
  obtain ⟨x, z, hx, hz, hself, hne⟩ := C.exists_logicalVectors
  exact ⟨C.logicalFrameOfVectors x z hx hz hself hne (Fintype.card_fin _),
    fun j ↦ ⟨x j, rfl⟩, fun j ↦ ⟨z j, rfl⟩⟩

/-! ### Codewords in the Hadamard basis -/

section Hadamard

variable [DecidableEq ι]

/-- The transversal Hadamard gate maps the code space of the dual CSS code onto the code space
of `C`. -/
theorem map_codeSpace_dual_transversalH (C : CSSCode ι) :
    C.dual.toStabCode.codeSpace.map (Clifford.transversalH ι).mulVecLin =
      C.toStabCode.codeSpace := by
  conv_lhs => rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq
    Clifford.transversalH_mem_unitaryGroup (PauliAut.transversalH ι)
    Clifford.transversalH_mul_toMatrix]
  change (C.dual.toStabCode.mapAut (PauliAut.transversalH ι)).codeSpace = _
  rw [mapAut_transversalH, dual_dual]

/-- **Trivedi, NAT3045 (2026), Part 2, §2.2 (Hadamard basis).** For `c` in the notes' `C_X`
(the library's `C.C_X.dual`), the state `|ϕ_c⟩ = ∑_{h ∈ C_Z⊥} H^{⊗n} |c + h⟩`, the transversal
Hadamard image of the coset state of the dual code, lies in the code space. -/
theorem transversalH_mulVec_cosetState_mem_codeSpace (C : CSSCode ι) {u : ι → F2}
    (hu : u ∈ C.C_X.dual) :
    Clifford.transversalH ι *ᵥ C.dual.cosetState u ∈ C.toStabCode.codeSpace := by
  rw [← C.map_codeSpace_dual_transversalH]
  exact ⟨_, cosetState_mem_codeSpace (C := C.dual) hu, rfl⟩

/-- **Trivedi, NAT3045 (2026), Part 2, §2.2 (Hadamard basis).** The Hadamard-basis codewords of
two different cosets of `C_Z` are orthogonal. -/
theorem star_transversalH_cosetState_dotProduct_eq_zero (C : CSSCode ι) {u v : ι → F2}
    (h : u - v ∉ C.C_Z) :
    star (Clifford.transversalH ι *ᵥ C.dual.cosetState u) ⬝ᵥ
      (Clifford.transversalH ι *ᵥ C.dual.cosetState v) = 0 := by
  have hU := Clifford.transversalH_mem_unitaryGroup (ι := ι)
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.1 hU, Matrix.one_mulVec]
  exact star_cosetState_dotProduct_eq_zero (C := C.dual) h

/-- **Trivedi, NAT3045 (2026), Part 2, §2.2 (Hadamard basis).** The Hadamard-basis codewords
`|ϕ_c⟩`, for `c` in the notes' `C_X`, span the code space. -/
theorem span_transversalH_cosetState_eq_codeSpace (C : CSSCode ι) :
    Submodule.span ℂ ((fun u ↦ Clifford.transversalH ι *ᵥ C.dual.cosetState u) ''
      (C.C_X.dual : Set (ι → F2))) = C.toStabCode.codeSpace := by
  rw [← C.map_codeSpace_dual_transversalH, ← span_cosetState_eq_codeSpace (C := C.dual),
    Submodule.map_span, Set.image_image]
  rfl

end Hadamard

end CSSCode

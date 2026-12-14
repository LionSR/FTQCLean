/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PermutationGadgets
import FTQCLean.Stabilizer.Hilbert.Encoder

/-!
# The logical Clifford operation of a Clifford gadget; transversal gates on CSS codes

**Section 11.2.3.** A Clifford unitary `U` whose action `φ` on the Pauli group preserves the
stabilizer `S` (`S.mapAut φ = S`, Theorem 11.3) maps the normalizer `N(S)` to itself and therefore
permutes the cosets `N(S)/S`, which form the logical Pauli group. With a logical frame `L` of `S`,
this permutation is a phase-fixing automorphism of the Pauli group of the encoded qubits,
`L.autLogical φ`, characterized by `φ (P̄) ∈ (autLogical φ P)‾ · S` ("determining the encoded
gate for a Clifford gadget"). It generalizes the logical action
`StabCode.LogicalFrame.permLogical` of a permutation gadget (Section 11.5.2). On the Hilbert
space the gadget performs a logical Clifford unitary `V = E† U E` for the encoder `E` of the frame:
`U E = E V`, and `V` acts on the logical Pauli group by `L.autLogical φ`.

The file also records the complex conjugate `U*` of a Clifford operation (the logical action of
a transversal Clifford on the 7-qubit code, Section 11.3), Theorem 11.3 as an equivalence, the
transversal SWAP of two blocks (Section 15.2), the necessary and sufficient conditions for
transversal `H` and `R_{π/4}` on CSS codes with the phase-flip fix-up gadget (Section 11.4), and
the Hadamard transform of CSS coset states (eqs. (5.8)–(5.13)).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 5.1.3 (eqs. (5.8)–(5.13)), 11.2.1–11.2.3 (Theorem 11.3), 11.3, 11.4 and 15.2.

## Main definitions

* `StabCode.LogicalFrame.autLogical`: the logical Clifford operation of a gadget, as an element
  of `PauliAut` of the logical qubits.
* `Pauli.starMulEquiv`: complex conjugation of Pauli operators, `i^a X^x Z^z ↦ i^{-a} X^x Z^z`.
* `PauliAut.complexConj`: the action `P ↦ (φ (P*))*` of the complex conjugate of a Clifford.
* `Clifford.conj`: the entrywise complex conjugate of a Clifford unitary.
* `Matrix.swapOp`: the SWAP of two registers.
* `CSSCode.bitFlip2`: the two-qubit bit-flip code (counterexample).

## Main statements

* `Clifford.map_codeSpace_eq_iff`: Theorem 11.3 — a Clifford unitary maps the code space onto
  itself iff its action on the Pauli group preserves the stabilizer.
* `StabCode.mapAut_inner_eq_iff`: a Pauli operator is a gadget iff it lies in `N(S)`.
* `StabCode.LogicalFrame.toHom_autLogical_inv_mul_mem`,
  `StabCode.LogicalFrame.autLogical_eq_of_inv_mul_mem`: the defining property of `autLogical`.
* `StabCode.LogicalFrame.autLogical_mul`, `StabCode.LogicalFrame.autLogical_inner`,
  `StabCode.LogicalFrame.autLogical_perm`: composition of gadgets, Pauli gadgets, permutation
  gadgets (`autLogical` agrees with `permLogical`).
* `StabCode.LogicalFrame.exists_clifford_mul_encoderMatrix`: **the induced logical Clifford is
  the action on the code space** — `U E = E V` with `conjAut V = L.autLogical (conjAut U)`.
* `Pauli.toMatrix_starMulEquiv`, `Clifford.conjAut_conj`: `U*` is a Clifford unitary acting by
  `PauliAut.complexConj`.
* `Matrix.swapOp_mul_kronecker_self`, `StabCode.reindex_blockPower`: transversal SWAP is the
  logical SWAP for every code.
* `CSSCode.mapAut_transversalH_eq_iff`, `CSSCode.map_codeSpace_transversalH_iff`: `H^⊗n` is a
  gadget iff `C_X = C_Z`.
* `CSSCode.mapAut_transversalS_eq_iff`, `CSSCode.map_codeSpace_transversalS_iff`:
  `R_{π/4}^⊗n` is a gadget iff `C_X ≤ C_Z` and `C_X` is doubly even (book erratum: the book
  requires `C_X = C_Z`; `CSSCode.mapAut_transversalS_bitFlip2` is a counterexample).
* `CSSCode.IsSelfDual.exists_mapAut_inner_mul_transversalS`: for a self-dual CSS code,
  `R_{π/4}^⊗n` followed by phase flips `Z^{z₀}` is a gadget.
* `CSSCode.sum_neg_one_pow_dotProduct` (eq. (5.11)), `CSSCode.transversalH_mulVec_cosetState`
  (eqs. (5.8)–(5.11)), `CSSCode.transversalH_mulVec_cosetState_eq_sum` (eqs. (5.12)–(5.13)).
-/

open Matrix

namespace StabCode

open Pauli

variable {ι lam : Type*} [Fintype ι] [Fintype lam]

/-! ### Clifford gadgets: Theorem 11.3 and Pauli gadgets -/

/-- Composition of gadgets acts on stabilizers as the composition of the actions. -/
private theorem mapAut_mul_aux (φ ψ : PauliAut ι) (S : StabCode ι) :
    S.mapAut (φ * ψ) = (S.mapAut ψ).mapAut φ := by
  ext P
  simp [_root_.mul_inv_rev]

/-- A product of two gadgets is a gadget (Gottesman, Proposition 11.2, for Clifford gadgets). -/
theorem mapAut_mul_of_eq {S : StabCode ι} {φ ψ : PauliAut ι} (hφ : S.mapAut φ = S)
    (hψ : S.mapAut ψ = S) : S.mapAut (φ * ψ) = S := by
  rw [mapAut_mul_aux, hψ, hφ]

/-- The inverse of a gadget is a gadget. -/
theorem mapAut_inv_of_eq {S : StabCode ι} {φ : PauliAut ι} (hφ : S.mapAut φ = S) :
    S.mapAut φ⁻¹ = S := by
  conv_lhs => rw [← hφ]
  rw [← mapAut_mul_aux, inv_mul_cancel]
  ext P
  simp

/-- An automorphism that preserves the stabilizer maps its elements to elements. -/
theorem apply_mem_iff_of_mapAut_eq {S : StabCode ι} {φ : PauliAut ι} (hφ : S.mapAut φ = S)
    {P : Pauli ι} : φ P ∈ S ↔ P ∈ S := by
  conv_lhs => rw [← hφ]
  rw [mem_mapAut, PauliAut.inv_apply_apply]

/-- An automorphism that preserves the stabilizer preserves the normalizer: a Clifford gadget
maps logical operators to logical operators (Gottesman, Section 11.2.3). -/
theorem apply_mem_normalizer_iff_of_mapAut_eq {S : StabCode ι} {φ : PauliAut ι}
    (hφ : S.mapAut φ = S) {P : Pauli ι} : φ P ∈ S.normalizer ↔ P ∈ S.normalizer := by
  simp only [mem_normalizer]
  constructor
  · intro h Q hQ
    exact φ.commute_apply.1 (h _ ((apply_mem_iff_of_mapAut_eq hφ).2 hQ))
  · intro h Q hQ
    have hQ' : φ⁻¹ Q ∈ S := (apply_mem_iff_of_mapAut_eq (mapAut_inv_of_eq hφ)).2 hQ
    have := φ.commute_apply.2 (h _ hQ')
    rwa [PauliAut.apply_inv_apply] at this

/-- **A Pauli operator is a gadget iff it lies in the normalizer** (Gottesman, Section 11.2.1):
conjugation by `N` preserves the stabilizer exactly when `N` commutes with it. -/
theorem mapAut_inner_eq_iff {S : StabCode ι} {N : Pauli ι} :
    S.mapAut (PauliAut.inner N) = S ↔ N ∈ S.normalizer := by
  constructor
  · intro h Q hQ
    by_contra hc
    have hQ' : PauliAut.inner N Q ∈ S := (apply_mem_iff_of_mapAut_eq h).2 hQ
    rw [PauliAut.inner_apply_of_not_commute (fun h' => hc h'.symm)] at hQ'
    have h1 : -Q * Q⁻¹ = -1 := by
      rw [GenPauli.neg_eq_scalar_mul, mul_assoc, mul_inv_cancel, mul_one,
        GenPauli.neg_one_eq_scalar]
    exact S.neg_one_notMem' (h1 ▸ mul_mem hQ' (inv_mem hQ))
  · intro h
    have hc : ∀ Q ∈ S, PauliAut.inner N Q = Q := fun Q hQ =>
      PauliAut.inner_apply_of_commute (mem_normalizer.1 h Q hQ).symm
    ext P
    rw [mem_mapAut]
    constructor
    · intro hP
      have h2 := hc _ hP
      rw [PauliAut.apply_inv_apply] at h2
      rw [h2]
      exact hP
    · intro hP
      have h2 : (PauliAut.inner N)⁻¹ P = P :=
        (PauliAut.inner N).injective (by rw [PauliAut.apply_inv_apply, hc P hP])
      rw [h2]
      exact hP

/-! ### The induced logical Clifford operation (Section 11.2.3) -/

namespace LogicalFrame

variable {S : StabCode ι} [DecidableEq lam] (L : S.LogicalFrame lam) {φ : PauliAut ι}

/-- The logical operation of a gadget `φ`, as a homomorphism: the logical Pauli operator `P` is
sent to the logical class of `φ (P̄)`. -/
noncomputable def autLogicalHom (hφ : S.mapAut φ = S) : Pauli lam →* Pauli lam :=
  L.logicalHom.comp
    (((PauliAut.toMulAut φ).toMonoidHom.comp L.toHom).codRestrict S.normalizer
      fun P => (apply_mem_normalizer_iff_of_mapAut_eq hφ).2 (L.toHom_mem_normalizer P))

theorem autLogicalHom_apply (hφ : S.mapAut φ = S) (P : Pauli lam) :
    L.autLogicalHom hφ P =
      L.logicalHom ⟨φ (L.toHom P),
        (apply_mem_normalizer_iff_of_mapAut_eq hφ).2 (L.toHom_mem_normalizer P)⟩ :=
  rfl

theorem toHom_autLogicalHom_inv_mul_mem (hφ : S.mapAut φ = S) (P : Pauli lam) :
    (L.toHom (L.autLogicalHom hφ P))⁻¹ * φ (L.toHom P) ∈ S :=
  L.toHom_logicalHom_inv_mul_mem _

/-- The logical operation of a gadget is determined by its defining property: if
`φ (P̄) ∈ P̄' · S`, then the gadget performs `P ↦ P'`. -/
theorem autLogicalHom_eq_of_inv_mul_mem (hφ : S.mapAut φ = S) {P P' : Pauli lam}
    (h : (L.toHom P')⁻¹ * φ (L.toHom P) ∈ S) : L.autLogicalHom hφ P = P' :=
  (L.existsUnique_toHom_inv_mul_mem
      ((apply_mem_normalizer_iff_of_mapAut_eq hφ).2 (L.toHom_mem_normalizer P))).unique
    (L.toHom_autLogicalHom_inv_mul_mem hφ P) h

theorem autLogicalHom_scalar (hφ : S.mapAut φ = S) (a : ZMod 4) :
    L.autLogicalHom hφ (scalar a) = scalar a := by
  refine L.autLogicalHom_eq_of_inv_mul_mem hφ ?_
  rw [toHom_scalar, PauliAut.apply_scalar, inv_mul_cancel]
  exact one_mem S

theorem autLogicalHom_injective (hφ : S.mapAut φ = S) :
    Function.Injective (L.autLogicalHom hφ) := by
  refine (injective_iff_map_eq_one _).2 fun P hP => ?_
  rw [autLogicalHom_apply, logicalHom_eq_one_iff] at hP
  exact L.toHom_mem_iff.1 ((apply_mem_iff_of_mapAut_eq hφ).1 hP)

/-- **The logical Clifford operation of a Clifford gadget** (Gottesman, Section 11.2.3): a
phase-fixing automorphism `φ` of the Pauli group that preserves the stabilizer permutes the
cosets of the stabilizer in its normalizer, that is, the logical Pauli operators. Read through
the logical frame `L`, this is a phase-fixing automorphism of the Pauli group of the encoded
qubits: a logical Clifford operation (modulo global phase). It generalizes
`StabCode.LogicalFrame.permLogical` (`StabCode.LogicalFrame.autLogical_perm`). -/
noncomputable def autLogical (hφ : S.mapAut φ = S) : PauliAut lam :=
  PauliAut.mk
    (MulEquiv.ofBijective (L.autLogicalHom hφ)
      (Finite.injective_iff_bijective.1 (L.autLogicalHom_injective hφ)))
    (L.autLogicalHom_scalar hφ)

@[simp] theorem autLogical_apply (hφ : S.mapAut φ = S) (P : Pauli lam) :
    L.autLogical hφ P = L.autLogicalHom hφ P :=
  rfl

/-- The defining property of the logical operation: the gadget carries the logical operator `P̄`
to the logical operator of `autLogical φ P` times an element of the stabilizer. -/
theorem toHom_autLogical_inv_mul_mem (hφ : S.mapAut φ = S) (P : Pauli lam) :
    (L.toHom (L.autLogical hφ P))⁻¹ * φ (L.toHom P) ∈ S :=
  L.toHom_autLogicalHom_inv_mul_mem hφ P

/-- The logical operation of a gadget is characterized by its action on logical operators up to
the stabilizer. -/
theorem autLogical_eq_of_inv_mul_mem (hφ : S.mapAut φ = S) {P P' : Pauli lam}
    (h : (L.toHom P')⁻¹ * φ (L.toHom P) ∈ S) : L.autLogical hφ P = P' :=
  L.autLogicalHom_eq_of_inv_mul_mem hφ h

/-- If the gadget maps `P̄` to `P̄' · M` with `M ∈ S`, it performs `P ↦ P'`. -/
theorem autLogical_eq_of_apply_eq (hφ : S.mapAut φ = S) {P P' : Pauli lam} {M : Pauli ι}
    (hM : M ∈ S) (h : φ (L.toHom P) = L.toHom P' * M) : L.autLogical hφ P = P' := by
  refine L.autLogical_eq_of_inv_mul_mem hφ ?_
  rwa [h, inv_mul_cancel_left]

/-- Two gadgets with the same logical operation determine the same logical Clifford, so it is
enough to know the images of the logical `X` and `Z` operators. -/
theorem autLogical_ext (hφ : S.mapAut φ = S) {ψ : PauliAut lam}
    (hX : ∀ j, (L.toHom (ψ (X j)))⁻¹ * φ (L.xbar j) ∈ S)
    (hZ : ∀ j, (L.toHom (ψ (Z j)))⁻¹ * φ (L.zbar j) ∈ S) : L.autLogical hφ = ψ :=
  PauliAut.ext_gen (fun j => L.autLogical_eq_of_inv_mul_mem hφ (by rw [toHom_X]; exact hX j))
    (fun j => L.autLogical_eq_of_inv_mul_mem hφ (by rw [toHom_Z]; exact hZ j))

/-- The logical operation depends only on the gadget, not on the proof that it preserves the
stabilizer. -/
theorem autLogical_congr {ψ : PauliAut ι} (e : φ = ψ) (hφ : S.mapAut φ = S)
    (hψ : S.mapAut ψ = S) : L.autLogical hφ = L.autLogical hψ := by
  subst e
  rfl

/-- The identity gadget performs the logical identity. -/
@[simp] theorem autLogical_one (h : S.mapAut 1 = S) : L.autLogical h = 1 :=
  PauliAut.ext fun P => L.autLogical_eq_of_inv_mul_mem h (by simp)

/-- **Composition of gadgets** (Gottesman, Proposition 11.2): the logical operation of a product
of gadgets is the product of their logical operations. -/
theorem autLogical_mul {ψ : PauliAut ι} (hφ : S.mapAut φ = S) (hψ : S.mapAut ψ = S)
    (h : S.mapAut (φ * ψ) = S) :
    L.autLogical h = L.autLogical hφ * L.autLogical hψ := by
  refine PauliAut.ext fun P => L.autLogical_eq_of_inv_mul_mem h ?_
  set Q := L.autLogical hψ P
  have h1 := L.toHom_autLogical_inv_mul_mem hψ P
  have h2 := L.toHom_autLogical_inv_mul_mem hφ Q
  have h3 : φ ((L.toHom Q)⁻¹ * ψ (L.toHom P)) ∈ S := (apply_mem_iff_of_mapAut_eq hφ).2 h1
  have key : (L.toHom ((L.autLogical hφ * L.autLogical hψ) P))⁻¹ * (φ * ψ) (L.toHom P) =
      ((L.toHom (L.autLogical hφ Q))⁻¹ * φ (L.toHom Q)) *
        φ ((L.toHom Q)⁻¹ * ψ (L.toHom P)) := by
    rw [PauliAut.mul_apply, PauliAut.mul_apply, map_mul φ, map_inv φ, mul_assoc,
      mul_inv_cancel_left]
  rw [key]
  exact mul_mem h2 h3

/-- **Pauli gadgets** (Gottesman, Section 11.2.1): an element `N` of the normalizer, used as a
gadget, performs conjugation by the logical Pauli operator it represents. -/
theorem autLogical_inner {N : Pauli ι} (hN : N ∈ S.normalizer)
    (h : S.mapAut (PauliAut.inner N) = S) :
    L.autLogical h = PauliAut.inner (L.logicalHom ⟨N, hN⟩) := by
  refine PauliAut.ext fun P => L.autLogical_eq_of_inv_mul_mem h ?_
  set T := L.toHom (L.logicalHom ⟨N, hN⟩)
  have hs : T⁻¹ * N ∈ S := L.toHom_logicalHom_inv_mul_mem ⟨N, hN⟩
  have hcomm : Commute (T⁻¹ * N) (L.toHom P) := mem_normalizer.1 (L.toHom_mem_normalizer P) _ hs
  have key : PauliAut.inner N (L.toHom P) =
      L.toHom (PauliAut.inner (L.logicalHom ⟨N, hN⟩) P) := by
    rw [PauliAut.inner_apply, PauliAut.inner_apply, map_mul, map_mul, map_inv]
    change N * L.toHom P * N⁻¹ = T * L.toHom P * T⁻¹
    have hN' : N = T * (T⁻¹ * N) := by rw [mul_inv_cancel_left]
    rw [hN']
    generalize T⁻¹ * N = A at hcomm ⊢
    rw [_root_.mul_inv_rev, mul_assoc T A, hcomm.eq]
    simp only [mul_assoc, mul_inv_cancel_left]
  rw [key, inv_mul_cancel]
  exact one_mem S

omit [DecidableEq lam] in
/-- A permutation of the qubits preserves the stabilizer, as a gadget, exactly when it does as
a relabelling of the qubits. -/
theorem _root_.StabCode.mapAut_perm (σ : Equiv.Perm ι) :
    S.mapAut (PauliAut.perm σ) = S.reindex σ := by
  ext P
  rw [mem_mapAut, mem_reindex]
  have h : (PauliAut.perm σ)⁻¹ P = (GenPauli.reindex σ).symm P :=
    (PauliAut.perm σ).injective (by
      rw [PauliAut.apply_inv_apply, PauliAut.perm_apply, MulEquiv.apply_symm_apply])
  rw [h]

/-- **Permutation gadgets** (Gottesman, Section 11.5.2): the logical operation of a permutation
of the qubits, as a Clifford gadget, is the logical operation `permLogical` of
`FTQCLean.FT.PermutationGadgets`. -/
theorem autLogical_perm {σ : Equiv.Perm ι} (hσ : S.reindex σ = S)
    (h : S.mapAut (PauliAut.perm σ) = S) (P : Pauli lam) :
    L.autLogical h P = L.permLogical hσ P := by
  refine L.autLogical_eq_of_inv_mul_mem h ?_
  rw [PauliAut.perm_apply]
  exact L.toHom_permLogical_inv_mul_mem hσ P

end LogicalFrame

end StabCode

/-! ### Theorem 11.3 and the logical Clifford on the code space -/

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 11.3** (Gottesman, p. 182): a Clifford unitary `U` maps the code space of a
stabilizer code onto itself iff `U S U† = S`. -/
theorem map_codeSpace_eq_iff (U : Clifford ι) (S : StabCode ι) :
    S.codeSpace.map
        ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).mulVecLin =
      S.codeSpace ↔ S.mapAut (conjAut U) = S := by
  rw [map_codeSpace]
  exact StabCode.codeSpace_injective.eq_iff

/-- A Clifford unitary intertwines the matrix of `P` with the matrix of its image. -/
theorem mul_toMatrix (U : Clifford ι) (P : Pauli ι) :
    ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix P =
      toMatrix (conjAut U P) * ((U : Matrix.unitaryGroup (ι → F2) ℂ) :
        Matrix (ι → F2) (ι → F2) ℂ) := by
  rw [toMatrix_conjAut, Matrix.mul_assoc, Matrix.mul_assoc, conjTranspose_mul_self,
    Matrix.mul_one]

end Clifford

namespace StabCode.LogicalFrame

open Pauli

variable {ι lam : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (L : S.LogicalFrame lam)

/-- The encoder followed by its adjoint fixes the code space. -/
theorem encoderMatrix_mul_conjTranspose_mulVec (z : L.ZeroState) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ S.codeSpace) : (L.encoderMatrix z * (L.encoderMatrix z)ᴴ) *ᵥ ψ = ψ := by
  rw [← L.range_encoderMatrix z] at hψ
  obtain ⟨w, rfl⟩ := hψ
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    L.conjTranspose_encoderMatrix_mul_self z, Matrix.mul_one]

/-- **The encoded gate of a Clifford gadget is a logical Clifford unitary** (Gottesman,
Section 11.2.3): if the Clifford unitary `U` preserves the stabilizer, then on the code space it
acts as a Clifford unitary `V` of the encoded qubits, `U E = E V` for the encoder `E` of the
logical frame, and the action of `V` on the logical Pauli group is the induced logical operation
`L.autLogical`. (The unitary `V` is `E† U E`.) -/
theorem exists_clifford_mul_encoderMatrix (z : L.ZeroState) (U : Clifford ι)
    (hU : S.mapAut (Clifford.conjAut U) = S) :
    ∃ V : Clifford lam, Clifford.conjAut V = L.autLogical hU ∧
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) * L.encoderMatrix z =
        L.encoderMatrix z *
          ((V : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ) := by
  set E := L.encoderMatrix z with hEdef
  set Um := ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) with hUm
  set W := Eᴴ * Um * E with hWdef
  have hEE : Eᴴ * E = 1 := L.conjTranspose_encoderMatrix_mul_self z
  have hmap := (Clifford.map_codeSpace_eq_iff U S).2 hU
  have hUE : E * W = Um * E := by
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun v => ?_
    simp only [Matrix.mulVecLin_apply]
    have hmem : Um *ᵥ (E *ᵥ v) ∈ S.codeSpace := by
      rw [← hmap]
      refine Submodule.mem_map_of_mem ?_
      rw [← L.range_encoderMatrix z]
      exact LinearMap.mem_range_self _ v
    have h := L.encoderMatrix_mul_conjTranspose_mulVec z hmem
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    have h2 : (E * W) *ᵥ v = (E * Eᴴ * Um * E) *ᵥ v := by
      rw [hWdef]
      simp only [Matrix.mul_assoc]
    rw [h2]
    exact h.trans (Matrix.mulVec_mulVec _ _ _)
  have hWW : Wᴴ * W = 1 := by
    have hUU : Umᴴ * Um = 1 := Clifford.conjTranspose_mul_self _
    calc Wᴴ * W = Eᴴ * Umᴴ * (E * W) := by
          rw [hWdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hUE, Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ, hUU, Matrix.one_mul, hEE]
  have hWu : W ∈ Matrix.unitaryGroup (lam → F2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    exact hWW
  have hconj : ∀ P : Pauli lam, W * toMatrix P = toMatrix (L.autLogical hU P) * W := by
    intro P
    have hN : Clifford.conjAut U (L.toHom P) ∈ S.normalizer :=
      (apply_mem_normalizer_iff_of_mapAut_eq hU).2 (L.toHom_mem_normalizer P)
    have key : E * (W * toMatrix P) = E * (toMatrix (L.autLogical hU P) * W) := by
      calc E * (W * toMatrix P) = Um * (toMatrix (L.toHom P) * E) := by
            rw [← Matrix.mul_assoc, hUE, L.toMatrix_toHom_mul_encoderMatrix z, Matrix.mul_assoc]
        _ = toMatrix (Clifford.conjAut U (L.toHom P)) * (E * W) := by
            rw [← Matrix.mul_assoc, Clifford.mul_toMatrix, hUE, Matrix.mul_assoc]
        _ = E * (toMatrix (L.autLogical hU P) * W) := by
            rw [← Matrix.mul_assoc, L.toMatrix_mul_encoderMatrix z ⟨_, hN⟩, Matrix.mul_assoc]
            rfl
    have := congrArg (fun A => Eᴴ * A) key
    simpa only [← Matrix.mul_assoc, hEE, Matrix.one_mul] using this
  obtain ⟨hC, hV⟩ := Clifford.exists_conjAut_eq_of_forall_mul_eq hWu (L.autLogical hU) hconj
  exact ⟨⟨⟨W, hWu⟩, hC⟩, hV, hUE.symm⟩

end StabCode.LogicalFrame

/-! ### The complex conjugate of a Clifford operation -/

namespace Pauli

variable {ι : Type*} [Fintype ι]

/-- Complex conjugation of Pauli operators: `i^a X^x Z^z ↦ i^{-a} X^x Z^z`, since `X` and `Z`
are real matrices. It is an automorphism of the Pauli group that does not fix the phases. -/
def starMulEquiv : Pauli ι ≃* Pauli ι where
  toFun P := ⟨P.x, P.z, -P.phase⟩
  invFun P := ⟨P.x, P.z, -P.phase⟩
  left_inv P := by ext1 <;> simp
  right_inv P := by ext1 <;> simp
  map_mul' P Q := by
    ext1
    · rfl
    · rfl
    · change -(P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x)) =
        -P.phase + -Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x)
      rw [neg_add, neg_add, F2.neg_toPhase]

@[simp] theorem starMulEquiv_x (P : Pauli ι) : (starMulEquiv P).x = P.x := rfl

@[simp] theorem starMulEquiv_z (P : Pauli ι) : (starMulEquiv P).z = P.z := rfl

@[simp] theorem starMulEquiv_phase (P : Pauli ι) : (starMulEquiv P).phase = -P.phase := rfl

@[simp] theorem starMulEquiv_starMulEquiv (P : Pauli ι) : starMulEquiv (starMulEquiv P) = P := by
  ext1 <;> simp

@[simp] theorem starMulEquiv_scalar (a : ZMod 4) :
    starMulEquiv (scalar a : Pauli ι) = scalar (-a) := rfl

@[simp] theorem starMulEquiv_X [DecidableEq ι] (j : ι) : starMulEquiv (X j : Pauli ι) = X j := by
  ext1 <;> simp

@[simp] theorem starMulEquiv_Z [DecidableEq ι] (j : ι) : starMulEquiv (Z j : Pauli ι) = Z j := by
  ext1 <;> simp

/-- `i ^ (-a) = (i*) ^ a` for exponents in `ZMod 4`. -/
theorem I_pow_val_neg (a : ZMod 4) :
    Complex.I ^ (-a).val = starRingEnd ℂ Complex.I ^ a.val := by
  rw [Complex.conj_I]
  have h : ∀ b : ZMod 4, ((-b).val = 0 ∧ b.val = 0) ∨ ((-b).val = 3 ∧ b.val = 1) ∨
      ((-b).val = 2 ∧ b.val = 2) ∨ ((-b).val = 1 ∧ b.val = 3) := by decide
  rcases h a with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
    simp [pow_succ]

variable [DecidableEq ι]

/-- The matrix of the complex conjugate of a Pauli operator is the entrywise complex conjugate
of its matrix. -/
theorem toMatrix_starMulEquiv (P : Pauli ι) :
    toMatrix (starMulEquiv P) = (toMatrix P).map (starRingEnd ℂ) := by
  ext t s
  rw [toMatrix_apply, Matrix.map_apply, toMatrix_apply]
  simp only [starMulEquiv_x, starMulEquiv_z, starMulEquiv_phase]
  by_cases h : t = s + P.x
  · simp [h, I_pow_val_neg]
  · simp [h]

end Pauli

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι]

/-- The action on the Pauli group of the complex conjugate `U*` of a Clifford operation `U` with
action `φ`: `P ↦ (φ (P*))*`. -/
def complexConj : PauliAut ι →* PauliAut ι where
  toFun φ := mk (starMulEquiv.trans ((toMulAut φ).trans starMulEquiv)) fun k => by
    simp [MulEquiv.trans_apply]
  map_one' := by
    refine ext fun P => ?_
    simp [MulEquiv.trans_apply]
  map_mul' φ ψ := by
    refine ext fun P => ?_
    simp [MulEquiv.trans_apply]

@[simp] theorem complexConj_apply (φ : PauliAut ι) (P : Pauli ι) :
    complexConj φ P = starMulEquiv (φ (starMulEquiv P)) :=
  rfl

/-- Complex conjugation is an involution on Clifford operations. -/
@[simp] theorem complexConj_complexConj (φ : PauliAut ι) : complexConj (complexConj φ) = φ :=
  ext fun P => by simp

/-- A Clifford operation that fixes all real Pauli operators `X^x Z^z` up to the same images as
its conjugate is equal to its conjugate; in particular the conjugate of the Hadamard gate and of
the CNOT gate are themselves, while the conjugate of `R_{π/4}` is `R_{π/4}† = R_{-π/4}`. -/
theorem complexConj_eq_iff [DecidableEq ι] {φ : PauliAut ι} :
    complexConj φ = φ ↔ ∀ j, starMulEquiv (φ (X j)) = φ (X j) ∧
      starMulEquiv (φ (Z j)) = φ (Z j) := by
  constructor
  · intro h j
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [← h]
      simp
    · conv_rhs => rw [← h]
      simp
  · intro h
    exact ext_gen (fun j => by simp [(h j).1]) (fun j => by simp [(h j).2])

end PauliAut

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem map_star_mem_unitaryGroup (U : Clifford ι) :
    ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).map (starRingEnd ℂ) ∈
      Matrix.unitaryGroup (ι → F2) ℂ := by
  set Um := ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)
  rw [Matrix.mem_unitaryGroup_iff']
  have h : star (Um.map (starRingEnd ℂ)) = (star Um).map (starRingEnd ℂ) := by
    ext a b
    simp [Matrix.star_apply]
  rw [h, ← Matrix.map_mul, Matrix.star_eq_conjTranspose, conjTranspose_mul_self]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem map_star_mul_toMatrix (U : Clifford ι) (P : Pauli ι) :
    ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).map (starRingEnd ℂ) *
        toMatrix P =
      toMatrix (PauliAut.complexConj (conjAut U) P) *
        ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).map
          (starRingEnd ℂ) := by
  have h := congrArg (fun A => A.map (starRingEnd ℂ)) (mul_toMatrix U (starMulEquiv P))
  simp only [Matrix.map_mul, ← toMatrix_starMulEquiv, starMulEquiv_starMulEquiv] at h
  rw [h, PauliAut.complexConj_apply]

/-- The complex conjugate `U*` of a Clifford unitary (entrywise conjugation in the computational
basis). It is a Clifford unitary (`Clifford.conjAut_conj`). -/
noncomputable def conj (U : Clifford ι) : Clifford ι :=
  ⟨⟨_, map_star_mem_unitaryGroup U⟩,
    (exists_conjAut_eq_of_forall_mul_eq (map_star_mem_unitaryGroup U) _
      (map_star_mul_toMatrix U)).1⟩

@[simp] theorem coe_conj (U : Clifford ι) :
    ((conj U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).map (starRingEnd ℂ) :=
  rfl

/-- The complex conjugate of a Clifford unitary acts on the Pauli group by
`PauliAut.complexConj`: `U* P U*† = (U P* U†)*`. -/
theorem conjAut_conj (U : Clifford ι) : conjAut (conj U) = PauliAut.complexConj (conjAut U) :=
  (exists_conjAut_eq_of_forall_mul_eq (map_star_mem_unitaryGroup U) _
    (map_star_mul_toMatrix U)).2

end Clifford

/-! ### Transversal SWAP performs the logical SWAP for every code (Section 15.2) -/

namespace Matrix

open scoped Kronecker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The operator exchanging two registers of the same kind: `|a, b⟩ ↦ |b, a⟩`. For two blocks of
a code it is the transversal SWAP, which swaps every qubit of the first block with the
corresponding qubit of the second block. -/
def swapOp (m : Type*) [DecidableEq m] : Matrix (m × m) (m × m) ℂ :=
  Matrix.of fun a b => if a = b.swap then 1 else 0

/-- The SWAP of two registers intertwines `A ⊗ B` with `B ⊗ A`. -/
theorem swapOp_mul_kronecker (A B : Matrix m n ℂ) :
    swapOp m * (A ⊗ₖ B) = (B ⊗ₖ A) * swapOp n := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Matrix.kroneckerMap_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (a₂, a₁), Finset.sum_eq_single (b₂, b₁)]
  · simp [mul_comm]
  · rintro ⟨c₁, c₂⟩ _ hc
    refine ite_eq_right_iff.2 fun h => absurd ?_ hc
    simp only [Prod.ext_iff, Prod.swap_prod_mk] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp
  · rintro ⟨c₁, c₂⟩ _ hc
    refine ite_eq_right_iff.2 fun h => absurd ?_ hc
    simp only [Prod.ext_iff, Prod.swap_prod_mk] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp

/-- **Transversal SWAP is the logical SWAP for any code** (Gottesman, Section 15.2, p. 282): if
`E` is the encoder of a code (any isometry, not only that of a stabilizer code, and for any
number of encoded qubits), swapping the two blocks of `E ⊗ E` physically is the same as swapping
the two logical registers: `SWAP (E ⊗ E) = (E ⊗ E) SWAP`. -/
theorem swapOp_mul_kronecker_self (E : Matrix m n ℂ) :
    swapOp m * (E ⊗ₖ E) = (E ⊗ₖ E) * swapOp n :=
  swapOp_mul_kronecker E E

end Matrix

namespace StabCode

variable {ι β : Type*} [Fintype ι] [Fintype β]

/-- Permuting the blocks of several blocks of a stabilizer code preserves the block stabilizer:
transversal SWAP of two blocks (and any permutation of blocks) is a permutation gadget for every
stabilizer code (Gottesman, Section 15.2). -/
theorem reindex_blockPower (S : StabCode ι) (τ : Equiv.Perm β) :
    (S.blockPower β).reindex (Equiv.prodCongr τ (Equiv.refl ι)) = S.blockPower β := by
  have key : ∀ τ : Equiv.Perm β, ∀ P ∈ S.blockPower β,
      (GenPauli.reindex (Equiv.prodCongr τ (Equiv.refl ι))).symm P ∈ S.blockPower β := by
    intro τ P hP
    obtain ⟨M, hM, rfl⟩ := mem_blockPower.1 hP
    refine mem_blockPower.2 ⟨M ∘ τ, fun b => hM _, ?_⟩
    ext1
    · funext p; rfl
    · funext p; rfl
    · change ∑ b, (M (τ b)).phase = ∑ b, (M b).phase
      exact Equiv.sum_comp τ (fun b => (M b).phase)
  ext P
  rw [mem_reindex]
  refine ⟨fun h => ?_, key τ P⟩
  have h2 := key τ⁻¹ _ h
  have heq : (GenPauli.reindex (Equiv.prodCongr τ⁻¹ (Equiv.refl ι))).symm
      ((GenPauli.reindex (Equiv.prodCongr τ (Equiv.refl ι))).symm P) = P := by
    ext1
    · funext ⟨b, i⟩
      simp [GenPauli.reindex]
    · funext ⟨b, i⟩
      simp [GenPauli.reindex]
    · rfl
  rwa [heq] at h2

end StabCode

/-! ### Transversal `H` and `R_{π/4}` on CSS codes: necessary and sufficient conditions
(Section 11.4) -/

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- A Clifford operation that maps the stabilizer into itself preserves it: one inclusion is
enough (the stabilizer is finite). -/
theorem mapAut_eq_of_forall_apply_mem {S : StabCode ι} {φ : PauliAut ι}
    (h : ∀ P ∈ S, φ P ∈ S) : S.mapAut φ = S := by
  have hle : (S.mapAut φ).toSubgroup ≤ S.toSubgroup := fun P hP => by
    have := h _ (mem_mapAut.1 hP)
    rwa [PauliAut.apply_inv_apply] at this
  apply toSubgroup_injective
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  change Nat.card S.toSubgroup ≤ Nat.card (S.toSubgroup.map _)
  rw [Subgroup.card_map_of_injective (PauliAut.toMulAut φ).injective]

end StabCode

namespace CSSCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Transversal Hadamard is a gadget iff `C₁ = C₂`** (Gottesman, Section 11.4, p. 187): for a
CSS code, `H^⊗n` preserves the stabilizer exactly when the code is self-dual, `C_X = C_Z`. -/
theorem mapAut_transversalH_eq_iff (C : CSSCode ι) :
    C.toStabCode.mapAut (PauliAut.transversalH ι) = C.toStabCode ↔ C.IsSelfDual := by
  rw [mapAut_transversalH, toStabCode_injective.eq_iff, isSelfDual_iff_dual_eq]

/-- Transversal Hadamard maps the code space of a CSS code onto itself iff `C_X = C_Z`. -/
theorem map_codeSpace_transversalH_iff (C : CSSCode ι) :
    C.toStabCode.codeSpace.map (Clifford.transversalH ι).mulVecLin = C.toStabCode.codeSpace ↔
      C.IsSelfDual := by
  conv_lhs => lhs; rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq Clifford.transversalH_mem_unitaryGroup
    (PauliAut.transversalH ι) Clifford.transversalH_mul_toMatrix]
  change (C.toStabCode.mapAut (PauliAut.transversalH ι)).codeSpace = _ ↔ _
  rw [StabCode.codeSpace_injective.eq_iff, mapAut_transversalH_eq_iff]

/-- **When transversal `R_{π/4}` is a gadget** (Gottesman, Section 11.4, p. 187): for a CSS code,
`R_{π/4}^⊗n` preserves the stabilizer exactly when `C_X ≤ C_Z` and every `X`-stabilizer vector
has weight divisible by `4` (`X^x ↦ i^{|x|} X^x Z^x`).

**Book erratum.** The book states that the condition is `C₁ = C₂` (that is, `C_X = C_Z`) and
`C₁⊥` doubly even. The argument given there only forces `C_X ≤ C_Z`, and `C_X = C_Z` is not
necessary: the bit-flip code `CSSCode.bitFlip2` (no `X`-type stabilizers) is not self-dual, but
transversal `R_{π/4}` preserves it (`CSSCode.mapAut_transversalS_bitFlip2`). -/
theorem mapAut_transversalS_eq_iff (C : CSSCode ι) :
    C.toStabCode.mapAut (PauliAut.transversalS ι) = C.toStabCode ↔
      C.C_X ≤ C.C_Z ∧ C.IsDoublyEven := by
  constructor
  · intro h
    have key : ∀ x ∈ C.C_X, x ∈ C.C_Z ∧ (hammingNorm x : ZMod 4) = 0 := by
      intro x hx
      have hmem : PauliAut.transversalS ι (Pauli.ofX x) ∈ C.toStabCode :=
        (StabCode.apply_mem_iff_of_mapAut_eq h).2 (ofX_mem_toStabCode hx)
      rw [PauliAut.transversalS_ofX, mem_toStabCode] at hmem
      exact ⟨hmem.2.1, hmem.2.2⟩
    exact ⟨fun x hx => (key x hx).1,
      fun x hx => (ZMod.natCast_eq_zero_iff _ _).1 (key x hx).2⟩
  · rintro ⟨hXZ, hDE⟩
    refine StabCode.mapAut_eq_of_forall_apply_mem fun P hP => ?_
    obtain ⟨hx, hz, hph⟩ := mem_toStabCode.1 hP
    rw [PauliAut.transversalS_apply, mem_toStabCode]
    change P.x ∈ C.C_X ∧ P.z + P.x ∈ C.C_Z ∧ P.phase + (hammingNorm P.x : ZMod 4) = 0
    refine ⟨hx, C.C_Z.add_mem hz (hXZ hx), ?_⟩
    rw [hph, zero_add, ZMod.natCast_eq_zero_iff]
    exact hDE _ hx

/-- Transversal `R_{π/4}` maps the code space of a CSS code onto itself iff `C_X ≤ C_Z` and
`C_X` is doubly even. -/
theorem map_codeSpace_transversalS_iff (C : CSSCode ι) :
    C.toStabCode.codeSpace.map (Clifford.transversalS ι).mulVecLin = C.toStabCode.codeSpace ↔
      C.C_X ≤ C.C_Z ∧ C.IsDoublyEven := by
  conv_lhs => lhs; rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq Clifford.transversalS_mem_unitaryGroup
    (PauliAut.transversalS ι) Clifford.transversalS_mul_toMatrix]
  change (C.toStabCode.mapAut (PauliAut.transversalS ι)).codeSpace = _ ↔ _
  rw [StabCode.codeSpace_injective.eq_iff, mapAut_transversalS_eq_iff]

/-- For a self-dual CSS code, transversal `R_{π/4}` is a gadget iff the code is doubly even
(the book's statement, valid under its standing assumption `C₁ = C₂`). -/
theorem IsSelfDual.mapAut_transversalS_eq_iff {C : CSSCode ι} (h : C.IsSelfDual) :
    C.toStabCode.mapAut (PauliAut.transversalS ι) = C.toStabCode ↔ C.IsDoublyEven := by
  rw [CSSCode.mapAut_transversalS_eq_iff, h]
  exact and_iff_right le_rfl

/-- The two-qubit bit-flip code: no `X`-type stabilizers and `C_Z = span {11}`, that is the
stabilizer `⟨Z Z⟩` encoding one qubit. -/
def bitFlip2 : CSSCode (Fin 2) :=
  ⟨⊥, Submodule.span F2 {1}, bot_le⟩

theorem numLogical_bitFlip2 : bitFlip2.toStabCode.numLogical = 1 := by
  have h := bitFlip2.numLogical_toStabCode_add
  have h1 : Module.finrank F2 bitFlip2.C_Z = 1 :=
    finrank_span_singleton (by decide : (1 : Fin 2 → F2) ≠ 0)
  have h0 : Module.finrank F2 bitFlip2.C_X = 0 := finrank_bot F2 (Fin 2 → F2)
  rw [h0, h1, Fintype.card_fin] at h
  omega

/-- The bit-flip code is not self-dual. -/
theorem not_isSelfDual_bitFlip2 : ¬ bitFlip2.IsSelfDual := by
  intro h
  have h1 : (1 : Fin 2 → F2) ∈ bitFlip2.C_X := by
    rw [h]
    exact Submodule.subset_span rfl
  exact absurd ((Submodule.mem_bot F2).1 h1) (by decide)

/-- **Counterexample to the book's necessity claim** (Section 11.4): transversal `R_{π/4}` is a
gadget for the bit-flip code although `C_X ≠ C_Z`. -/
theorem mapAut_transversalS_bitFlip2 :
    bitFlip2.toStabCode.mapAut (PauliAut.transversalS (Fin 2)) = bitFlip2.toStabCode :=
  (mapAut_transversalS_eq_iff _).2 ⟨bot_le, fun x hx => by
    rw [(Submodule.mem_bot F2).1 hx, hammingNorm_zero]
    exact dvd_zero 4⟩

/-! #### The `R_{π/4}^⊗n Z`-type fix-up gadget for self-dual codes that are not doubly even -/

omit [DecidableEq ι] in
/-- The weight modulo `4` of a sum: `|x + y| ≡ |x| + |y| + 2 (x · y)`. -/
theorem natCast_hammingNorm_add (x y : ι → F2) :
    (hammingNorm (x + y) : ZMod 4) =
      (hammingNorm x : ZMod 4) + (hammingNorm y : ZMod 4) + F2.toPhase (x ⬝ᵥ y) := by
  have hsum : ∀ v : ι → F2, (hammingNorm v : ZMod 4) = ∑ i, ((v i).val : ZMod 4) := by
    intro v
    simp only [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases F2.eq_zero_or_eq_one (v i) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]
  simp only [hsum, dotProduct, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((x i + y i).val : ZMod 4) =
    ((x i).val : ZMod 4) + ((y i).val : ZMod 4) + F2.toPhase (x i * y i)
  generalize x i = a
  generalize y i = b
  revert a b
  decide

omit [DecidableEq ι] in
/-- In a self-dual CSS code every `X`-stabilizer vector has even weight, so its weight modulo `4`
is a sign. -/
theorem IsSelfDual.natCast_hammingNorm_eq_toPhase {C : CSSCode ι} (h : C.IsSelfDual)
    {x : ι → F2} (hx : x ∈ C.C_X) :
    (hammingNorm x : ZMod 4) = F2.toPhase (if (hammingNorm x : ZMod 4) = 0 then 0 else 1) := by
  have hxx : x ⬝ᵥ x = 0 := C.dotProduct_eq_zero hx (h ▸ hx)
  have h2 := natCast_hammingNorm_add x x
  rw [hxx, map_zero, add_zero, show x + x = 0 from F2.vec_add_self x, hammingNorm_zero,
    Nat.cast_zero] at h2
  generalize (hammingNorm x : ZMod 4) = a at h2 ⊢
  revert a
  decide

omit [DecidableEq ι] in
/-- For a self-dual CSS code there is a vector `z₀` with `i^{|x|} = (-1)^{z₀ · x}` for every
`X`-stabilizer vector `x`: the weight modulo `4`, halved, is a linear functional on `C_X`. -/
theorem IsSelfDual.exists_toPhase_dotProduct {C : CSSCode ι} (h : C.IsSelfDual) :
    ∃ z₀ : ι → F2, ∀ x ∈ C.C_X, (hammingNorm x : ZMod 4) = F2.toPhase (z₀ ⬝ᵥ x) := by
  classical
  let g : (ι → F2) → F2 := fun x => if (hammingNorm x : ZMod 4) = 0 then 0 else 1
  have hg : ∀ x ∈ C.C_X, (hammingNorm x : ZMod 4) = F2.toPhase (g x) :=
    fun x hx => h.natCast_hammingNorm_eq_toPhase hx
  let f : C.C_X →ₗ[F2] F2 :=
    { toFun := fun x => g x.val
      map_add' := fun x y => by
        apply F2.toPhase_injective
        change F2.toPhase (g (x.val + y.val)) = F2.toPhase (g x.val + g y.val)
        rw [map_add, ← hg _ x.property, ← hg _ y.property,
          ← hg _ (C.C_X.add_mem x.property y.property), natCast_hammingNorm_add,
          C.dotProduct_eq_zero x.property (h ▸ y.property), map_zero, add_zero]
      map_smul' := fun c x => by
        rcases F2.eq_zero_or_eq_one c with rfl | rfl
        · simp [g]
        · simp }
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  refine ⟨fun i => F (Pi.single i 1), fun x hx => ?_⟩
  have hFx : F x = x ⬝ᵥ fun i => F (Pi.single i 1) := by
    rw [LinearMap.pi_apply_eq_sum_univ F x, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have : F x = g x := LinearMap.congr_fun hF ⟨x, hx⟩
  rw [hg x hx, dotProduct_comm, ← hFx, this]

/-- **The `R_{π/4}` gadget with phase-flip correction** (Gottesman, Section 11.4, p. 187): for a
self-dual CSS code that is not necessarily doubly even, transversal `R_{π/4}` followed by
suitable phase flips `Z^{z₀}` is a gadget. -/
theorem IsSelfDual.exists_mapAut_inner_mul_transversalS {C : CSSCode ι} (h : C.IsSelfDual) :
    ∃ z₀ : ι → F2, C.toStabCode.mapAut
      (PauliAut.inner (Pauli.ofZ z₀) * PauliAut.transversalS ι) = C.toStabCode := by
  obtain ⟨z₀, hz₀⟩ := h.exists_toPhase_dotProduct
  refine ⟨z₀, StabCode.mapAut_eq_of_forall_apply_mem fun P hP => ?_⟩
  obtain ⟨hx, hz, hph⟩ := mem_toStabCode.1 hP
  set Q : Pauli ι := PauliAut.transversalS ι P with hQ
  have hQx : Q.x = P.x := rfl
  have hQz : Q.z = P.z + P.x := rfl
  have hQp : Q.phase = (hammingNorm P.x : ZMod 4) := by
    change P.phase + (hammingNorm P.x : ZMod 4) = _
    rw [hph, zero_add]
  have hform : Symp.form (Pauli.ofZ z₀ : Pauli ι).toSymp Q.toSymp = z₀ ⬝ᵥ P.x := by
    rw [GenPauli.toSymp_ofZ, GenPauli.toSymp, Symp.form_mk, zero_dotProduct, sub_zero, hQx]
  rw [PauliAut.mul_apply, ← hQ]
  rcases F2.eq_zero_or_eq_one (z₀ ⬝ᵥ P.x) with h0 | h1
  · rw [PauliAut.inner_apply_of_form_eq_zero (hform.trans h0), mem_toStabCode, hQx, hQz, hQp,
      hz₀ _ hx, h0, map_zero]
    exact ⟨hx, C.C_Z.add_mem hz (h ▸ hx), rfl⟩
  · rw [PauliAut.inner_apply_of_form_eq_one (hform.trans h1), mem_toStabCode, GenPauli.neg_x,
      GenPauli.neg_z, GenPauli.neg_phase, hQx, hQz, hQp, hz₀ _ hx, h1]
    exact ⟨hx, C.C_Z.add_mem hz (h ▸ hx), by decide⟩

/-! #### The Hadamard transform of CSS coset states (eqs. (5.8)–(5.13)) -/

omit [Fintype ι] [DecidableEq ι] in
/-- The sign `(-1)^a` of a bit is a character of `F2`. -/
theorem neg_one_pow_val_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

omit [DecidableEq ι] in
/-- The product of the signs of the coordinates is the sign of the sum. -/
theorem prod_neg_one_pow_val (f : ι → F2) :
    ∏ i, (-1 : ℂ) ^ (f i).val = (-1) ^ (∑ i, f i).val := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, neg_one_pow_val_add]

open scoped Classical in
/-- **The character sum over a linear code** (Gottesman, eq. (5.11)):
`∑_{v ∈ D} (-1)^{v · w}` is `|D|` if `w ∈ D⊥` and `0` otherwise. -/
theorem sum_neg_one_pow_dotProduct (D : LinearCode F2 ι) (w : ι → F2) :
    ∑ v : ι → F2, (if v ∈ D then (-1 : ℂ) ^ (v ⬝ᵥ w).val else 0) =
      if w ∈ D.dual then (Nat.card D : ℂ) else 0 := by
  split_ifs with hw
  · have h1 : ∀ v : ι → F2, (if v ∈ D then (-1 : ℂ) ^ (v ⬝ᵥ w).val else 0) =
        if v ∈ D then 1 else 0 := by
      intro v
      split_ifs with hv
      · rw [LinearCode.mem_dual.1 hw v hv]
        simp
      · rfl
    simp only [h1, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · obtain ⟨v₀, hv₀, hne⟩ : ∃ v₀ ∈ D, v₀ ⬝ᵥ w ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (LinearCode.mem_dual.2 h)
    have hd : v₀ ⬝ᵥ w = 1 := F2.eq_one_of_ne_zero hne
    set T := ∑ v : ι → F2, (if v ∈ D then (-1 : ℂ) ^ (v ⬝ᵥ w).val else 0)
    have hT : T = -T := by
      calc T = ∑ v : ι → F2, (if v + v₀ ∈ D then (-1 : ℂ) ^ ((v + v₀) ⬝ᵥ w).val else 0) :=
            (Fintype.sum_equiv (Equiv.addRight v₀) _ _ fun _ => rfl).symm
        _ = -T := by
          simp only [T, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [show (v + v₀ ∈ D ↔ v ∈ D) from ⟨fun h => by simpa using D.sub_mem h hv₀,
            fun h => D.add_mem h hv₀⟩, add_dotProduct, neg_one_pow_val_add, hd]
          split_ifs <;> simp [show (1 : ZMod 2).val = 1 from rfl]
    have : (2 : ℂ) * T = 0 := by linear_combination hT
    simpa using this

/-- The entries of transversal Hadamard: `⟨s| H^⊗n |t⟩ = 2^{-n/2} (-1)^{s · t}` (Gottesman,
eq. (5.9)). -/
theorem _root_.Clifford.transversalH_apply' (s t : ι → F2) :
    Clifford.transversalH ι s t =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * (-1) ^ (s ⬝ᵥ t).val := by
  classical
  rw [Clifford.transversalH, Matrix.piKronecker_apply]
  simp only [Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [dotProduct, ← prod_neg_one_pow_val]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (s i) with h | h <;>
    rcases F2.eq_zero_or_eq_one (t i) with h' | h' <;>
    simp [h, h', show (1 : ZMod 2).val = 1 from rfl]

open scoped Classical in
/-- **Hadamard transform of a CSS coset state** (Gottesman, eqs. (5.8)–(5.11)): transversal
Hadamard maps the coset state `|u + C_X⟩ = ∑_{v ∈ C_X} |u + v⟩` to
`2^{-n/2} |C_X| ∑_{w ∈ C_X⊥} (-1)^{u · w} |w⟩`. -/
theorem transversalH_mulVec_cosetState (C : CSSCode ι) (u : ι → F2) :
    Clifford.transversalH ι *ᵥ C.cosetState u =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * Nat.card C.C_X) •
        fun w => if w ∈ C.C_X.dual then (-1 : ℂ) ^ (u ⬝ᵥ w).val else 0 := by
  funext w
  simp only [Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
  rw [dotProduct]
  simp only [Clifford.transversalH_apply', cosetState]
  rw [← Equiv.sum_comp (Equiv.addRight u)]
  trans ∑ v : ι → F2, (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * (-1) ^ (u ⬝ᵥ w).val) *
    (if v ∈ C.C_X then (-1 : ℂ) ^ (v ⬝ᵥ w).val else 0)
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [dotProduct_add, neg_one_pow_val_add, dotProduct_comm w v, dotProduct_comm w u]
    split_ifs <;> ring
  · rw [← Finset.mul_sum, sum_neg_one_pow_dotProduct]
    split_ifs <;> ring

open scoped Classical in
/-- **Hadamard transform of a CSS coset state, in the dual coset basis** (Gottesman,
eqs. (5.12)–(5.13)): for `u ∈ C_Z⊥`, transversal Hadamard maps the coset state `|u + C_X⟩` to the
superposition `∑_{x ∈ C_X⊥} (-1)^{u · x} |x + C_Z⟩` of coset states of the dual code `C.dual`,
up to the factor `2^{-n/2} |C_X| / |C_Z|`. (The sum runs over all of `C_X⊥`, so each coset of
`C_Z` appears `|C_Z|` times; the factor `1 / |C_Z|` accounts for this.) -/
theorem transversalH_mulVec_cosetState_eq_sum (C : CSSCode ι) {u : ι → F2}
    (hu : u ∈ C.C_Z.dual) :
    Clifford.transversalH ι *ᵥ C.cosetState u =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * Nat.card C.C_X / Nat.card C.C_Z) •
        ∑ x : ι → F2, if x ∈ C.C_X.dual then
          (-1 : ℂ) ^ (u ⬝ᵥ x).val • C.dual.cosetState x else 0 := by
  rw [transversalH_mulVec_cosetState]
  funext w
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  set T : ℂ := if w ∈ C.C_X.dual then (-1 : ℂ) ^ (u ⬝ᵥ w).val else 0 with hT
  have key : (∑ x : ι → F2, (if x ∈ C.C_X.dual then
      (-1 : ℂ) ^ (u ⬝ᵥ x).val • C.dual.cosetState x else 0) w) = Nat.card C.C_Z * T := by
    rw [← Equiv.sum_comp (Equiv.subLeft w)]
    trans ∑ y : ι → F2, if y ∈ C.C_Z then T else 0
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Equiv.subLeft_apply]
      by_cases hy : y ∈ C.C_Z
      · have hyX : y ∈ C.C_X.dual := C.C_Z_le_C_X_dual hy
        have huy : u ⬝ᵥ y = 0 := by rw [dotProduct_comm]; exact LinearCode.mem_dual.1 hu y hy
        have hsub : w - y ∈ C.C_X.dual ↔ w ∈ C.C_X.dual :=
          ⟨fun h => by simpa using C.C_X.dual.add_mem h hyX,
            fun h => C.C_X.dual.sub_mem h hyX⟩
        have hw : w - (w - y) ∈ C.dual.C_X := by simpa using hy
        rw [ite_eq_left hy, hT]
        by_cases hwX : w ∈ C.C_X.dual
        · rw [ite_eq_left (hsub.2 hwX), ite_eq_left hwX, Pi.smul_apply, cosetState,
            ite_eq_left hw, dotProduct_sub, huy, sub_zero, smul_eq_mul, mul_one]
        · rw [ite_eq_right (mt hsub.1 hwX), ite_eq_right hwX, Pi.zero_apply]
      · rw [ite_eq_right hy]
        split_ifs with h
        · rw [Pi.smul_apply, cosetState, ite_eq_right (by simpa using hy), smul_zero]
        · rfl
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [key]
  have hZ : (Nat.card C.C_Z : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  field_simp

end CSSCode

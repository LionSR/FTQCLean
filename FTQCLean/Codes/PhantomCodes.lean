/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.CSSPermutationCNOTCircuit
import FTQCLean.Codes.Quantum.CSSReindex
import FTQCLean.Codes.Quantum.ReedMuller
import FTQCLean.Codes.Quantum.Cube832Gates
import FTQCLean.Stabilizer.InterleavedConcatenation

/-!
# Phantom codes

arXiv:2601.20927 (phantom codes), Def. `def:phantom_code` and App. *Conditions for permutation
CNOT gate sets and phantomness on CSS codes*: a CSS code is **phantom** when, in some CSS logical
basis, every logical `CNOT_ab` (`a ≠ b`) is implemented by a permutation of the physical qubits.

In the binary (Heisenberg-picture) description of `Codes/CSSPermutationCNOT.lean`, a qubit
permutation `σ` preserving the code acts on a CSS logical basis `x_i, z_i` by the matrix
`A_{ij} = z_j ⬝ (x_i ∘ σ)` on the `X` logicals and by `A^{-T}` on the `Z` logicals. The gate
`CNOT_ab` (`X̄_a ↦ X̄_a X̄_b`) has `A = 1 + E_{ab}`.

## Main definitions

* `CSSCode.LogicalBasis C lam` (from `FTQCLean.Stabilizer.InterleavedConcatenation`): a complete
  CSS logical basis indexed by `lam` (`Q_x Q_zᵀ = 1`, `|lam| = k`).
* `CSSCode.LogicalBasis.PhantomIn`: every `CNOT_ab` is a qubit permutation in this basis
  (Prop. `prop:phantom_gateset_symplectic_css` for the gate set of all `CNOT_ab`).
* `CSSCode.IsPhantom`: phantom in some CSS logical basis (Def. `def:phantom_code`,
  Prop. `prop:phantom_code_symplectic_gen` for CSS logical bases).

## Main results

* `CSSCode.LogicalBasis.permXMatrix_mul`: the logical action of a composition of permutation
  automorphisms is the product of the logical actions.
* `CSSCode.LogicalBasis.phantomIn_iff`: phantom in a basis iff every logical CNOT circuit (every
  invertible `A`) is a qubit permutation (the defining property used in
  `lemma:phantom_css_interblock_cnot_circuits_two_codeblocks`).
* `CSSCode.LogicalBasis.permXMatrix_basis_change`: in another CSS logical basis the action is
  conjugated by the basis-change matrix `R`.
* `CSSCode.isPhantom_iff`: Prop. `prop:phantomness_css_logical_basis_independence` and
  Prop. `prop:phantom_code_symplectic_css`: phantomness may be checked in any CSS logical basis.
* `CSSCode.IsPhantom.dual`, `CSSCode.IsPhantom.reindex`: Prop.
  `prop:phantom_equivalence_invariance` (invariance under the global Hadamard and under qubit
  relabelling, i.e. `ΠH` equivalence, Def. `def:code_equivalence`).
* `CSSCode.hypercube_isPhantom`: Prop. *Hypercube codes are phantom*: the `[[2^D, D, 2]]`
  hypercube code `QRM(0, D-2, D)` is phantom, every invertible `A` being realized by the linear
  permutation `v ↦ A v` of the points of `F₂^D`. `CSSCode.quantumReedMuller_0_1_3_isPhantom` is
  the `[[8,3,2]]` case.
* `Cube832.exists_qubitPerm_mul_encoder`: the Hilbert-space form for `[[8,3,2]]`: every logical
  `CNOT_kt` is a physical qubit permutation composed with the encoder.

In this file "implements" is the binary symplectic action on CSS logical operators, as in
`Codes/CSSPermutationCNOT.lean`. The action on the code space, for every CSS code, is
`CSSCode.LogicalBasis.permQubits_mul_encoder` in `Codes/PhantomHilbert.lean`; the punctured
hypercube codes, the Hamming-type bound and the interblock depth are in
`Codes/PhantomPuncturedHypercube.lean`, `Codes/PhantomHammingBound.lean` and
`Codes/PhantomInterblockCNOT.lean`. The phantom quantum Reed–Muller codes
(Thm. `thm:phantom_qRM`) are not formalized. Documented in
`docs/paper-gaps/phantom_codes_scope.tex`.
-/

open Matrix Module Finset

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-! ### Permutation automorphisms form a group -/

/-- The identity permutation preserves every CSS code. -/
theorem isPermAut_one (C : CSSCode ι) : C.IsPermAut 1 :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Composites of permutation automorphisms are permutation automorphisms (arXiv:2601.20927,
proof of Prop. `prop:phantomness_css_logical_basis_independence`). -/
theorem IsPermAut.mul {C : CSSCode ι} {σ τ : Equiv.Perm ι} (hσ : C.IsPermAut σ)
    (hτ : C.IsPermAut τ) : C.IsPermAut (σ * τ) :=
  ⟨fun v => (hτ.1 (v ∘ σ)).trans (hσ.1 v), fun v => (hτ.2 (v ∘ σ)).trans (hσ.2 v)⟩

/-- Exchanging `X` and `Z` (a global Hadamard) does not change the permutation automorphisms. -/
theorem isPermAut_dual_iff {C : CSSCode ι} {σ : Equiv.Perm ι} :
    C.dual.IsPermAut σ ↔ C.IsPermAut σ :=
  And.comm

/-! ### Complete CSS logical bases -/

/-! A complete CSS logical basis (arXiv:2601.20927, App. `app:basics/phantom_css`: `X` logicals
`x_j ∈ C_Z^⊥`, `Z` logicals `z_j ∈ C_X^⊥`, `Q_x Q_zᵀ = 1`, one pair for each encoded qubit) is
`CSSCode.LogicalBasis` of `FTQCLean.Stabilizer.InterleavedConcatenation`, with `x_j = lx j`,
`z_j = lz j` and the pairing `CSSCode.LogicalBasis.lz_dotProduct_lx`. -/

namespace LogicalBasis

variable {C : CSSCode ι} {lam : Type*} [Fintype lam] [DecidableEq lam] (B : LogicalBasis C lam)

omit [DecidableEq lam] in
/-- **Resolution in a logical basis, transported by an automorphism.** For `y ∈ C_Z^⊥` and
`w ∈ C_X^⊥`, `w ⬝ (y ∘ σ) = ∑_j (z_j ⬝ y) (w ⬝ (x_j ∘ σ))`: `y` is `∑_j (z_j ⬝ y) x_j` modulo
`X`-stabilizers, which `σ` preserves and `w` annihilates (arXiv:2601.20927, proof of
Prop. `prop:phantomness_css_logical_basis_independence`). -/
theorem dotProduct_comp_eq {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) {y w : ι → F2}
    (hy : y ∈ C.C_Z.dual) (hw : w ∈ C.C_X.dual) :
    w ⬝ᵥ (y ∘ σ) = ∑ j, (B.lz j ⬝ᵥ y) * (w ⬝ᵥ (B.lx j ∘ σ)) := by
  classical
  set c := y - ∑ j, (B.lz j ⬝ᵥ y) • B.lx j with hc
  have hcX : c ∈ C.C_X := by
    refine C.mem_C_X_of_pairing B.lx B.lz B.lx_mem B.lz_mem B.lz_dotProduct_lx B.card_eq ?_
      fun l => ?_
    · exact Submodule.sub_mem _ hy
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (B.lx_mem j))
    · simp [c, dotProduct_sub, dotProduct_sum, dotProduct_smul, B.lz_dotProduct_lx]
  have hc0 : (c ∘ σ) ⬝ᵥ w = 0 := LinearCode.mem_dual.1 hw _ ((hσ.1 c).2 hcX)
  have hy' : y = c + ∑ j, (B.lz j ⬝ᵥ y) • B.lx j := (sub_add_cancel _ _).symm
  have hcomp : y ∘ σ = c ∘ σ + ∑ j, (B.lz j ⬝ᵥ y) • (B.lx j ∘ σ) := by
    conv_lhs => rw [hy']
    funext i
    simp [Finset.sum_apply]
  rw [hcomp, dotProduct_add, dotProduct_comm, hc0, zero_add, dotProduct_sum]
  simp [dotProduct_smul]

omit [DecidableEq lam] in
/-- The case `σ = 1` of `dotProduct_comp_eq`. -/
theorem dotProduct_eq {y w : ι → F2} (hy : y ∈ C.C_Z.dual) (hw : w ∈ C.C_X.dual) :
    w ⬝ᵥ y = ∑ j, (B.lz j ⬝ᵥ y) * (w ⬝ᵥ B.lx j) :=
  B.dotProduct_comp_eq (isPermAut_one C) hy hw

/-- The identity permutation acts trivially on the logical qubits. -/
theorem permXMatrix_one : permXMatrix B.lx B.lz 1 = 1 := by
  ext i j
  change B.lz j ⬝ᵥ B.lx i = _
  rw [B.lz_dotProduct_lx, Matrix.one_apply]
  simp only [eq_comm]

omit [DecidableEq lam] in
/-- **The logical action is a homomorphism** (arXiv:2601.20927, proof of
Prop. `prop:phantomness_css_logical_basis_independence`): composing permutation automorphisms
multiplies their logical `X` matrices, `A(σ τ) = A(σ) A(τ)`. -/
theorem permXMatrix_mul {σ τ : Equiv.Perm ι} (hσ : C.IsPermAut σ) (hτ : C.IsPermAut τ) :
    permXMatrix B.lx B.lz (σ * τ) = permXMatrix B.lx B.lz σ * permXMatrix B.lx B.lz τ := by
  ext i k
  change B.lz k ⬝ᵥ ((B.lx i ∘ σ) ∘ τ) = _
  rw [B.dotProduct_comp_eq hτ (comp_mem_dual hσ.2 (B.lx_mem i)) (B.lz_mem k), Matrix.mul_apply]
  rfl

/-- The logical `X` matrix of a permutation automorphism is invertible. -/
theorem det_permXMatrix_ne_zero {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) :
    (permXMatrix B.lx B.lz σ).det ≠ 0 :=
  CSSCode.det_permXMatrix_ne_zero C hσ B.lx B.lz B.lx_mem B.lz_mem B.lz_dotProduct_lx B.card_eq

/-- `CNOT_ab` (`a ≠ b`) is implemented by a qubit permutation in the logical basis `B`, for every
ordered pair of distinct logical qubits (arXiv:2601.20927, Prop.
`prop:phantom_gateset_symplectic_css` for the gate set `{CNOT_ab : a ≠ b}`): the logical `X`
matrix of the permutation is `1 + E_{ab}`, i.e. `X̄_a ↦ X̄_a X̄_b`. -/
def PhantomIn : Prop :=
  ∀ a b : lam, a ≠ b → ∃ σ : Equiv.Perm ι, C.IsPermAut σ ∧
    permXMatrix B.lx B.lz σ = transvection a b 1

/-- In a phantom basis the `Z` action of the permutation realizing `CNOT_ab` is `1 + E_{ba}`
(`Z̄_b ↦ Z̄_b Z̄_a`), as for the logical gate (arXiv:2601.20927, eq.
`bias_preserving_circuit_symplectic`). -/
theorem permZMatrix_eq_transvection {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) {a b : lam}
    (hab : a ≠ b) (h : permXMatrix B.lx B.lz σ = transvection a b 1) :
    permZMatrix B.lx B.lz σ = transvection b a 1 := by
  rw [permZMatrix_eq C hσ B.lx B.lz B.lx_mem B.lz_mem B.lz_dotProduct_lx B.card_eq, h,
    inv_transpose_transvection_one hab]

/-- A product of transvections is realized by a permutation automorphism in a phantom basis. -/
theorem PhantomIn.exists_prod (h : B.PhantomIn) (L : List (CNOTIndex lam)) :
    ∃ σ : Equiv.Perm ι, C.IsPermAut σ ∧
      permXMatrix B.lx B.lz σ = (L.map fun p => transvection p.val.1 p.val.2 (1 : F2)).prod := by
  induction L with
  | nil => exact ⟨1, isPermAut_one C, by simpa using B.permXMatrix_one⟩
  | cons p L ih =>
    obtain ⟨τ, hτ, hτL⟩ := ih
    obtain ⟨σ, hσ, hσp⟩ := h p.val.1 p.val.2 p.property
    exact ⟨σ * τ, hσ.mul hτ, by
      rw [B.permXMatrix_mul hσ hτ, hσp, hτL, List.map_cons, List.prod_cons]⟩

/-- **Phantom codes realize every logical CNOT circuit by a permutation** (arXiv:2601.20927,
App. `app:basics/addressable_cnots`: "phantom codes support arbitrary in-block CNOT circuits
implemented by qubit permutations"). In a basis where every `CNOT_ab` is a permutation, every
invertible binary matrix is the logical `X` action of a permutation automorphism; conversely
every permutation automorphism acts by an invertible matrix (`det_permXMatrix_ne_zero`). -/
theorem phantomIn_iff : B.PhantomIn ↔ ∀ M : Matrix lam lam F2, M.det ≠ 0 →
    ∃ σ : Equiv.Perm ι, C.IsPermAut σ ∧ permXMatrix B.lx B.lz σ = M := by
  refine ⟨fun h M hM => ?_, fun h a b hab => h _ (by rw [det_transvection_of_ne a b hab]; simp)⟩
  obtain ⟨L, rfl⟩ := exists_eq_prod_transvection_of_det_ne_zero M hM
  exact h.exists_prod B L

/-! ### Change of logical basis -/

/-- The basis-change matrix from `B` to `B'`: `R_{ij} = z_j ⬝ x'_i`, so `x'_i ≡ ∑_j R_{ij} x_j`
modulo `X`-stabilizers (arXiv:2601.20927, App. `app:basics/phantom_css`, `Q_x = R L_x`). -/
def changeMatrix (B' : LogicalBasis C lam) : Matrix lam lam F2 :=
  Matrix.of fun i j => B.lz j ⬝ᵥ B'.lx i

/-- The basis-change matrices are mutually inverse. -/
theorem changeMatrix_mul (B' : LogicalBasis C lam) : B.changeMatrix B' * B'.changeMatrix B = 1 := by
  ext i l
  change ∑ j, (B.lz j ⬝ᵥ B'.lx i) * (B'.lz l ⬝ᵥ B.lx j) = _
  rw [← B.dotProduct_eq (B'.lx_mem i) (B'.lz_mem l), B'.lz_dotProduct_lx, Matrix.one_apply]
  simp only [eq_comm]

omit [DecidableEq lam] in
/-- **The logical action in another CSS logical basis is conjugated by the basis change**
(arXiv:2601.20927, App. `app:basics/phantom_css`): `A'(σ) = R A(σ) R^{-1}` with `R` the
basis-change matrix from `B` to `B'`. -/
theorem permXMatrix_basis_change (B' : LogicalBasis C lam) {σ : Equiv.Perm ι}
    (hσ : C.IsPermAut σ) :
    permXMatrix B'.lx B'.lz σ =
      B.changeMatrix B' * permXMatrix B.lx B.lz σ * B'.changeMatrix B := by
  ext i l
  change B'.lz l ⬝ᵥ (B'.lx i ∘ σ) = _
  rw [B.dotProduct_comp_eq hσ (B'.lx_mem i) (B'.lz_mem l), Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [B.dotProduct_eq (comp_mem_dual hσ.2 (B.lx_mem k)) (B'.lz_mem l), Matrix.mul_apply]
  rfl

/-- **Phantomness does not depend on the CSS logical basis** (arXiv:2601.20927,
Prop. `prop:phantomness_css_logical_basis_independence`). -/
theorem PhantomIn.basis_change {B : LogicalBasis C lam} (h : B.PhantomIn)
    (B' : LogicalBasis C lam) : B'.PhantomIn := by
  rw [phantomIn_iff] at h
  intro a b hab
  set R := B.changeMatrix B'
  set S := B'.changeMatrix B
  have hRS : R * S = 1 := B.changeMatrix_mul B'
  have hdet : (S * transvection a b 1 * R).det ≠ 0 := by
    have := congrArg det hRS
    rw [det_mul, det_one] at this
    rw [det_mul, det_mul, det_transvection_of_ne a b hab, mul_one, mul_comm, this]
    exact one_ne_zero
  obtain ⟨σ, hσ, hσM⟩ := h _ hdet
  refine ⟨σ, hσ, ?_⟩
  rw [B.permXMatrix_basis_change B' hσ, hσM]
  change R * (S * transvection a b 1 * R) * S = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRS, Matrix.one_mul, Matrix.mul_assoc, hRS,
    Matrix.mul_one]

/-- Relabel the logical qubits of a basis along `e : lam ≃ lam'`. -/
def relabel {lam' : Type*} [Fintype lam'] [DecidableEq lam'] (e : lam ≃ lam') :
    LogicalBasis C lam' where
  lx := B.lx ∘ e.symm
  lz := B.lz ∘ e.symm
  lx_mem _ := B.lx_mem _
  lz_mem _ := B.lz_mem _
  dotProduct_self _ := B.dotProduct_self _
  dotProduct_of_ne _ _ h := B.dotProduct_of_ne _ _ (e.symm.injective.ne h)
  card_eq := (Fintype.card_congr e).symm.trans B.card_eq

/-- Phantomness is invariant under relabelling the logical qubits. -/
theorem PhantomIn.relabel {B : LogicalBasis C lam} (h : B.PhantomIn) {lam' : Type*} [Fintype lam']
    [DecidableEq lam'] (e : lam ≃ lam') : (B.relabel e).PhantomIn := by
  intro a b hab
  obtain ⟨σ, hσ, hA⟩ := h (e.symm a) (e.symm b) (e.symm.injective.ne hab)
  refine ⟨σ, hσ, ?_⟩
  ext i j
  have := congrFun (congrFun hA (e.symm i)) (e.symm j)
  change permXMatrix B.lx B.lz σ (e.symm i) (e.symm j) = _
  rw [this]
  simp [transvection, Matrix.one_apply, single_apply, e.symm.injective.eq_iff]

/-! ### Global Hadamard and qubit relabelling -/

/-- **Phantomness survives the global Hadamard** (arXiv:2601.20927,
Prop. `prop:phantom_equivalence_invariance`): `CNOT_ab` on the dual code is realized by the
permutation realizing `CNOT_ba` on the original code. -/
theorem PhantomIn.dual {B : LogicalBasis C lam} (h : B.PhantomIn) : B.dual.PhantomIn := by
  intro a b hab
  obtain ⟨σ, hσ, hA⟩ := h b a hab.symm
  exact ⟨σ, isPermAut_dual_iff.2 hσ, B.permZMatrix_eq_transvection hσ hab.symm hA⟩

variable {κ : Type*} [Fintype κ]

/-- The logical basis of the code with qubits relabelled along `e : ι ≃ κ`. -/
def reindex (e : ι ≃ κ) : LogicalBasis (C.reindex e) lam :=
  .ofPairing (fun j => B.lx j ∘ e.symm) (fun j => B.lz j ∘ e.symm)
    (fun j => LinearCode.mem_dual.2 fun c hc => by
      rw [dotProduct_comm, comp_equiv_symm_dotProduct, dotProduct_comm]
      exact LinearCode.mem_dual.1 (B.lx_mem j) _ hc)
    (fun j => LinearCode.mem_dual.2 fun c hc => by
      rw [dotProduct_comm, comp_equiv_symm_dotProduct, dotProduct_comm]
      exact LinearCode.mem_dual.1 (B.lz_mem j) _ hc)
    (fun l j => by
      rw [comp_equiv_symm_dotProduct, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id, B.lz_dotProduct_lx])
    (B.card_eq.trans (numLogical_reindex e C).symm)

/-- A permutation automorphism transported along a relabelling of the qubits. -/
theorem isPermAut_permCongr (e : ι ≃ κ) {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) :
    (C.reindex e).IsPermAut (e.permCongr σ) := by
  have key : ∀ v : κ → F2, (v ∘ e.permCongr σ) ∘ e = (v ∘ e) ∘ σ := fun v => by
    funext i; simp [Equiv.permCongr_apply]
  exact ⟨fun v => by rw [mem_reindex_C_X, mem_reindex_C_X, key]; exact hσ.1 _,
    fun v => by rw [mem_reindex_C_Z, mem_reindex_C_Z, key]; exact hσ.2 _⟩

/-- **Phantomness survives qubit relabelling** (arXiv:2601.20927,
Prop. `prop:phantom_equivalence_invariance`, the permutation half of `ΠH` equivalence). -/
theorem PhantomIn.reindex {B : LogicalBasis C lam} (h : B.PhantomIn) (e : ι ≃ κ) :
    (B.reindex e).PhantomIn := by
  intro a b hab
  obtain ⟨σ, hσ, hA⟩ := h a b hab
  refine ⟨e.permCongr σ, isPermAut_permCongr e hσ, ?_⟩
  rw [← hA]
  ext i j
  change (B.lz j ∘ e.symm) ⬝ᵥ ((B.lx i ∘ e.symm) ∘ e.permCongr σ) = B.lz j ⬝ᵥ (B.lx i ∘ σ)
  have : (B.lx i ∘ e.symm) ∘ e.permCongr σ = (B.lx i ∘ σ) ∘ e.symm := by
    funext k; simp [Equiv.permCongr_apply]
  rw [this, comp_equiv_symm_dotProduct, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id]

end LogicalBasis

/-! ### Phantom codes -/

/-- A CSS code is **phantom** (arXiv:2601.20927, Def. `def:phantom_code` with
Prop. `prop:phantom_code_symplectic_gen` restricted to CSS logical bases, as in
App. `app:basics/phantom_css`) if for some CSS logical basis every logical `CNOT_ab` is
implemented by a qubit permutation.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/phantom> -/
def IsPhantom (C : CSSCode ι) : Prop :=
  ∃ k : ℕ, ∃ B : LogicalBasis C (Fin k), B.PhantomIn

/-- **Phantomness can be tested in any CSS logical basis** (arXiv:2601.20927,
Prop. `prop:phantomness_css_logical_basis_independence` and
Prop. `prop:phantom_code_symplectic_css`). -/
theorem isPhantom_iff {C : CSSCode ι} {lam : Type*} [Fintype lam] [DecidableEq lam]
    (B : LogicalBasis C lam) : C.IsPhantom ↔ B.PhantomIn := by
  constructor
  · rintro ⟨k, B₀, h⟩
    have hk : Fintype.card (Fin k) = Fintype.card lam := B₀.card_eq.trans B.card_eq.symm
    exact (h.relabel (Fintype.equivOfCardEq hk)).basis_change B
  · intro h
    exact ⟨_, _, h.relabel (Fintype.equivFin lam)⟩

/-- **A phantom code realizes every logical CNOT circuit by a qubit permutation**, in every CSS
logical basis (arXiv:2601.20927, App. `app:basics/addressable_cnots`). -/
theorem IsPhantom.exists_perm {C : CSSCode ι} (h : C.IsPhantom) {lam : Type*} [Fintype lam]
    [DecidableEq lam] (B : LogicalBasis C lam) (M : Matrix lam lam F2) (hM : M.det ≠ 0) :
    ∃ σ : Equiv.Perm ι, C.IsPermAut σ ∧ permXMatrix B.lx B.lz σ = M :=
  B.phantomIn_iff.1 ((isPhantom_iff B).1 h) M hM

/-- **Phantomness is invariant under the global Hadamard** (arXiv:2601.20927,
Prop. `prop:phantom_equivalence_invariance`). -/
theorem IsPhantom.dual {C : CSSCode ι} (h : C.IsPhantom) : C.dual.IsPhantom := by
  obtain ⟨k, B, hB⟩ := h
  exact ⟨k, B.dual, hB.dual⟩

/-- **Phantomness is invariant under qubit permutations** (arXiv:2601.20927,
Prop. `prop:phantom_equivalence_invariance`). -/
theorem IsPhantom.reindex {κ : Type*} [Fintype κ] {C : CSSCode ι} (h : C.IsPhantom)
    (e : ι ≃ κ) : (C.reindex e).IsPhantom := by
  obtain ⟨k, B, hB⟩ := h
  exact ⟨k, B.reindex e, hB.reindex e⟩

/-! ### Reed–Muller codes are invariant under linear changes of coordinates -/

section ReedMuller

variable {m : ℕ}

/-- Products of monomials are monomials, `x_S x_T = x_{S ∪ T}`, since `x_i² = x_i` over `F₂`.
Used for the affine invariance of Reed–Muller codes (arXiv:2601.20927, eq.
`RM_affine_automorphism`). -/
theorem reedMullerMonomial_mul (S T : Finset (Fin m)) :
    reedMullerMonomial S * reedMullerMonomial T = reedMullerMonomial (S ∪ T) := by
  funext v
  simp only [Pi.mul_apply, reedMullerMonomial_apply]
  by_cases h : ∃ i ∈ S ∪ T, v i = 0
  · obtain ⟨i, hi, hv⟩ := h
    rw [Finset.prod_eq_zero hi hv]
    rcases Finset.mem_union.1 hi with hi | hi
    · rw [Finset.prod_eq_zero hi hv, zero_mul]
    · rw [Finset.prod_eq_zero hi hv, mul_zero]
  · simp only [not_exists, not_and] at h
    have h1 : ∀ i ∈ S ∪ T, v i = 1 := fun i hi => by
      rcases F2.eq_zero_or_eq_one (v i) with h0 | h0
      · exact absurd h0 (h i hi)
      · exact h0
    rw [Finset.prod_eq_one h1, Finset.prod_eq_one fun i hi => h1 i (Finset.mem_union_left _ hi),
      Finset.prod_eq_one fun i hi => h1 i (Finset.mem_union_right _ hi), mul_one]

/-- `R(a, m) · R(b, m) ⊆ R(a + b, m)`. -/
theorem mul_mem_reedMuller {a b : ℕ} {f g : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ reedMuller a m) (hg : g ∈ reedMuller b m) : f * g ∈ reedMuller (a + b) m := by
  have hle : reedMuller a m * reedMuller b m ≤ reedMuller (a + b) m := by
    rw [reedMuller, reedMuller, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨S, hS, rfl⟩, _, ⟨T, hT, rfl⟩, rfl⟩
    change reedMullerMonomial S * reedMullerMonomial T ∈ reedMuller (a + b) m
    rw [reedMullerMonomial_mul]
    exact reedMullerMonomial_mem_reedMuller
      ((Finset.card_union_le S T).trans (Nat.add_le_add hS hT))
  exact hle (Submodule.mul_mem_mul hf hg)

/-- A linear function of the coordinates lies in `R(1, m)`. -/
theorem linear_mem_reedMuller_one (c : Fin m → ZMod 2) :
    (fun v : Fin m → ZMod 2 => c ⬝ᵥ v) ∈ reedMuller 1 m := by
  have : (fun v : Fin m → ZMod 2 => c ⬝ᵥ v) = ∑ j, c j • reedMullerMonomial {j} := by
    funext v
    simp [dotProduct, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (reedMullerMonomial_mem_reedMuller (by simp))

/-- **Reed–Muller codes are invariant under linear changes of coordinates** (arXiv:2601.20927,
eq. `RM_affine_automorphism`, the linear part): if `f ∈ R(r, m)` then `v ↦ f (M v)` is in
`R(r, m)` for every binary matrix `M`. -/
theorem comp_mulVec_mem_reedMuller (M : Matrix (Fin m) (Fin m) (ZMod 2)) {r : ℕ}
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller r m) :
    (fun v => f (M *ᵥ v)) ∈ reedMuller r m := by
  have hS : ∀ S : Finset (Fin m),
      (fun v : Fin m → ZMod 2 => ∏ i ∈ S, (M *ᵥ v) i) ∈ reedMuller #S m := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty]
      exact one_mem_reedMuller 0 m
    | insert a S haS ih =>
      have h1 : (fun v : Fin m → ZMod 2 => (M *ᵥ v) a) ∈ reedMuller 1 m :=
        linear_mem_reedMuller_one (M a)
      have := mul_mem_reedMuller h1 ih
      rw [Finset.card_insert_of_notMem haS, add_comm]
      convert this using 1
      funext v
      simp [Finset.prod_insert haS]
  let φ : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (M *ᵥ ·)
  have hle : reedMuller r m ≤ (reedMuller r m).comap φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨S, hSr, rfl⟩
    exact reedMuller_mono hSr m (hS S)
  exact hle hf

/-- The linear permutation `v ↦ M v` of the points of `F₂^m` for an invertible `M`. -/
noncomputable def mulVecPerm (M : Matrix (Fin m) (Fin m) (ZMod 2)) (hM : M.det ≠ 0) :
    Equiv.Perm (Fin m → ZMod 2) where
  toFun v := M *ᵥ v
  invFun v := M⁻¹ *ᵥ v
  left_inv v := by
    simp [mulVec_mulVec, nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)]
  right_inv v := by
    simp [mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM)]

/-- An invertible linear change of coordinates preserves every Reed–Muller code. -/
theorem comp_mulVecPerm_mem_reedMuller_iff (M : Matrix (Fin m) (Fin m) (ZMod 2))
    (hM : M.det ≠ 0) {r : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) :
    f ∘ mulVecPerm M hM ∈ reedMuller r m ↔ f ∈ reedMuller r m := by
  constructor
  · intro h
    have := comp_mulVec_mem_reedMuller M⁻¹ h
    convert this using 1
    funext v
    exact congrArg f ((mulVecPerm M hM).apply_symm_apply v).symm
  · exact comp_mulVec_mem_reedMuller M

end ReedMuller

/-! ### Hypercube codes are phantom -/

section Hypercube

variable (m : ℕ)

/-- The `[[2^D, D, 2]]` hypercube code, `D = m + 2`: `X` stabilizers `R(0, D)` and `Z`
stabilizers `R(D - 2, D)` (arXiv:2601.20927, Def. `def:general_qrm` with `l = 1`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hypercube_quantum> -/
abbrev hypercubeCode : CSSCode (Fin (m + 2) → ZMod 2) :=
  quantumReedMuller 0 m (m + 2) (by omega)

/-- The hypercube code encodes `D` logical qubits. -/
theorem numLogical_hypercubeCode : (hypercubeCode m).toStabCode.numLogical = m + 2 := by
  change (quantumReedMuller 0 m (m + 2) (by omega)).toStabCode.numLogical = m + 2
  have h := numLogical_quantumReedMuller_add 0 m (m + 2) (by omega)
  have hs := Nat.sum_range_choose (m + 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_succ_self_right,
    Nat.choose_self] at hs
  simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right] at h
  omega

/-- The CSS logical basis of the hypercube code (arXiv:2601.20927, proof of Prop. *Hypercube
codes are phantom*): `X̄_i` the coordinate function `v ↦ v_i`, and `Z̄_j` supported on the two
points `0` and `e_j`. -/
def hypercubeBasis : LogicalBasis (hypercubeCode m) (Fin (m + 2)) :=
  .ofPairing (fun i v => v i) (fun j => Pi.single 0 1 + Pi.single (Pi.single j 1) 1)
    (fun i => by
      rw [dual_C_Z_quantumReedMuller, show m + 2 - m - 1 = 1 by omega,
        ← reedMullerMonomial_singleton]
      exact reedMullerMonomial_mem_reedMuller (by simp))
    (fun j => LinearCode.mem_dual.2 fun c hc => by
      rw [dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one]
      change c ∈ reedMuller 0 (m + 2) at hc
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨S, hS, rfl⟩ := hc
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS), reedMullerMonomial_empty]
        simp only [Pi.one_apply]
        decide
      | zero => simp
      | add c d _ _ hc hd => simp only [Pi.add_apply]; rw [add_add_add_comm, hc, hd, add_zero]
      | smul a c _ hc => simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_add, hc, mul_zero])
    (fun l j => by simp [add_dotProduct, single_dotProduct, Pi.single_apply, eq_comm])
    (by rw [Fintype.card_fin, numLogical_hypercubeCode])

/-- In the hypercube basis the linear permutation `v ↦ M v` acts on the logical qubits by `M`
(arXiv:2601.20927, proof of Prop. *Hypercube codes are phantom*). -/
theorem permXMatrix_hypercubeBasis (M : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod 2))
    (hM : M.det ≠ 0) :
    permXMatrix (hypercubeBasis m).lx (hypercubeBasis m).lz (mulVecPerm M hM) = M := by
  ext i j
  change (Pi.single 0 1 + Pi.single (Pi.single j 1) 1) ⬝ᵥ (fun v => (M *ᵥ v) i) = M i j
  simp [add_dotProduct, single_dotProduct]

/-- Linear permutations are automorphisms of the hypercube code. -/
theorem isPermAut_hypercube (M : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod 2)) (hM : M.det ≠ 0) :
    (hypercubeCode m).IsPermAut (mulVecPerm M hM) :=
  ⟨comp_mulVecPerm_mem_reedMuller_iff M hM, comp_mulVecPerm_mem_reedMuller_iff M hM⟩

/-- **Hypercube codes are phantom** (arXiv:2601.20927, Prop. *Hypercube codes are phantom*):
every logical CNOT circuit, i.e. every invertible `M`, is the logical action of the linear
permutation `v ↦ M v` of the qubits. -/
theorem hypercube_phantomIn : (hypercubeBasis m).PhantomIn :=
  (hypercubeBasis m).phantomIn_iff.2 fun M hM =>
    ⟨_, isPermAut_hypercube m M hM, permXMatrix_hypercubeBasis m M hM⟩

/-- **Hypercube codes are phantom** (arXiv:2601.20927, Prop. *Hypercube codes are phantom*). -/
theorem hypercube_isPhantom : (hypercubeCode m).IsPhantom :=
  ⟨_, _, hypercube_phantomIn m⟩

/-- The `[[8,3,2]]` code is phantom (arXiv:2601.20927, Prop. *Hypercube codes are phantom*,
`D = 3`, and Tab. `tab:gate_for_phantom_codes`). -/
theorem quantumReedMuller_0_1_3_isPhantom : quantumReedMuller_0_1_3.IsPhantom :=
  hypercube_isPhantom 1

end Hypercube

end CSSCode

namespace Cube832

/-- **The `[[8,3,2]]` code is phantom on the Hilbert space** (arXiv:2601.20927,
Def. `def:phantom_code`, and arXiv:2312.03982, Methods): every logical `CNOT_kt` with `k ≠ t`
equals, after encoding, a permutation of the eight physical qubits. -/
theorem exists_qubitPerm_mul_encoder (k t : Fin 3) (h : k ≠ t) :
    ∃ σ : Equiv.Perm (Fin 3 → ZMod 2), qubitPerm σ * encoder = encoder * Clifford.cnot k t :=
  ⟨cnotPerm k t h, qubitPerm_mul_encoder k t h⟩

end Cube832

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.PhantomCodes

/-!
# Permutation automorphisms of CSS codes on the Hilbert space

arXiv:2601.20927 (phantom codes), Def. `def:phantom_code` and Prop.
`prop:phantom_gateset_symplectic_css`: a qubit permutation preserving a CSS code acts on the
encoded states by the logical gate read off from its binary action on a CSS logical basis.

For a complete CSS logical basis `B = (x_j, z_j)` of `C` the encoded basis state `|a⟩`,
`a : lam → F₂`, is the coset state of the word `∑_j a_j x_j` (Gottesman, eq. (5.4)), and the
encoder `B.encoder` is the matrix whose column `a` is `|a⟩`. The permutation `P_σ` of the physical
qubits sends the computational basis state `|f⟩` to `|f ∘ σ⟩`; its Heisenberg action is
`P_σ X(v) P_σ⁻¹ = X(v ∘ σ)`, matching the binary action `x_i ↦ x_i ∘ σ` of
`Codes/CSSPermutationCNOT.lean`.

## Main results

* `CSSCode.permQubits_mulVec_cosetState`: `P_σ` maps the coset state of `u` to the coset state of
  `u ∘ σ`, for every permutation automorphism `σ`.
* `CSSCode.IsLogicalBasis.permQubits_mul_encoder`: **a permutation automorphism acts on the encoded
  states by its binary logical action**: `P_σ · E = E · L(A)`, where `A = permXMatrix lx lz σ`
  and `L(A)` is the logical permutation `|a⟩ ↦ |a ᵥ* A⟩`. No logical Pauli correction occurs: a
  qubit permutation fixes `|0…0⟩` and therefore acts on the coset states without phases.
* `CSSCode.IsLogicalBasis.permQubits_mul_encoder_eq_cnot`: if the binary action is the transvection
  `1 + E_ab`, then `P_σ · E = E · CNOT_ab` with the CNOT matrix of `Clifford.cnot`.
* `CSSCode.IsLogicalBasis.PhantomIn.exists_permQubits_mul_encoder`: in a phantom code every logical
  `CNOT_ab`, `a ≠ b`, is a physical qubit permutation on the Hilbert space (Def.
  `def:phantom_code` in its Hilbert-space reading).
* `CSSCode.hypercube_exists_permQubits_mul_encoder`: the Hilbert-space statement for every
  hypercube code `[[2^D, D, 2]]`.
* `Cube832.encoder_eq_hypercube_encoder`, `Cube832.exists_qubitPerm_mul_encoder'`: the
  `[[8, 3, 2]]` encoder is the generic one, and its Hilbert-space phantom statement
  (`Cube832.exists_qubitPerm_mul_encoder`) is recovered as a corollary.
-/

open Matrix Module Finset

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Qubit permutations on the Hilbert space -/

/-- The permutation of the physical qubits along `σ` on the Hilbert space `ℂ^{F₂^ι}`: the
computational basis state `|f⟩` goes to `|f ∘ σ⟩` (arXiv:2601.20927, Def. `def:phantom_code`,
"implemented by a qubit permutation"). Its Heisenberg action on `X`-type Paulis is
`X(v) ↦ X(v ∘ σ)`. -/
def permQubits (σ : Equiv.Perm ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun g f => if f = g ∘ σ.symm then 1 else 0

/-- `P_σ ψ` evaluated at `g` is `ψ (g ∘ σ⁻¹)`. -/
theorem permQubits_mulVec (σ : Equiv.Perm ι) (ψ : (ι → F2) → ℂ) :
    permQubits σ *ᵥ ψ = fun g => ψ (g ∘ σ.symm) := by
  ext g
  simp [permQubits, mulVec, dotProduct]

/-- **A permutation automorphism maps coset states to coset states** (arXiv:2601.20927, Prop.
`prop:phantom_gateset_symplectic_css`, the commutation conditions): `P_σ |u + C_X⟩ =
|u ∘ σ + C_X⟩`. -/
theorem permQubits_mulVec_cosetState (C : CSSCode ι) {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ)
    (u : ι → F2) : permQubits σ *ᵥ C.cosetState u = C.cosetState (u ∘ σ) := by
  rw [permQubits_mulVec]
  funext g
  have hcomp : (g ∘ σ.symm - u) ∘ σ = g - u ∘ σ := by
    funext i
    simp
  have hiff : g ∘ σ.symm - u ∈ C.C_X ↔ g - u ∘ σ ∈ C.C_X := by
    rw [← hσ.1 (g ∘ σ.symm - u), hcomp]
  simp only [cosetState]
  by_cases h : g - u ∘ σ ∈ C.C_X
  · simp [h, hiff.2 h]
  · simp [h, mt hiff.1 h]

namespace IsLogicalBasis

variable {C : CSSCode ι} {lam : Type*} [Fintype lam] [DecidableEq lam] {lx lz : lam → ι → F2}
  (B : C.IsLogicalBasis lx lz)

include B

/-! ### Encoded states -/

/-- The `X`-type word `∑_j a_j x_j` of the logical computational basis state `|a⟩`
(arXiv:2601.20927, App. `app:basics/phantom_css`; Gottesman, eq. (5.4)). -/
def word (_ : C.IsLogicalBasis lx lz) (a : lam → F2) : ι → F2 :=
  ∑ j, a j • lx j

omit [DecidableEq ι] [DecidableEq lam] in
/-- The words of a logical basis lie in `C_Z^⊥`. -/
theorem word_mem (a : lam → F2) : B.word a ∈ C.C_Z.dual :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (B.lx_mem j)

omit [DecidableEq ι] [DecidableEq lam] in
/-- The `Z` logicals read off the coefficients of a word: `z_l ⬝ (∑_j a_j x_j) = a_l`. -/
theorem dotProduct_word (l : lam) (a : lam → F2) : lz l ⬝ᵥ B.word a = a l := by
  classical
  simp [word, dotProduct_sum, dotProduct_smul, B.lz_dotProduct_lx]

/-- The encoder of the CSS logical basis `B` (Gottesman, eq. (5.4)): column `a` is the
unnormalized coset state `|∑_j a_j x_j + C_X⟩`, the encoded computational basis state `|a⟩`. -/
noncomputable def encoder (B : C.IsLogicalBasis lx lz) : Matrix (ι → F2) (lam → F2) ℂ :=
  Matrix.of fun f a => C.cosetState (B.word a) f

omit [DecidableEq lam] in
/-- Every column of the encoder lies in the code space. -/
theorem encoder_col_mem_codeSpace (a : lam → F2) :
    (fun f => B.encoder f a) ∈ C.toStabCode.codeSpace :=
  cosetState_mem_codeSpace (B.word_mem a)

omit [DecidableEq lam] in
/-- Distinct columns of the encoder are orthogonal: distinct logical basis states lie in distinct
cosets of `C_X`. -/
theorem star_encoder_col_dotProduct_eq_zero {a a' : lam → F2} (h : a ≠ a') :
    star (fun f => B.encoder f a) ⬝ᵥ (fun f => B.encoder f a') = 0 := by
  refine star_cosetState_dotProduct_eq_zero fun hmem => h (funext fun l => ?_)
  have h0 : lz l ⬝ᵥ (B.word a - B.word a') = 0 := by
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 (B.lz_mem l) _ hmem
  rw [dotProduct_sub, B.dotProduct_word, B.dotProduct_word] at h0
  exact sub_eq_zero.1 h0

/-! ### Logical action of a permutation automorphism -/

/-- The logical permutation matrix `|a⟩ ↦ |a ᵥ* A⟩` of the binary matrix `A` acting on the
`X` logicals (`X̄_i ↦ ∏_j X̄_j^{A_{ij}}`) on the logical computational basis. -/
def logicalPerm (A : Matrix lam lam F2) : Matrix (lam → F2) (lam → F2) ℂ :=
  Matrix.of fun a' a => if a' = a ᵥ* A then 1 else 0

omit [DecidableEq ι] [DecidableEq lam] in
/-- **The word of `|a⟩` transported by `σ` is the word of `|a ᵥ* A(σ)⟩`** modulo
`X`-stabilizers (arXiv:2601.20927, Prop. `prop:only_cnot_circuits_css_logical_basis`). -/
theorem word_comp_sub_mem {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) (a : lam → F2) :
    B.word a ∘ σ - B.word (a ᵥ* permXMatrix lx lz σ) ∈ C.C_X := by
  classical
  refine C.mem_C_X_of_pairing lx lz B.lx_mem B.lz_mem B.lz_dotProduct_lx B.card_eq
    (Submodule.sub_mem _ (comp_mem_dual hσ.2 (B.word_mem a)) (B.word_mem _)) fun l => ?_
  rw [dotProduct_sub, B.dotProduct_word, sub_eq_zero]
  have hcomp : B.word a ∘ σ = ∑ j, a j • (lx j ∘ σ) := by
    funext i
    simp [word, Finset.sum_apply]
  rw [hcomp, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, vecMul]
  rfl

omit [DecidableEq lam] in
/-- **A permutation automorphism acts on the encoded basis states by its binary logical action**
(arXiv:2601.20927, Prop. `prop:phantom_gateset_symplectic_css`, Hilbert-space form): the
permutation sends `|a⟩` to `|a ᵥ* A(σ)⟩`. -/
theorem permQubits_mulVec_encoder_col {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) (a : lam → F2) :
    permQubits σ *ᵥ (fun f => B.encoder f a) =
      fun f => B.encoder f (a ᵥ* permXMatrix lx lz σ) := by
  change permQubits σ *ᵥ C.cosetState (B.word a) = C.cosetState (B.word _)
  rw [permQubits_mulVec_cosetState C hσ]
  exact cosetState_eq_of_sub_mem (B.word_comp_sub_mem hσ a)

/-- **Permutation automorphisms implement their logical action on the Hilbert space**
(arXiv:2601.20927, Def. `def:phantom_code` and Prop. `prop:phantom_gateset_symplectic_css`, for
every CSS code and every complete CSS logical basis): `P_σ · E = E · L(A(σ))`, with
`A(σ) = permXMatrix lx lz σ`. -/
theorem permQubits_mul_encoder {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) :
    permQubits σ * B.encoder = B.encoder * logicalPerm (permXMatrix lx lz σ) := by
  ext f a
  have := congrFun (B.permQubits_mulVec_encoder_col hσ a) f
  simp only [mulVec, dotProduct] at this
  simp only [Matrix.mul_apply, this, logicalPerm, of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype ι] [DecidableEq ι] B in
/-- The logical permutation of the transvection `1 + E_ab` (`a ≠ b`) is the logical `CNOT` with
control `a` and target `b`. -/
theorem logicalPerm_transvection {a b : lam} (hab : a ≠ b) :
    logicalPerm (transvection a b (1 : F2)) = Clifford.cnot a b := by
  ext s' s
  have hv : s ᵥ* transvection a b (1 : F2) = Function.update s b (s b + s a) := by
    funext l
    simp only [transvection, vecMul, dotProduct, Matrix.add_apply, Matrix.one_apply,
      single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hl : l = b
    · subst hl
      simp
    · simp [hl, Ne.symm hl]
  simp only [logicalPerm, Clifford.cnot, of_apply, hv]

/-- **A permutation whose binary action is a transvection is the logical `CNOT` on the encoded
states** (arXiv:2601.20927, Def. `def:phantom_code`): if `A(σ) = 1 + E_ab` then
`P_σ · E = E · CNOT_ab`. -/
theorem permQubits_mul_encoder_eq_cnot {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) {a b : lam}
    (hab : a ≠ b) (h : permXMatrix lx lz σ = transvection a b 1) :
    permQubits σ * B.encoder = B.encoder * Clifford.cnot a b := by
  rw [B.permQubits_mul_encoder hσ, h, logicalPerm_transvection hab]

/-- **Phantom codes on the Hilbert space** (arXiv:2601.20927, Def. `def:phantom_code`): in a
phantom basis every logical `CNOT_ab`, `a ≠ b`, is a physical qubit permutation on the encoded
states. -/
theorem PhantomIn.exists_permQubits_mul_encoder (h : B.PhantomIn) {a b : lam} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm ι, permQubits σ * B.encoder = B.encoder * Clifford.cnot a b := by
  obtain ⟨σ, hσ, hA⟩ := h a b hab
  exact ⟨σ, B.permQubits_mul_encoder_eq_cnot hσ hab hA⟩

/-- **Phantom codes realize every logical `CNOT` circuit on the Hilbert space**
(arXiv:2601.20927, App. `app:basics/addressable_cnots`): for every invertible `M` some qubit
permutation acts on the encoded states as `|a⟩ ↦ |a ᵥ* M⟩`. -/
theorem PhantomIn.exists_permQubits_mul_encoder_logicalPerm (h : B.PhantomIn)
    (M : Matrix lam lam F2) (hM : M.det ≠ 0) :
    ∃ σ : Equiv.Perm ι, permQubits σ * B.encoder = B.encoder * logicalPerm M := by
  obtain ⟨σ, hσ, hA⟩ := B.phantomIn_iff.1 h M hM
  exact ⟨σ, by rw [B.permQubits_mul_encoder hσ, hA]⟩

end IsLogicalBasis

/-- **Hypercube codes are phantom on the Hilbert space** (arXiv:2601.20927, Prop. *Hypercube
codes are phantom*, with Def. `def:phantom_code` read on the encoded states): on the
`[[2^D, D, 2]]` code every logical `CNOT_ab` is a qubit permutation. -/
theorem hypercube_exists_permQubits_mul_encoder (m : ℕ) {a b : Fin (m + 2)} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin (m + 2) → ZMod 2),
      permQubits σ * (isLogicalBasis_hypercube m).encoder =
        (isLogicalBasis_hypercube m).encoder * Clifford.cnot a b :=
  (hypercube_phantomIn m).exists_permQubits_mul_encoder _ hab

end CSSCode

namespace Cube832

/-- The `[[8, 3, 2]]` encoder of `Cube832` is the generic encoder of the hypercube logical basis
for `D = 3` (arXiv:2601.20927, Tab. `tab:gate_for_phantom_codes`). -/
theorem encoder_eq_hypercube_encoder : encoder = (CSSCode.isLogicalBasis_hypercube 1).encoder := by
  ext f a
  change logicalBasis a f = quantumReedMuller_0_1_3.cosetState _ f
  have hw : linWord a = (CSSCode.isLogicalBasis_hypercube 1).word a := by
    funext v
    simp [linWord, CSSCode.IsLogicalBasis.word, CSSCode.hypercubeX, Finset.sum_apply,
      Fin.sum_univ_three]
  rw [logicalBasis, hw]

/-- `Cube832.qubitPerm σ` is the generic permutation along `σ⁻¹`. -/
theorem qubitPerm_eq_permQubits (σ : Equiv.Perm (Fin 3 → ZMod 2)) :
    qubitPerm σ = CSSCode.permQubits σ.symm := by
  ext g f
  simp [qubitPerm, CSSCode.permQubits]

/-- The Hilbert-space phantom statement for `[[8, 3, 2]]` (`exists_qubitPerm_mul_encoder`) as a
corollary of the generic `CSSCode.hypercube_exists_permQubits_mul_encoder` (arXiv:2601.20927,
Def. `def:phantom_code`). -/
theorem exists_qubitPerm_mul_encoder' (k t : Fin 3) (h : k ≠ t) :
    ∃ σ : Equiv.Perm (Fin 3 → ZMod 2), qubitPerm σ * encoder = encoder * Clifford.cnot k t := by
  obtain ⟨σ, hσ⟩ := CSSCode.hypercube_exists_permQubits_mul_encoder 1 h
  refine ⟨σ.symm, ?_⟩
  rw [qubitPerm_eq_permQubits, Equiv.symm_symm, encoder_eq_hypercube_encoder]
  exact hσ

end Cube832

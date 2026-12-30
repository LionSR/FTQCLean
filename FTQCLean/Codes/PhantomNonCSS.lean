/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.PhantomHilbert
import FTQCLean.Clifford.Matrix.Gates
import Mathlib.Logic.Relation

/-!
# Non-CSS logical bases and minimal generating gate sets for phantom codes

arXiv:2601.20927 (phantom codes), Remark `remark:not_only_cnot_swap_non_css_logical_basis` and
the minimal generating gate-set remark (`docs/paper-gaps/koh26_phantom_codes_scope.tex`).

## Part 1: Non-CSS logical bases

In a CSS logical basis, every permutation automorphism of a CSS code implements a logical CNOT
circuit (`CSSCode.exists_permLogicalMatrix_eq_prod_cnot`,
`CSSCode.IsLogicalBasis.permQubits_mul_encoder`).
When one passes instead to a **non-CSS logical basis** — replacing the encoder `E = B.encoder` by
`E' = E * U` for a non-CSS logical unitary `U` (which preserves the code space and column
orthogonality) — the same physical qubit permutation `σ` implements the conjugated logical gate
`Uᴴ * L(A(σ)) * U`:

`P_σ * (E * U) = (E * U) * (Uᴴ * L(A(σ)) * U)`.

In particular, taking `U = Clifford.hadamard b` (a single-qubit non-CSS basis change exchanging
`X̄_b` and `Z̄_b`), any permutation automorphism implementing `CNOT_{a → b}` in the CSS basis
implements **`Clifford.cz a b`** directly on the physical Hilbert space:
`P_σ * E' = E' * Clifford.cz a b` (`CSSCode.IsLogicalBasis.permQubits_mul_nonCSSEncoder_eq_cz`).
Its binary symplectic matrix `Symp.czMatrix a b` is strictly non-block-diagonal
(`CSSCode.czMatrix_not_blockDiag`), proving that qubit permutations of CSS codes are not limited
to CNOT/SWAP circuits once non-CSS logical bases are allowed. This holds for every phantom code
(`CSSCode.IsLogicalBasis.PhantomIn.exists_permQubits_mul_nonCSSEncoder_eq_cz`), including every
hypercube code `[[2^D, D, 2]]` (`CSSCode.hypercube_exists_permQubits_nonCSS_cz`) and `[[8, 3, 2]]`
(`Cube832.exists_qubitPerm_nonCSS_cz`).

## Part 2: Minimal generating gate sets for phantomness (sharp bounds)

Checking `B.PhantomIn` naively requires `k(k - 1)` permutation automorphisms (every ordered pair
`CNOT_{a → b}`). Using the binary transvection identity `(T_{a,b} T_{b,c})² = T_{a,c}` for
pairwise distinct `a, b, c` (`Matrix.transvection_mul_transvection_sq`), we prove:

* **Strongly connected digraph criterion**
  (`CSSCode.IsLogicalBasis.phantomIn_of_stronglyConnected`):
  a CSS code is phantom as soon as the directed edges of *any* strongly connected digraph on the
  logical qubits are realized by permutation automorphisms.
* **Directed cycle of `k` CNOTs (`CSSCode.IsLogicalBasis.phantomIn_of_cycle`)**: on `Fin k`
  (`k ≥ 2`), just the `k` cyclic CNOTs `{CNOT_{i → i + 1 mod k}}` suffice for phantomness.
* **Bidirectional star of `2(k - 1)` CNOTs (`CSSCode.IsLogicalBasis.phantomIn_of_star`)**: just
  the CNOTs into and out of a single hub qubit suffice.
* **Two-generator characterization (`CSSCode.IsLogicalBasis.phantomIn_iff_cyclePerm_and_cnot`)**:
  on `Fin k` (`k ≥ 2`), a CSS code is phantom **if and only if** just **two** permutation
  automorphisms exist: the cyclic qubit shift `i ↦ i + 1 mod k` and one single `CNOT_{0 → 1}`.
* **Exact optimality of both bounds**:
  - Fewer than `k` directed CNOTs can *never* generate all logical CNOTs for `k ≥ 2`
    (`Matrix.not_all_transvections_of_card_lt`): some qubit is never a control, so its row is
    fixed as `e_a` by the entire generated submonoid.
  - A single permutation automorphism (one matrix in `GL(k, F₂)`) can *never* generate all
    logical CNOTs for `k ≥ 2` (`Matrix.not_all_transvections_of_single_gen`), since `GL(k, F₂)`
    is non-abelian.
-/

open Matrix Module Finset

namespace CSSCode

/-! ### Part 1: Non-CSS logical bases -/

section NonCSSBasis

variable {ι lam : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
variable {C : CSSCode ι} {lx lz : lam → ι → F2}

/-- A **general (possibly non-CSS) logical encoder** obtained by rotating a CSS logical basis `B`
by a logical unitary `U` (arXiv:2601.20927, Remark
`remark:not_only_cnot_swap_non_css_logical_basis`). -/
noncomputable def IsLogicalBasis.nonCSSEncoder (B : C.IsLogicalBasis lx lz)
    (U : Matrix (lam → F2) (lam → F2) ℂ) : Matrix (ι → F2) (lam → F2) ℂ :=
  B.encoder * U

/-- Every column of `B.nonCSSEncoder U` still lies in the code space of `C`. -/
theorem IsLogicalBasis.nonCSSEncoder_col_mem_codeSpace (B : C.IsLogicalBasis lx lz)
    (U : Matrix (lam → F2) (lam → F2) ℂ) (a : lam → F2) :
    (fun f => B.nonCSSEncoder U f a) ∈ C.toStabCode.codeSpace := by
  have hcol : (fun f => B.nonCSSEncoder U f a) =
      ∑ b : lam → F2, U b a • (fun f => B.encoder f b) := by
    funext f
    simp only [IsLogicalBasis.nonCSSEncoder, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  rw [hcol]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (B.encoder_col_mem_codeSpace b)

omit [DecidableEq lam] in
/-- Columns of `B.encoder` have equal positive squared norm `|C_X|` and are pairwise orthogonal, so
`B.encoderᴴ * B.encoder = |C_X| • 1`. -/
theorem IsLogicalBasis.conjTranspose_encoder_mul_encoder (B : C.IsLogicalBasis lx lz) :
    B.encoderᴴ * B.encoder =
      (Nat.card C.C_X : ℂ) • (1 : Matrix (lam → F2) (lam → F2) ℂ) := by
  classical
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  change (star (fun f => B.encoder f a)) ⬝ᵥ (fun f => B.encoder f b) = _
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, mul_one]
    change star (C.cosetState (B.word a)) ⬝ᵥ C.cosetState (B.word a) = _
    simp only [dotProduct, Pi.star_apply, cosetState]
    have hterm : ∀ f : ι → F2,
        star (if f - B.word a ∈ C.C_X then (1 : ℂ) else 0) *
            (if f - B.word a ∈ C.C_X then 1 else 0) =
          if f - B.word a ∈ C.C_X then 1 else 0 := fun f => by
      by_cases hf : f - B.word a ∈ C.C_X
      · simp [hf]
      · simp [hf]
    simp_rw [hterm, Finset.sum_boole]
    have hbij : #{f : ι → F2 | f - B.word a ∈ C.C_X} = Fintype.card C.C_X := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf => ⟨f - B.word a, (Finset.mem_filter.1 hf).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro f₁ _ f₂ _ h
        have h' : f₁ - B.word a = f₂ - B.word a := congrArg Subtype.val h
        simpa using congrArg (· + B.word a) h'
      · intro v _
        refine ⟨v.val + B.word a, ?_, ?_⟩
        · simp [v.property]
        · ext1; simp
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hbij
  · simp only [hab, ite_false, mul_zero]
    exact B.star_encoder_col_dotProduct_eq_zero hab

/-- Distinct columns of `B.nonCSSEncoder U` remain orthogonal for any unitary `U`. -/
theorem IsLogicalBasis.star_nonCSSEncoder_col_dotProduct_eq_zero (B : C.IsLogicalBasis lx lz)
    {U : Matrix (lam → F2) (lam → F2) ℂ} (hU : U ∈ Matrix.unitaryGroup (lam → F2) ℂ)
    {a b : lam → F2} (hab : a ≠ b) :
    star (fun f => B.nonCSSEncoder U f a) ⬝ᵥ (fun f => B.nonCSSEncoder U f b) = 0 := by
  have hprod : (B.nonCSSEncoder U)ᴴ * B.nonCSSEncoder U =
      (Nat.card C.C_X : ℂ) • (1 : Matrix (lam → F2) (lam → F2) ℂ) := by
    have hUU' : Uᴴ * U = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU
    rw [IsLogicalBasis.nonCSSEncoder, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc B.encoderᴴ, B.conjTranspose_encoder_mul_encoder, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hUU']
  have hentry := congrArg (fun M => M a b) hprod
  simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply, hab]
    using hentry

/-- **Logical action of a qubit permutation in a non-CSS logical basis** (arXiv:2601.20927,
Remark `remark:not_only_cnot_swap_non_css_logical_basis`): if `E' = B.encoder * U` with `U`
unitary, then a permutation automorphism `σ` implements `Uᴴ * L(A(σ)) * U` on `E'`. -/
theorem IsLogicalBasis.permQubits_mul_nonCSSEncoder (B : C.IsLogicalBasis lx lz)
    {U : Matrix (lam → F2) (lam → F2) ℂ} (hU : U ∈ Matrix.unitaryGroup (lam → F2) ℂ)
    {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) :
    permQubits σ * B.nonCSSEncoder U =
      B.nonCSSEncoder U * (Uᴴ * logicalPerm (permXMatrix lx lz σ) * U) := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  calc permQubits σ * B.nonCSSEncoder U
      = (permQubits σ * B.encoder) * U := by rw [IsLogicalBasis.nonCSSEncoder, Matrix.mul_assoc]
    _ = B.encoder * logicalPerm (permXMatrix lx lz σ) * U := by
        rw [B.permQubits_mul_encoder hσ]
    _ = B.encoder * (1 : Matrix (lam → F2) (lam → F2) ℂ) *
          logicalPerm (permXMatrix lx lz σ) * U := by rw [Matrix.mul_one]
    _ = B.encoder * (U * Uᴴ) * logicalPerm (permXMatrix lx lz σ) * U := by rw [hUU]
    _ = B.nonCSSEncoder U * (Uᴴ * logicalPerm (permXMatrix lx lz σ) * U) := by
        simp only [IsLogicalBasis.nonCSSEncoder, Matrix.mul_assoc]

/-- The Hadamard matrix on qubit `b` is Hermitian. -/
theorem conjTranspose_hadamard (b : lam) :
    (Clifford.hadamard b)ᴴ = Clifford.hadamard b := by
  rw [Clifford.hadamard, Qubit.onSite_conjTranspose]
  congr 1
  ext i j
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [Qubit.hadamard, Matrix.conjTranspose_apply, hstar]

/-- **A qubit permutation implements logical `CZ` in a non-CSS logical basis** (arXiv:2601.20927,
Remark `remark:not_only_cnot_swap_non_css_logical_basis`): in the Hadamard-rotated (non-CSS)
logical basis `E' = B.nonCSSEncoder (Clifford.hadamard b)`, any permutation automorphism `σ`
whose CSS action is `CNOT_{a → b}` (`a ≠ b`) acts on the physical Hilbert space as
`P_σ * E' = E' * Clifford.cz a b`. -/
theorem IsLogicalBasis.permQubits_mul_nonCSSEncoder_eq_cz (B : C.IsLogicalBasis lx lz)
    {σ : Equiv.Perm ι} (hσ : C.IsPermAut σ) {a b : lam} (hab : a ≠ b)
    (hA : permXMatrix lx lz σ = transvection a b 1) :
    permQubits σ * B.nonCSSEncoder (Clifford.hadamard b) =
      B.nonCSSEncoder (Clifford.hadamard b) * Clifford.cz a b := by
  rw [B.permQubits_mul_nonCSSEncoder (Clifford.hadamard_mem_unitaryGroup b) hσ, hA,
    logicalPerm_transvection hab, conjTranspose_hadamard b, ← Clifford.cz_eq a b hab]

/-- **Every phantom code realizes logical `CZ` via qubit permutations in a non-CSS logical basis**
(arXiv:2601.20927, Remark `remark:not_only_cnot_swap_non_css_logical_basis`). -/
theorem IsLogicalBasis.PhantomIn.exists_permQubits_mul_nonCSSEncoder_eq_cz
    {B : C.IsLogicalBasis lx lz} (h : B.PhantomIn) {a b : lam} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm ι,
      permQubits σ * B.nonCSSEncoder (Clifford.hadamard b) =
        B.nonCSSEncoder (Clifford.hadamard b) * Clifford.cz a b := by
  obtain ⟨σ, hσ, hA⟩ := h a b hab
  exact ⟨σ, B.permQubits_mul_nonCSSEncoder_eq_cz hσ hab hA⟩

/-- **Witness on every hypercube code `[[2^D, D, 2]]` (`D ≥ 2`)**: in the non-CSS logical basis
rotated by `H_b`, every `CZ_{a, b}` (`a ≠ b`) is implemented by a physical qubit permutation. -/
theorem hypercube_exists_permQubits_nonCSS_cz (m : ℕ) {a b : Fin (m + 2)} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin (m + 2) → ZMod 2),
      permQubits σ * (isLogicalBasis_hypercube m).nonCSSEncoder (Clifford.hadamard b) =
        (isLogicalBasis_hypercube m).nonCSSEncoder (Clifford.hadamard b) * Clifford.cz a b :=
  (hypercube_phantomIn m).exists_permQubits_mul_nonCSSEncoder_eq_cz hab

omit [Fintype lam] in
/-- **Symplectic witness**: `Symp.czMatrix a b` (`a ≠ b`) is strictly non-block-diagonal (its
lower-left `X → Z` block is nonzero), hence cannot be implemented by any CNOT/SWAP circuit. -/
theorem czMatrix_not_blockDiag {a b : lam} (hab : a ≠ b) :
    ¬ ∃ (A B : Matrix lam lam F2), Symp.czMatrix a b = fromBlocks A 0 0 B := by
  rintro ⟨A, B, h⟩
  have hentry := congrArg (fun M => M (Sum.inr b) (Sum.inl a)) h
  simp [Symp.czMatrix, hab.symm] at hentry

/-- In the binary symplectic picture, conjugating `CNOT_{a → b}` by the non-CSS basis change
`H_b` gives `Symp.czMatrix a b`, which is non-block-diagonal. -/
theorem symplectic_conj_cnot_eq_cz {a b : lam} (hab : a ≠ b) :
    (PauliAut.hadamard b).symplecticMatrix * (PauliAut.cnot a b hab).symplecticMatrix *
        (PauliAut.hadamard b).symplecticMatrix =
      Symp.czMatrix a b := by
  rw [← PauliAut.symplecticMatrix_mul, ← PauliAut.symplecticMatrix_mul,
    ← PauliAut.cz_eq a b hab, PauliAut.symplecticMatrix_cz]

end NonCSSBasis

end CSSCode

namespace Cube832

/-- **Concrete witness on the `[[8, 3, 2]]` code** (arXiv:2601.20927, Remark
`remark:not_only_cnot_swap_non_css_logical_basis`): in the non-CSS logical basis
`encoder * Clifford.hadamard t`, every `CZ_{k, t}` (`k ≠ t`) is implemented by a physical qubit
permutation. -/
theorem exists_qubitPerm_nonCSS_cz (k t : Fin 3) (h : k ≠ t) :
    ∃ σ : Equiv.Perm (Fin 3 → ZMod 2),
      qubitPerm σ * (encoder * Clifford.hadamard t) =
        (encoder * Clifford.hadamard t) * Clifford.cz k t := by
  obtain ⟨σ, hσ⟩ := CSSCode.hypercube_exists_permQubits_nonCSS_cz 1 h
  refine ⟨σ.symm, ?_⟩
  rw [qubitPerm_eq_permQubits, Equiv.symm_symm, encoder_eq_hypercube_encoder]
  exact hσ

end Cube832

/-! ### Part 2: Minimal generating gate sets for phantomness and sharp optimality -/

namespace Matrix

variable {lam : Type*} [Fintype lam] [DecidableEq lam]

/-- **Transvection square identity over `F₂`**: for pairwise distinct `a, b, c`,
`(T_{a, b} * T_{b, c}) * (T_{a, b} * T_{b, c}) = T_{a, c}`. -/
theorem transvection_mul_transvection_sq {a b c : lam} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    (transvection a b (1 : F2) * transvection b c 1) *
        (transvection a b 1 * transvection b c 1) =
      transvection a c 1 := by
  let Eab : Matrix lam lam F2 := Matrix.single a b 1
  let Ebc : Matrix lam lam F2 := Matrix.single b c 1
  let Eac : Matrix lam lam F2 := Matrix.single a c 1
  have hba : b ≠ a := hab.symm
  have hcb : c ≠ b := hbc.symm
  have hca : c ≠ a := hac.symm
  have h_ab_bc : Eab * Ebc = Eac := by simp [Eab, Ebc, Eac, Matrix.single_mul_single_same]
  have h_ab_ab : Eab * Eab = 0 := Matrix.single_mul_single_of_ne (1 : F2) a b a hba 1
  have h_bc_bc : Ebc * Ebc = 0 := Matrix.single_mul_single_of_ne (1 : F2) b c b hcb 1
  have h_ac_ac : Eac * Eac = 0 := Matrix.single_mul_single_of_ne (1 : F2) a c a hca 1
  have h_bc_ab : Ebc * Eab = 0 := Matrix.single_mul_single_of_ne (1 : F2) b c a hca 1
  have h_ab_ac : Eab * Eac = 0 := Matrix.single_mul_single_of_ne (1 : F2) a b a hba 1
  have h_ac_ab : Eac * Eab = 0 := Matrix.single_mul_single_of_ne (1 : F2) a c a hca 1
  have h_bc_ac : Ebc * Eac = 0 := Matrix.single_mul_single_of_ne (1 : F2) b c a hca 1
  have h_ac_bc : Eac * Ebc = 0 := Matrix.single_mul_single_of_ne (1 : F2) a c b hcb 1
  have hprod : transvection a b (1 : F2) * transvection b c 1 = 1 + (Eab + Ebc + Eac) := by
    change (1 + Eab) * (1 + Ebc) = 1 + (Eab + Ebc + Eac)
    rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, h_ab_bc]
    abel
  have hself : ∀ M : Matrix lam lam F2, M + M = 0 := fun M => by
    ext i j; exact CharTwo.add_self_eq_zero _
  rw [hprod]
  set N := Eab + Ebc + Eac with hN
  have hN2 : N * N = Eac := by
    rw [hN]
    simp only [add_mul, mul_add, h_ab_ab, h_ab_bc, h_ab_ac, h_bc_ab, h_bc_bc, h_bc_ac,
      h_ac_ab, h_ac_bc, h_ac_ac, zero_add, add_zero]
  calc (1 + N) * (1 + N)
      = 1 * (1 + N) + N * (1 + N) := add_mul 1 N (1 + N)
    _ = (1 + N) + (N + N * N) := by rw [Matrix.one_mul, mul_add, Matrix.mul_one]
    _ = 1 + (N + N) + N * N := by abel
    _ = 1 + Eac := by rw [hself N, add_zero, hN2]
    _ = transvection a c 1 := rfl

/-- Conjugating a transvection by a permutation matrix relabels its control and target. -/
theorem permMatrix_conj_transvection (π : Equiv.Perm lam) (a b : lam) :
    (π.toPEquiv.toMatrix : Matrix lam lam F2) * transvection a b (1 : F2) *
        (π.symm.toPEquiv.toMatrix : Matrix lam lam F2) =
      transvection (π.symm a) (π.symm b) 1 := by
  ext i j
  have h1 : ∀ (M : Matrix lam lam F2) (r s : lam),
      ((π.toPEquiv.toMatrix : Matrix lam lam F2) * M) r s = M (π r) s := fun M r s => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π r)]
    · simp [PEquiv.toMatrix_apply]
    · intro k _ hk
      simp [PEquiv.toMatrix_apply, Ne.symm hk]
    · simp
  have h2 : ∀ (M : Matrix lam lam F2) (r s : lam),
      (M * (π.symm.toPEquiv.toMatrix : Matrix lam lam F2)) r s = M r (π s) := fun M r s => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π s)]
    · simp [PEquiv.toMatrix_apply]
    · intro k _ hk
      have : π.symm k ≠ s := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
      simp [PEquiv.toMatrix_apply, this]
    · simp
  rw [h2, h1]
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  have heq : (π i = π j) ↔ (i = j) := π.injective.eq_iff
  have ha : (a = π i) ↔ (π.symm a = i) := by rw [eq_comm, ← Equiv.eq_symm_apply, eq_comm]
  have hb : (b = π j) ↔ (π.symm b = j) := by rw [eq_comm, ← Equiv.eq_symm_apply, eq_comm]
  simp only [heq, ha, hb]

/-- **Sharp lower bound on CNOT generating sets (`< |lam|` CNOTs never suffice)** (arXiv:2601.20927,
minimal gate-set remark): for `2 ≤ |lam|`, any set `S` of fewer than `|lam|` directed CNOT gates
leaves some qubit `a` never acting as a control, so the `a`-th row of every product from `S` stays
`e_a`; hence `S` cannot generate `CNOT_{a → b}` for any `b ≠ a`. -/
theorem not_all_transvections_of_card_lt (hcard : 2 ≤ Fintype.card lam)
    (S : Finset (CNOTIndex lam)) (hS : #S < Fintype.card lam) :
    ∃ a b : lam, a ≠ b ∧
      ∀ L : List (CNOTIndex lam), (∀ p ∈ L, p ∈ S) →
        (L.map fun p => transvection p.val.1 p.val.2 (1 : F2)).prod ≠
          transvection a b 1 := by
  have hcontrols : #(S.image fun p => p.val.1) < #(univ : Finset lam) := by
    calc #(S.image fun p => p.val.1) ≤ #S := card_image_le
      _ < Fintype.card lam := hS
      _ = #(univ : Finset lam) := (card_univ).symm
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcontrols
  have ha_ctrl : ∀ p ∈ S, p.val.1 ≠ a := fun p hp hpa => ha (mem_image.2 ⟨p, hp, hpa⟩)
  have hne_univ : 1 < Fintype.card lam := by omega
  obtain ⟨b, hab⟩ := Fintype.exists_ne_of_one_lt_card hne_univ a
  have hprod_row : ∀ L : List (CNOTIndex lam), (∀ p ∈ L, p ∈ S) → ∀ j : lam,
      (L.map fun p => transvection p.val.1 p.val.2 (1 : F2)).prod a j =
        if a = j then 1 else 0 := by
    intro L
    induction L with
    | nil => intro _ j; simp [Matrix.one_apply]
    | cons p L' ih =>
      intro hL j
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      have hna : p.val.1 ≠ a := ha_ctrl p (hL p List.mem_cons_self)
      have hp : ∀ k : lam,
          transvection p.val.1 p.val.2 (1 : F2) a k = if a = k then 1 else 0 := by
        intro k
        simp [transvection, Matrix.one_apply, hna]
      simp_rw [hp]
      rw [Finset.sum_eq_single a]
      · simp [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) j]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
  refine ⟨a, b, hab.symm, fun L hL hEq => ?_⟩
  have h1 := congrArg (fun M => M a b) hEq
  rw [hprod_row L hL b] at h1
  simp [transvection, hab.symm] at h1

/-- **Sharp lower bound on arbitrary generators (`1` generator never suffices for `|lam| ≥ 2`)**:
for `2 ≤ |lam|`, `GL(lam, F₂)` is non-abelian (`T_{a,b} T_{b,a} ≠ T_{b,a} T_{a,b}`), so no
single matrix `M` can generate all CNOT transvections as powers `M^r`. -/
theorem not_all_transvections_of_single_gen (hcard : 2 ≤ Fintype.card lam)
    (M : Matrix lam lam F2) :
    ¬ ∀ a b : lam, a ≠ b → ∃ r : ℕ, M ^ r = transvection a b 1 := by
  intro h
  have hne : 1 < Fintype.card lam := by omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card lam)
  obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card hne a
  have hab : a ≠ b := hba.symm
  obtain ⟨r₁, hr₁⟩ := h a b hab
  obtain ⟨r₂, hr₂⟩ := h b a hba
  have hcomm : transvection a b (1 : F2) * transvection b a (1 : F2) =
      transvection b a (1 : F2) * transvection a b (1 : F2) := by
    rw [← hr₁, ← hr₂, ← pow_add, ← pow_add, add_comm]
  have hentry := congrArg (fun N => N a a) hcomm
  have hlhs : (transvection a b (1 : F2) * transvection b a (1 : F2)) a a = 0 := by
    rw [Matrix.mul_apply]
    have hpt : ∀ k : lam,
        transvection a b (1 : F2) a k * transvection b a (1 : F2) k a =
          (if k = a then 1 else 0) + (if k = b then 1 else 0) := by
      intro k
      rcases eq_or_ne k a with rfl | hka
      · simp [transvection, hab, hba]
      · rcases eq_or_ne k b with rfl | hkb
        · simp [transvection, hab, hba]
        · simp [transvection, hka, hkb, hka.symm, hkb.symm]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact CharTwo.add_self_eq_zero 1
  have hrhs : (transvection b a (1 : F2) * transvection a b (1 : F2)) a a = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [transvection, hba]
    · intro k _ hka
      simp [transvection, hka, Ne.symm hka]
    · simp
  rw [hlhs, hrhs] at hentry
  exact zero_ne_one hentry

end Matrix

namespace CSSCode

namespace IsLogicalBasis

variable {ι lam : Type*} [Fintype ι] [Fintype lam] [DecidableEq lam]
variable {C : CSSCode ι} {lx lz : lam → ι → F2}

/-- **Strongly connected digraph criterion for phantomness** (arXiv:2601.20927, minimal gate-set
remark): if `E` is any strongly connected directed graph on the logical qubits `lam` such that
every directed edge `(u, v)` (`u ≠ v`) is implemented by a permutation automorphism acting as
`CNOT_{u → v}`, then `B` is phantom (every logical `CNOT_{a → b}` and every invertible logical
`CNOT` circuit is implemented by a permutation automorphism). -/
theorem phantomIn_of_stronglyConnected (B : C.IsLogicalBasis lx lz) (E : lam → lam → Prop)
    (hEdge : ∀ u v, E u v → u ≠ v →
      ∃ σ : Equiv.Perm ι, C.IsPermAut σ ∧ permXMatrix lx lz σ = transvection u v 1)
    (hConn : ∀ a b : lam, Relation.ReflTransGen E a b) : B.PhantomIn := by
  intro a b hab
  have hpath : ∀ x y : lam, Relation.ReflTransGen E x y → x ≠ y →
      ∃ σ : Equiv.Perm ι, C.IsPermAut σ ∧ permXMatrix lx lz σ = transvection x y 1 := by
    intro x y hxy
    induction hxy with
    | refl => intro h; exact absurd rfl h
    | @tail y z hxy hyz ih =>
      intro hxz
      by_cases hxy_eq : x = y
      · subst hxy_eq; exact hEdge x z hyz hxz
      · by_cases hyz_eq : y = z
        · subst hyz_eq; exact ih hxy_eq
        · obtain ⟨σ₁, hσ₁, hA₁⟩ := ih hxy_eq
          obtain ⟨σ₂, hσ₂, hA₂⟩ := hEdge y z hyz hyz_eq
          refine ⟨(σ₁ * σ₂) * (σ₁ * σ₂),
            (hσ₁.mul hσ₂).mul (hσ₁.mul hσ₂), ?_⟩
          rw [B.permXMatrix_mul (hσ₁.mul hσ₂) (hσ₁.mul hσ₂),
            B.permXMatrix_mul hσ₁ hσ₂,
            hA₁, hA₂, Matrix.transvection_mul_transvection_sq hxy_eq hyz_eq hxz]
  exact hpath a b (hConn a b) hab

/-- **Minimal pure-CNOT generating set (`k` cyclic CNOTs)** (arXiv:2601.20927, minimal gate-set
remark): on `k ≥ 2` logical qubits (`Fin k`), a CSS code is phantom as soon as the `k` cyclic
CNOTs `CNOT_{i → i + 1 (mod k)}` are implemented by permutation automorphisms. Together with
`Matrix.not_all_transvections_of_card_lt`, `k` is the exact minimum number of CNOT gates. -/
theorem phantomIn_of_cycle {k : ℕ} (hk : 2 ≤ k)
    {lx lz : Fin k → ι → F2} (B : C.IsLogicalBasis lx lz)
    (hcyc : ∀ i : Fin k, ∃ σ : Equiv.Perm ι, C.IsPermAut σ ∧
      permXMatrix lx lz σ = transvection i ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ 1) :
    B.PhantomIn := by
  let step : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let E : Fin k → Fin k → Prop := fun u v => v = step u
  refine B.phantomIn_of_stronglyConnected E ?_ ?_
  · intro u v huv _
    subst huv
    exact hcyc u
  · intro a b
    have hpow : ∀ m : ℕ, Relation.ReflTransGen E a
        ⟨(a.val + m) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro m
      induction m with
      | zero =>
        have : (⟨(a.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = a := by
          ext; simp [Nat.mod_eq_of_lt a.isLt]
        rw [this]
      | succ m ih =>
        refine Relation.ReflTransGen.tail ih ?_
        change (⟨(a.val + (m + 1)) % k, _⟩ : Fin k) = step ⟨(a.val + m) % k, _⟩
        ext
        dsimp only [step]
        rw [Nat.mod_add_mod, add_assoc]
    have hreach := hpow ((b.val + k - a.val) % k)
    have hval : (a.val + (b.val + k - a.val) % k) % k = b.val := by
      rw [Nat.add_mod_mod]
      have hge : a.val ≤ b.val + k := by omega
      have hsum : a.val + (b.val + k - a.val) = b.val + k := Nat.add_sub_of_le hge
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hfin :
        (⟨(a.val + (b.val + k - a.val) % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = b :=
      Fin.ext hval
    rwa [hfin] at hreach

/-- **Bidirectional star generating set (`2(k - 1)` CNOTs)** (arXiv:2601.20927, minimal gate-set
remark): if all CNOTs into and out of a single hub qubit `root` are permutation automorphisms,
then the code is phantom. -/
theorem phantomIn_of_star (B : C.IsLogicalBasis lx lz) (root : lam)
    (hout : ∀ b : lam, b ≠ root → ∃ σ : Equiv.Perm ι, C.IsPermAut σ ∧
      permXMatrix lx lz σ = transvection root b 1)
    (hin : ∀ a : lam, a ≠ root → ∃ σ : Equiv.Perm ι, C.IsPermAut σ ∧
      permXMatrix lx lz σ = transvection a root 1) : B.PhantomIn := by
  let E : lam → lam → Prop := fun u v => (u = root ∧ v ≠ root) ∨ (v = root ∧ u ≠ root)
  refine B.phantomIn_of_stronglyConnected E ?_ ?_
  · intro u v huv _
    rcases huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · subst hu; exact hout v hv
    · subst hv; exact hin u hu
  · intro a b
    by_cases ha : a = root
    · subst a
      by_cases hb : b = root
      · subst b; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, hb⟩)
    · by_cases hb : b = root
      · subst b; exact Relation.ReflTransGen.single (Or.inr ⟨rfl, ha⟩)
      · exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (r := E) (Or.inr ⟨rfl, ha⟩))
          (Relation.ReflTransGen.single (r := E) (Or.inl ⟨rfl, hb⟩))

/-- The cyclic shift permutation `i ↦ i - 1 (mod k)` whose inverse is `i ↦ i + 1 (mod k)`. -/
def cycleShiftEquiv {k : ℕ} (hk : 0 < k) : Equiv.Perm (Fin k) where
  toFun i := ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩
  invFun i := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h0 : i.val = 0
    · simp only [h0, zero_add]
      have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2, Nat.mod_self]
    · have h1 : (i.val + k - 1) % k = i.val - 1 := by
        have : i.val + k - 1 = (i.val - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : i.val - 1 + 1 = i.val := by omega
      rw [this, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp only
    by_cases htop : i.val + 1 = k
    · rw [htop, Nat.mod_self]
      have : (0 + k - 1) % k = k - 1 := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
    · have hlt : i.val + 1 < k := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : i.val + 1 + k - 1 = i.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- **Two-generator characterization of phantom codes** (arXiv:2601.20927, minimal gate-set
remark): for `k ≥ 2`, a CSS code on `Fin k` logical qubits is phantom **if and only if** just
**two** permutation automorphisms exist: the cyclic shift `cycleShiftEquiv` and the single
`CNOT_{0 → 1}`. Together with `Matrix.not_all_transvections_of_single_gen`, `2` is the exact
minimum number of permutation automorphism generators. -/
theorem phantomIn_iff_cyclePerm_and_cnot {k : ℕ} (hk : 2 ≤ k)
    {lx lz : Fin k → ι → F2} (B : C.IsLogicalBasis lx lz) :
    B.PhantomIn ↔
      (∃ σ_cyc : Equiv.Perm ι, C.IsPermAut σ_cyc ∧
        permXMatrix lx lz σ_cyc = ((cycleShiftEquiv (by omega : 0 < k)).toPEquiv.toMatrix :
          Matrix (Fin k) (Fin k) F2)) ∧
      (∃ σ_01 : Equiv.Perm ι, C.IsPermAut σ_01 ∧
        permXMatrix lx lz σ_01 = transvection ⟨0, by omega⟩ ⟨1, by omega⟩ 1) := by
  let π := cycleShiftEquiv (by omega : 0 < k)
  let P : Matrix (Fin k) (Fin k) F2 := π.toPEquiv.toMatrix
  have hpermMul : ∀ σ τ : Equiv.Perm (Fin k),
      (σ.toPEquiv.toMatrix : Matrix (Fin k) (Fin k) F2) * τ.toPEquiv.toMatrix =
        (τ * σ).toPEquiv.toMatrix := fun σ τ => by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]; rfl
  constructor
  · intro hP
    refine ⟨?_, hP ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])⟩
    have hdet : P.det ≠ 0 := by
      have hmul : P * (π.symm.toPEquiv.toMatrix : Matrix (Fin k) (Fin k) F2) = 1 := by
        rw [hpermMul]
        have h1 : π.symm * π = 1 := inv_mul_cancel π
        rw [h1]
        exact PEquiv.toMatrix_refl
      exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
    exact B.phantomIn_iff.1 hP P hdet
  · rintro ⟨⟨σ_cyc, hσ_cyc, hA_cyc⟩, ⟨σ_01, hσ_01, hA_01⟩⟩
    have hpow : ∀ m : ℕ, ∃ τ : Equiv.Perm ι, C.IsPermAut τ ∧
        permXMatrix lx lz τ = ((π ^ m).toPEquiv.toMatrix : Matrix (Fin k) (Fin k) F2) := by
      intro m
      induction m with
      | zero =>
        refine ⟨1, isPermAut_one C, ?_⟩
        rw [B.permXMatrix_one, pow_zero]
        exact (PEquiv.toMatrix_refl).symm
      | succ m ih =>
        obtain ⟨τ, hτ, hAτ⟩ := ih
        refine ⟨τ * σ_cyc, hτ.mul hσ_cyc, ?_⟩
        rw [B.permXMatrix_mul hτ hσ_cyc, hAτ, hA_cyc, hpermMul, ← pow_succ']
    have hinv_cyc : ∃ σ_inv : Equiv.Perm ι, C.IsPermAut σ_inv ∧
        permXMatrix lx lz σ_inv = (π.symm.toPEquiv.toMatrix : Matrix (Fin k) (Fin k) F2) := by
      have hσ_symm : C.IsPermAut σ_cyc.symm := ⟨fun v => by
          have := (hσ_cyc.1 (v ∘ σ_cyc.symm)).symm
          rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at this,
        fun v => by
          have := (hσ_cyc.2 (v ∘ σ_cyc.symm)).symm
          rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at this⟩
      refine ⟨σ_cyc.symm, hσ_symm, ?_⟩
      have hprod : permXMatrix lx lz σ_cyc * permXMatrix lx lz σ_cyc.symm = 1 := by
        rw [← B.permXMatrix_mul hσ_cyc hσ_symm]
        have h1 : σ_cyc * σ_cyc.symm = 1 := mul_inv_cancel σ_cyc
        rw [h1, B.permXMatrix_one]
      have hPinv : (π.symm.toPEquiv.toMatrix : Matrix (Fin k) (Fin k) F2) * P = 1 := by
        rw [hpermMul]
        have h1 : π * π.symm = 1 := mul_inv_cancel π
        rw [h1]
        exact PEquiv.toMatrix_refl
      calc permXMatrix lx lz σ_cyc.symm
          = 1 * permXMatrix lx lz σ_cyc.symm := (Matrix.one_mul _).symm
        _ = ((π.symm.toPEquiv.toMatrix : Matrix (Fin k) (Fin k) F2) * P) *
              permXMatrix lx lz σ_cyc.symm := by rw [hPinv]
        _ = (π.symm.toPEquiv.toMatrix : Matrix (Fin k) (Fin k) F2) *
              (permXMatrix lx lz σ_cyc * permXMatrix lx lz σ_cyc.symm) := by
            rw [Matrix.mul_assoc, hA_cyc]
        _ = (π.symm.toPEquiv.toMatrix : Matrix (Fin k) (Fin k) F2) := by
            rw [hprod, Matrix.mul_one]
    obtain ⟨σ_inv, hσ_inv, hA_inv⟩ := hinv_cyc
    have hpow_inv : ∀ m : ℕ, ∃ τ : Equiv.Perm ι, C.IsPermAut τ ∧
        permXMatrix lx lz τ = (((π ^ m).symm).toPEquiv.toMatrix : Matrix (Fin k) (Fin k) F2) := by
      intro m
      induction m with
      | zero =>
        refine ⟨1, isPermAut_one C, ?_⟩
        rw [B.permXMatrix_one, pow_zero]
        exact (PEquiv.toMatrix_refl).symm
      | succ m ih =>
        obtain ⟨τ, hτ, hAτ⟩ := ih
        refine ⟨σ_inv * τ, hσ_inv.mul hτ, ?_⟩
        rw [B.permXMatrix_mul hσ_inv hτ, hA_inv, hAτ, hpermMul]
        congr 2
        change (π ^ m)⁻¹ * π⁻¹ = (π ^ (m + 1))⁻¹
        rw [pow_succ', _root_.mul_inv_rev]
    have hiter : ∀ m : ℕ, ∀ x : Fin k,
        ((π ^ m).symm x).val = (x.val + m) % k := by
      intro m
      induction m with
      | zero =>
        intro x
        change ((1 : Equiv.Perm (Fin k)).symm x).val = (x.val + 0) % k
        rw [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, add_zero,
          Nat.mod_eq_of_lt x.isLt]
      | succ m ih =>
        intro x
        have hstep : (π ^ (m + 1)).symm x = π.symm ((π ^ m).symm x) := by
          change ((π ^ (m + 1))⁻¹ : Equiv.Perm (Fin k)) x = (π⁻¹ * (π ^ m)⁻¹) x
          rw [pow_succ, _root_.mul_inv_rev]
        rw [hstep]
        change (((π ^ m).symm x).val + 1) % k = (x.val + (m + 1)) % k
        rw [ih x, Nat.mod_add_mod, add_assoc]
    refine B.phantomIn_of_cycle hk fun i => ?_
    obtain ⟨τ₁, hτ₁, hA₁⟩ := hpow i.val
    obtain ⟨τ₂, hτ₂, hA₂⟩ := hpow_inv i.val
    refine ⟨τ₁ * σ_01 * τ₂, (hτ₁.mul hσ_01).mul hτ₂, ?_⟩
    rw [B.permXMatrix_mul (hτ₁.mul hσ_01) hτ₂, B.permXMatrix_mul hτ₁ hσ_01,
      hA₁, hA_01, hA₂, Matrix.permMatrix_conj_transvection]
    have h0 : (π ^ i.val).symm ⟨0, by omega⟩ = i := by
      ext
      rw [hiter i.val ⟨0, by omega⟩, zero_add, Nat.mod_eq_of_lt i.isLt]
    have h1 : (π ^ i.val).symm ⟨1, by omega⟩ =
        ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      ext
      rw [hiter i.val ⟨1, by omega⟩, add_comm]
    rw [h0, h1]

end IsLogicalBasis

end CSSCode

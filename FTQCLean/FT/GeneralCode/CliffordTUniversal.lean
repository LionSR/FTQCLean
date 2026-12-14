/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.Protocol
import FTQCLean.FT.Universality
import FTQCLean.Clifford.HierarchyLevels

/-!
# `H`, `T` and `CNOT` form a universal logical gate set in the sense of Definition 10.5

`QCode.FTProtocol` (Definition 10.5) asks for a universal set of logical gates,
`QCode.IsUniversal`: single-block gates `U₁ g` and gates `U g` on `arity g` blocks such that, for
every number `N` of blocks, every unitary of determinant one on the `N` blocks is approximated to
any accuracy (in the `L²` operator norm) by products of the gates applied to blocks. This file
bridges the universality of `Clifford + T` (`Universality.exists_cliffordT_approx_specialUnitary`,
Boykin et al.) to this definition, which is the universality part of Theorem 13.3.

## Main results

* `QCode.applyOnBlock_eq_onSite`, `QCode.applyOnBlocks_cnot`: for one logical qubit per block
  (`L = F2`), a one-qubit gate on block `c` is the gate on qubit `c`, and the two-block `CNOT`
  applied to the blocks `f 0, f 1` is `CNOT_{f 0, f 1}`.
* `QCode.isUniversal_hadamard_tGate_cnot`: **`{H, T}` on one block and `CNOT` on two blocks form
  a universal set**, `L = F2`.
* `QCode.reindexStarAlgEquiv`, `QCode.norm_reindex`: relabelling the logical basis is an isometric
  `*`-isomorphism for the `L²` operator norm.
* `QCode.IsUniversal.reindex`: universality is invariant under a relabelling `L ≃ L'` of the
  logical basis of a block.
* `QCode.isUniversal_hadamard_tGate_cnot_fin1`: the same gate set for the logical system
  `Fin 1 → F2` of a stabilizer code with one logical qubit per block: the single-block gates are
  exactly `Clifford.hadamard 0` and `Clifford.tGate 0`, the logical gates realized by the
  Hilbert-space gadgets `teleCircuit_clifford_isFTGate` and `magicCircuit_tGate_isFTGate`.

## Restrictions

The products are taken in the monoid of matrices (no inverses are needed: `H` and `CNOT` are
involutions and `T¹⁶ = 1`). Only the logical gate set is treated here: the multi-block gadget of
the protocol must satisfy `IsFTBlockGate` for the two-block `CNOT` (for CSS codes, the transversal
`CNOT` with `transversal_isFTBlockGate`), which requires an encoder relation for the product
frame not proved here.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.5,
  Section 13.2.3, Theorem 13.3.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QCode

/-! ### One logical qubit per block -/

section Qubit

/-- **A one-qubit gate on block `c`** of `N` blocks of one logical qubit each is the gate on
qubit `c`. -/
theorem applyOnBlock_eq_onSite {N : ℕ} (c : Fin N) (K : Matrix F2 F2 ℂ) :
    applyOnBlock c K = Qubit.onSite c K := by
  ext σ τ
  rw [applyOnBlock, Matrix.of_apply, Qubit.onSite_eq_piKronecker, Matrix.piKronecker_apply,
    Fintype.prod_eq_mul_prod_compl c, Function.update_self]
  congr 1
  have h : ∏ d ∈ ({c}ᶜ : Finset (Fin N)),
      Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) c K d (σ d) (τ d) =
        ∏ d ∈ ({c}ᶜ : Finset (Fin N)), if σ d = τ d then (1 : ℂ) else 0 := by
    refine Finset.prod_congr rfl fun d hd => ?_
    have hdc : d ≠ c := by simpa using hd
    rw [Function.update_of_ne hdc, Matrix.one_apply]
  rw [h, Finset.prod_boole]
  simp only [Finset.mem_compl, Finset.mem_singleton]

/-- **The two-block `CNOT` applied to the blocks `f 0, f 1`** of `N` blocks of one logical qubit
each is `CNOT_{f 0, f 1}`. -/
theorem applyOnBlocks_cnot {N : ℕ} (f : Fin 2 ↪ Fin N) :
    applyOnBlocks f (Clifford.cnot (0 : Fin 2) 1) = Clifford.cnot (f 0) (f 1) := by
  have h01 : f 0 ≠ f 1 := fun h => absurd (f.injective h) (by decide)
  ext σ τ
  simp only [applyOnBlocks, Clifford.cnot, Matrix.of_apply]
  have key : σ = Function.update τ (f 1) (τ (f 1) + τ (f 0)) ↔
      (σ ∘ f = Function.update (τ ∘ f) 1 ((τ ∘ f) 1 + (τ ∘ f) 0) ∧
        ∀ d, d ∉ Set.range f → σ d = τ d) := by
    constructor
    · rintro rfl
      refine ⟨funext fun i => ?_, fun d hd => ?_⟩
      · fin_cases i
        · simp
        · simp
      · have hd1 : d ≠ f 1 := fun h => hd ⟨1, h.symm⟩
        rw [Function.update_of_ne hd1]
    · rintro ⟨h1, h2⟩
      funext d
      by_cases hd : d ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hd
        have := congrFun h1 i
        fin_cases i
        · simpa [Function.update_of_ne h01] using this
        · simpa using this
      · have hd1 : d ≠ f 1 := fun h => hd ⟨1, h.symm⟩
        rw [Function.update_of_ne hd1, h2 d hd]
  rw [ite_zero_mul_ite_zero, one_mul]
  exact if_congr key.symm rfl rfl

/-- The `T` gate is a rotation: `T^n = R_{n π / 8}`. -/
theorem tGate_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (n : ℕ) :
    Clifford.tGate j ^ n = Clifford.rot (n * (Real.pi / 8)) j := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, Clifford.rot_eq_diagonal]
    ext s t
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, ih, Clifford.tGate, Clifford.rot_mul_rot]
    congr 1
    push_cast
    ring

/-- **`T¹⁶ = 1`.** -/
theorem tGate_pow_sixteen {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    Clifford.tGate j ^ 16 = 1 := by
  rw [tGate_pow, Clifford.rot_eq_diagonal]
  ext s t
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · have h : ∀ k : ℕ, (-1 : ℂ) ^ k * ((16 : ℕ) * (Real.pi / 8) : ℝ) * Complex.I =
        ((-1 : ℤ) ^ k : ℤ) * (2 * Real.pi * Complex.I) := by
      intro k
      push_cast
      ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  · rfl

theorem cnot_mul_self' {ι : Type*} [Fintype ι] [DecidableEq ι] {s t : ι} (hst : s ≠ t) :
    Clifford.cnot s t * Clifford.cnot s t = 1 := by
  have hC := Clifford.cnot_mem_unitaryGroup hst
  have hCH : (Clifford.cnot s t)ᴴ = Clifford.cnot s t := by
    ext x y
    rw [Matrix.conjTranspose_apply, Clifford.cnot, Matrix.of_apply, Matrix.of_apply]
    have hiff : y = Function.update x t (x t + x s) ↔
        x = Function.update y t (y t + y s) := by
      constructor <;> intro h <;> funext i <;> by_cases hi : i = t
      · subst hi; simp [h, Function.update_of_ne hst, add_assoc, F2.add_self]
      · simp [h, hi]
      · subst hi; simp [h, Function.update_of_ne hst, add_assoc, F2.add_self]
      · simp [h, hi]
    simp only [hiff]; split_ifs <;> simp
  have := Unitary.star_mul_self_of_mem hC
  rwa [Matrix.star_eq_conjTranspose, hCH] at this

/-- The single-block gates `H` (`false`) and `T` (`true`) on one logical qubit. -/
noncomputable def hadamardOrT (b : Bool) : Matrix F2 F2 ℂ :=
  if b then Qubit.rot (Real.pi / 8) else Qubit.hadamard

/-- **`H`, `T` on one block and `CNOT` on two blocks form a universal set of logical gates**
(Definition 10.5, Section 13.2.3), for one logical qubit per block: every unitary of determinant
one on `N` blocks is approximated to any accuracy by products of these gates applied to blocks. -/
theorem isUniversal_hadamard_tGate_cnot :
    IsUniversal (L := F2) hadamardOrT (fun _ : Unit => 2)
      (fun _ => Clifford.cnot (0 : Fin 2) 1) := by
  intro N W ε hε
  obtain ⟨V, hV, -, hnorm⟩ :=
    Universality.exists_cliffordT_approx_specialUnitary (ι := Fin N) W hε
  set S : Set (Matrix (Fin N → F2) (Fin N → F2) ℂ) :=
    {M | ∃ (c : Fin N) (g : Bool), M = applyOnBlock c (hadamardOrT g)} ∪
      {M | ∃ (g : Unit) (f : Fin 2 ↪ Fin N), M = applyOnBlocks f (Clifford.cnot (0 : Fin 2) 1)}
  have hH : ∀ j : Fin N, Clifford.hadamard j ∈ Submonoid.closure S := fun j =>
    Submonoid.subset_closure (Or.inl ⟨j, false, by
      rw [applyOnBlock_eq_onSite]; rfl⟩)
  have hT : ∀ j : Fin N, Clifford.tGate j ∈ Submonoid.closure S := fun j =>
    Submonoid.subset_closure (Or.inl ⟨j, true, by
      rw [applyOnBlock_eq_onSite]; rfl⟩)
  have hCX : ∀ (c t : Fin N), c ≠ t → Clifford.cnot c t ∈ Submonoid.closure S := by
    intro c t h
    let f : Fin 2 ↪ Fin N := ⟨![c, t], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
    exact Submonoid.subset_closure (Or.inr ⟨(), f, (applyOnBlocks_cnot f).symm⟩)
  have hinv : ∀ {x : Matrix.unitaryGroup (Fin N → F2) ℂ} {n : ℕ}, x.val ∈ Submonoid.closure S →
      x ^ (n + 1) = 1 → (x⁻¹).val ∈ Submonoid.closure S := by
    intro x n hx hn
    rw [inv_eq_of_mul_eq_one_right (b := x ^ n) (by rw [← pow_succ']; exact hn),
      SubmonoidClass.coe_pow]
    exact Submonoid.pow_mem _ hx n
  have hmem : ∀ x ∈ Universality.cliffordTSubgroup (Fin N), x.val ∈ Submonoid.closure S := by
    intro x hx
    induction hx using Subgroup.closure_induction'' with
    | mem x hx =>
      rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨c, t, h, rfl⟩
      · exact hH j
      · exact hT j
      · exact hCX c t h
    | inv_mem x hx =>
      rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨c, t, h, rfl⟩
      · exact hinv (n := 1) (hH j) (Subtype.ext (by
          rw [SubmonoidClass.coe_pow, pow_two]; exact Clifford.hadamard_mul_self j))
      · exact hinv (n := 15) (hT j) (Subtype.ext (by
          rw [SubmonoidClass.coe_pow]; exact tGate_pow_sixteen j))
      · exact hinv (n := 1) (hCX c t h) (Subtype.ext (by
          rw [SubmonoidClass.coe_pow, pow_two]; exact cnot_mul_self' h))
    | one => exact Submonoid.one_mem _
    | mul x y _ _ hx hy => exact Submonoid.mul_mem _ hx hy
  exact ⟨V.val, hmem V hV, hnorm⟩

end Qubit

/-! ### Relabelling the logical basis -/

section Reindex

variable {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']

/-- Relabelling the basis, as a `*`-isomorphism of matrix algebras. -/
def reindexStarAlgEquiv (e : L ≃ L') : Matrix L L ℂ ≃⋆ₐ[ℂ] Matrix L' L' ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_smul' := fun c A => by ext; simp
    map_star' := fun A => by simp [Matrix.star_eq_conjTranspose] }

omit [DecidableEq L] [DecidableEq L'] in
@[simp]
theorem reindexStarAlgEquiv_apply (e : L ≃ L') (A : Matrix L L ℂ) :
    reindexStarAlgEquiv e A = Matrix.reindex e e A :=
  rfl

/-- **Relabelling the basis preserves the `L²` operator norm.** -/
theorem norm_reindex (e : L ≃ L') (A : Matrix L L ℂ) : ‖Matrix.reindex e e A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (reindexStarAlgEquiv e) A

omit [Fintype L] [Fintype L'] in
theorem applyOnBlock_reindex {N : ℕ} (e : L ≃ L') (c : Fin N) (A : Matrix L L ℂ) :
    applyOnBlock c (Matrix.reindex e e A) =
      Matrix.reindex (Equiv.piCongrRight fun _ : Fin N => e)
        (Equiv.piCongrRight fun _ : Fin N => e) (applyOnBlock c A) := by
  ext σ τ
  simp only [applyOnBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Equiv.piCongrRight_symm_apply, Pi.map_apply, e.symm.apply_eq_iff_eq]

omit [Fintype L] [Fintype L'] in
theorem applyOnBlocks_reindex {m N : ℕ} (e : L ≃ L') (f : Fin m ↪ Fin N)
    (A : Matrix (Fin m → L) (Fin m → L) ℂ) :
    applyOnBlocks f (Matrix.reindex (Equiv.piCongrRight fun _ : Fin m => e)
        (Equiv.piCongrRight fun _ : Fin m => e) A) =
      Matrix.reindex (Equiv.piCongrRight fun _ : Fin N => e)
        (Equiv.piCongrRight fun _ : Fin N => e) (applyOnBlocks f A) := by
  ext σ τ
  simp only [applyOnBlocks, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Equiv.piCongrRight_symm_apply, Pi.map_apply, e.symm.apply_eq_iff_eq]
  rfl

/-- **Universality is invariant under a relabelling of the logical basis of a block.** -/
theorem IsUniversal.reindex {G₁ G : Type*} {U₁ : G₁ → Matrix L L ℂ} {arity : G → ℕ}
    {U : ∀ g, Matrix (Fin (arity g) → L) (Fin (arity g) → L) ℂ} (h : IsUniversal U₁ arity U)
    (e : L ≃ L') :
    IsUniversal (fun g => Matrix.reindex e e (U₁ g)) arity
      (fun g => Matrix.reindex (Equiv.piCongrRight fun _ : Fin (arity g) => e)
        (Equiv.piCongrRight fun _ : Fin (arity g) => e) (U g)) := by
  intro N W ε hε
  set eN := Equiv.piCongrRight fun _ : Fin N => e
  set Φ := reindexStarAlgEquiv (L := Fin N → L) (L' := Fin N → L') eN
  have hW' : Φ.symm W.val ∈ Matrix.specialUnitaryGroup (Fin N → L) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have hu := Matrix.mem_unitaryGroup_iff.mp W.property.1
    have hdet : W.val.det = 1 := W.property.2
    refine ⟨?_, ?_⟩
    · rw [← map_star, ← map_mul, hu, map_one]
    · change (Matrix.reindex eN.symm eN.symm W.val).det = 1
      rw [Matrix.det_reindex_self, hdet]
  obtain ⟨V, hV, hnorm⟩ := h N ⟨_, hW'⟩ ε hε
  refine ⟨Φ V, ?_, ?_⟩
  · have hmap := Submonoid.mem_map_of_mem
      (Φ : Matrix (Fin N → L) (Fin N → L) ℂ →* Matrix (Fin N → L') (Fin N → L') ℂ) hV
    rw [MonoidHom.map_mclosure] at hmap
    refine Submonoid.closure_mono ?_ hmap
    rintro _ ⟨M, (⟨c, g, rfl⟩ | ⟨g, f, rfl⟩), rfl⟩
    · exact Or.inl ⟨c, g, by
        change Matrix.reindex eN eN _ = _
        rw [applyOnBlock_reindex]⟩
    · exact Or.inr ⟨g, f, by
        change Matrix.reindex eN eN _ = _
        rw [applyOnBlocks_reindex]⟩
  · have hΦ : W.val = Φ (Φ.symm W.val) := (Φ.apply_symm_apply W.val).symm
    rw [hΦ, ← map_sub]
    change ‖Matrix.reindex eN eN _‖ < ε
    rw [norm_reindex]
    exact hnorm

end Reindex

/-! ### Stabilizer codes with one logical qubit per block -/

section Fin1

/-- The relabelling `F2 ≃ (Fin 1 → F2)` of the basis of one logical qubit. -/
def fin1Equiv : F2 ≃ (Fin 1 → F2) := (Equiv.funUnique (Fin 1) F2).symm

theorem reindex_fin1Equiv (K : Matrix F2 F2 ℂ) :
    Matrix.reindex fin1Equiv fin1Equiv K = Qubit.onSite (0 : Fin 1) K := by
  ext s t
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Qubit.onSite_eq_piKronecker,
      Matrix.piKronecker_apply,
    Fin.prod_univ_one, Function.update_self, fin1Equiv, Equiv.symm_symm,
    Equiv.funUnique_apply]
  rfl

/-- The two-block `CNOT` for one logical qubit `Fin 1 → F2` per block. -/
noncomputable def cnotFin1 : Matrix (Fin 2 → Fin 1 → F2) (Fin 2 → Fin 1 → F2) ℂ :=
  Matrix.reindex (Equiv.piCongrRight fun _ : Fin 2 => fin1Equiv)
    (Equiv.piCongrRight fun _ : Fin 2 => fin1Equiv) (Clifford.cnot (0 : Fin 2) 1)

/-- The single-block gates `H̄ = Clifford.hadamard 0` and `T̄ = Clifford.tGate 0` on the logical
system `Fin 1 → F2`. -/
noncomputable def hadamardOrTFin1 (b : Bool) : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ :=
  if b then Clifford.tGate (0 : Fin 1) else Clifford.hadamard (0 : Fin 1)

/-- **Universality for a stabilizer code with one logical qubit per block** (Definition 10.5,
Theorem 13.3): the logical gates `Clifford.hadamard 0`, `Clifford.tGate 0` on one block (those of
the Hilbert-space gadgets `teleCircuit_clifford_isFTGate` and `magicCircuit_tGate_isFTGate`) and
the two-block `CNOT` form a universal set. -/
theorem isUniversal_hadamard_tGate_cnot_fin1 :
    IsUniversal hadamardOrTFin1 (fun _ : Unit => 2) (fun _ => cnotFin1) := by
  have h := isUniversal_hadamard_tGate_cnot.reindex fin1Equiv
  have h1 : (fun b => Matrix.reindex fin1Equiv fin1Equiv (hadamardOrT b)) = hadamardOrTFin1 := by
    funext b
    rw [reindex_fin1Equiv]
    cases b <;> rfl
  rw [h1] at h
  exact h

end Fin1

end QCode

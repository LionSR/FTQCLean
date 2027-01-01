/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Principal

/-!
# Exact classification of Menon et al.'s distributivity lemma across all finite abelian groups

Menon et al., *Magic tricycles*, arXiv:2508.10714v2, proof of Theorem `thm::dzdx`, states the
distributivity lemma

  `ker T_A ∩ (ker T_B + ker T_C) = (ker T_A ∩ ker T_B) + (ker T_A ∩ ker T_C)`

over `R = 𝔽₂[N]` for `T_A = A₁ ⊗_R I ⊗_R I`, `T_B = I ⊗_R B₁ ⊗_R I`, `T_C = I ⊗_R I ⊗_R C₁`.
Prior modules established:
* Failure over `𝔽₂[ℤ₂ × ℤ₂]` (`Tricycle.Counterexample.not_ker_inf_sup_eq`,
  `Stabilizer/GroupAlgebra/Tricycle/Distributivity.lean`);
* Validity over every semisimple group algebra `K[N]`, in particular over `𝔽₂[N]` for every
  odd-order finite abelian group `N` (`Tricycle.ker_inf_sup_eq_addMonoidAlgebra_of_odd`,
  `Stabilizer/GroupAlgebra/Tricycle/Semisimple.lean`).

This module establishes the **exact sharp classification** across **all** finite abelian groups
`N`: Menon et al.'s distributivity lemma holds over `𝔽₂[N]` for all finite matrices `A₁, B₁, C₁`
**if and only if** `Fintype.card {g : N // g + g = 0} ≤ 2` (equivalently, `N` has cyclic
Sylow 2-subgroup, or `AddMonoidAlgebra F2 N` is a principal ideal ring):

1. **Chain-ring Smith normal form and distributivity (`Tricycle.IsChainRing`):** over any
   commutative chain ring `R` (`∀ x y : R, x ∣ y ∨ y ∣ x`), every square matrix admits a
   two-sided invertible diagonalization `P * M * Q = diagonal d`
   (`Tricycle.exists_diagonal_of_isChainRing`). Simultaneously diagonalizing `A₁, B₁, C₁` by
   `Q_A ⊗ Q_B ⊗ Q_C` reduces `ker T_A ∩ (ker T_B + ker T_C)` to coordinatewise annihilators, where
   total divisibility implies distributivity (`Tricycle.ker_inf_sup_eq_of_isChainRing`).

2. **Validity for all cyclic-Sylow-2 groups (`|N[2]| ≤ 2`):** for any characteristic-2 field `K`
   and finite cyclic 2-group `C`, `AddMonoidAlgebra K C` is a chain ring with uniformizer
   `π = single g₀ 1 + 1` (`Tricycle.isChainRing_addMonoidAlgebra_of_charTwo_field_twoPower_cyclic`).
   By the structural decomposition principle `Tricycle.prop_addMonoidAlgebra_of_twoTorsion_le_two`
   (splitting `𝔽₂[N]` into a finite product of such chain rings), Menon et al.'s distributivity
   lemma holds over `𝔽₂[N]` for **every** finite abelian group `N` with
   `Fintype.card {g : N // g + g = 0} ≤ 2`
   (`Tricycle.ker_inf_sup_eq_addMonoidAlgebra_of_twoTorsion_le_two`),
   including every cyclic group `ZMod n` (`Tricycle.ker_inf_sup_eq_addMonoidAlgebra_zmod`), in
   particular `ℤ₂, ℤ₄, ℤ₆, ...`—explaining mathematically why `ℤ₂ × ℤ₂` is the smallest failing
   intersection subgroup.

3. **Universal failure for non-cyclic Sylow 2-subgroup (`2 < |N[2]|`):** whenever
   `2 < Fintype.card {g : N // g + g = 0}`, two distinct nonzero 2-torsion elements `g₁, g₂ ∈ N`
   yield `1 × 1` matrices `a = 1 + g₂`, `b = 1 + g₁`, `c = g₁ + g₂` in `𝔽₂[N]` violating
   distributivity, certified directly by the linear functional `φ(r) = r.coeff 0 + r.coeff g₁`
   (`Tricycle.Counterexample.not_ker_inf_sup_eq_of_two_lt_twoTorsion`).

4. **Four-way equivalence across all finite abelian groups `G`:** combining with
   `Stabilizer/GroupAlgebra/Tricycle/Principal.lean`, the conditions
   (i) `|G[2]| ≤ 2` (cyclic Sylow 2-subgroup),
   (ii) `IsPrincipalIdealRing (AddMonoidAlgebra F2 G)`,
   (iii) universal validity of Menon et al.'s distributivity lemma over `𝔽₂[G]`, and
   (iv) universal success of the direct `zOfX` `X`-to-`Z` logical reduction on `G`
   are pairwise equivalent (`Tricycle.distributivity_addMonoidAlgebra_iff_twoTorsion_le_two`,
   `Tricycle.distributivity_addMonoidAlgebra_iff_isPrincipalIdealRing`).
-/

open Finset Matrix
open scoped Kronecker

namespace Tricycle

/-! ### Part 1: Chain rings and Smith normal form diagonalization -/

/-- A commutative ring `R` is a *chain ring* (valuation-like divisibility) if for all `x, y : R`,
either `x ∣ y` or `y ∣ x`. -/
def IsChainRing (R : Type*) [CommRing R] : Prop :=
  ∀ x y : R, x ∣ y ∨ y ∣ x

/-- In a chain ring, every nonempty finite family has a minimum under divisibility. -/
private theorem exists_dvd_all_of_isChainRing {R ι : Type*} [CommRing R] (hC : IsChainRing R)
    (s : Finset ι) (hs : s.Nonempty) (f : ι → R) : ∃ i ∈ s, ∀ j ∈ s, f i ∣ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨b, hbs, hb⟩ := ih hse
      rcases hC (f a) (f b) with hab | hba
      · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hjs
        · exact dvd_refl _
        · exact dvd_trans hab (hb j hjs)
      · refine ⟨b, Finset.mem_insert_of_mem hbs, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hjs
        · exact hba
        · exact hb j hjs
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      exact ⟨a, Finset.mem_singleton_self a, fun j hj => by
        rw [Finset.mem_singleton.1 hj]⟩

section ElementaryMatrices

variable {R : Type*} [CommRing R]

/-- Permutation matrix `permMat σ` sending basis vector `e_j` to `e_{σ j}`. -/
private def permMat {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) : Matrix α α R :=
  Matrix.of fun i j => if σ j = i then 1 else 0

private theorem permMat_mul {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    (permMat σ : Matrix α α R) * permMat τ = permMat (σ * τ) := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · by_cases h : σ (τ j) = i <;> simp [h]
  · intro k _ hk
    have : τ j ≠ k := Ne.symm hk
    simp [this]
  · simp

private theorem permMat_one {α : Type*} [DecidableEq α] :
    (permMat (1 : Equiv.Perm α) : Matrix α α R) = 1 := by
  ext i j
  simp only [permMat, Matrix.of_apply, Equiv.Perm.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private def permMatUnit {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (Matrix α α R)ˣ where
  val := permMat σ
  inv := permMat σ⁻¹
  val_inv := by rw [permMat_mul, mul_inv_cancel, permMat_one]
  inv_val := by rw [permMat_mul, inv_mul_cancel, permMat_one]

private theorem permMat_mul_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (M : Matrix α α R) (i j : α) : ((permMat σ : Matrix α α R) * M) i j = M (σ⁻¹ i) j := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp
  · intro k _ hk
    have : σ k ≠ i := fun h => hk (by simp [← h])
    simp [this]
  · simp

private theorem mul_permMat_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (M : Matrix α α R) (i j : α) : (M * (permMat σ : Matrix α α R)) i j = M i (σ j) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Strictly lower-left column-0 matrix with entries `r i` at `(i.succ, 0)`. -/
private def colZeroMat {n : ℕ} (r : Fin n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => if h : i ≠ 0 ∧ j = 0 then r (i.pred h.1) else 0

private theorem colZeroMat_mul_colZeroMat {n : ℕ} (r s : Fin n → R) :
    colZeroMat r * colZeroMat s = 0 := by
  ext i j
  simp only [Matrix.mul_apply, colZeroMat, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

private theorem colZeroMat_add {n : ℕ} (r s : Fin n → R) :
    colZeroMat (r + s) = colZeroMat r + colZeroMat s := by
  ext i j
  simp only [colZeroMat, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

private theorem colZeroMat_zero {n : ℕ} : (colZeroMat (0 : Fin n → R)) = 0 := by
  ext i j; simp [colZeroMat]

private def rowElimUnit {n : ℕ} (r : Fin n → R) : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ where
  val := 1 + colZeroMat r
  inv := 1 + colZeroMat (-r)
  val_inv := by
    rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, colZeroMat_mul_colZeroMat, add_zero,
      add_assoc, ← colZeroMat_add, add_neg_cancel, colZeroMat_zero, add_zero]
  inv_val := by
    rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, colZeroMat_mul_colZeroMat, add_zero,
      add_assoc, ← colZeroMat_add, neg_add_cancel, colZeroMat_zero, add_zero]

private def colElimUnit {n : ℕ} (c : Fin n → R) : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ where
  val := 1 + (colZeroMat c)ᵀ
  inv := 1 + (colZeroMat (-c))ᵀ
  val_inv := by
    have hmul : (colZeroMat c)ᵀ * (colZeroMat (-c))ᵀ = 0 := by
      rw [← Matrix.transpose_mul, colZeroMat_mul_colZeroMat, Matrix.transpose_zero]
    rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, hmul, add_zero, add_assoc,
      ← Matrix.transpose_add, ← colZeroMat_add, add_neg_cancel, colZeroMat_zero,
      Matrix.transpose_zero, add_zero]
  inv_val := by
    have hmul : (colZeroMat (-c))ᵀ * (colZeroMat c)ᵀ = 0 := by
      rw [← Matrix.transpose_mul, colZeroMat_mul_colZeroMat, Matrix.transpose_zero]
    rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, hmul, add_zero, add_assoc,
      ← Matrix.transpose_add, ← colZeroMat_add, neg_add_cancel, colZeroMat_zero,
      Matrix.transpose_zero, add_zero]

/-- Block-diagonal embedding `1 ⊕ A` of an `n × n` matrix into `(n + 1) × (n + 1)`. -/
private def liftMat {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : R) (fun _ => 0) j)
      (fun i' => Fin.cases (0 : R) (fun j' => A i' j') j) i

private theorem liftMat_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    liftMat A * liftMat B = liftMat (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, liftMat, Matrix.of_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp
  · simp
  · simp

private theorem liftMat_one {n : ℕ} : (liftMat (1 : Matrix (Fin n) (Fin n) R)) = 1 := by
  ext i j
  simp only [liftMat, Matrix.of_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp [(Fin.succ_ne_zero j').symm]
  · simp [Fin.succ_ne_zero]
  · simp [Fin.succ_inj]

private def liftMatUnit {n : ℕ} (U : (Matrix (Fin n) (Fin n) R)ˣ) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ where
  val := liftMat (U : Matrix (Fin n) (Fin n) R)
  inv := liftMat (↑U⁻¹ : Matrix (Fin n) (Fin n) R)
  val_inv := by rw [liftMat_mul, Units.mul_inv, liftMat_one]
  inv_val := by rw [liftMat_mul, Units.inv_mul, liftMat_one]

/-- Smith normal form diagonalization on `Fin n` over any chain ring `R`. -/
private theorem exists_diagonal_fin_of_isChainRing (hC : IsChainRing R) :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) R),
      ∃ (P Q : (Matrix (Fin n) (Fin n) R)ˣ) (d : Fin n → R),
        (P : Matrix (Fin n) (Fin n) R) * M * (Q : Matrix (Fin n) (Fin n) R) =
          Matrix.diagonal d := by
  intro n
  induction n with
  | zero =>
    intro M
    refine ⟨1, 1, Fin.elim0, ?_⟩
    ext i; exact Fin.elim0 i
  | succ n ih =>
    intro M
    have hne : (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).Nonempty := ⟨(0, 0), by simp⟩
    obtain ⟨⟨i₀, j₀⟩, -, hmin⟩ :=
      exists_dvd_all_of_isChainRing hC Finset.univ hne (fun p => M p.1 p.2)
    let P₁ := permMatUnit (R := R) (Equiv.swap (0 : Fin (n + 1)) i₀)
    let Q₁ := permMatUnit (R := R) (Equiv.swap (0 : Fin (n + 1)) j₀)
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (P₁ : Matrix _ _ R) * M * (Q₁ : Matrix _ _ R)
    have hM1_00 : M₁ 0 0 = M i₀ j₀ := by
      dsimp only [M₁, P₁, Q₁, permMatUnit]
      rw [Matrix.mul_assoc, permMat_mul_apply, mul_permMat_apply]
      simp [Equiv.swap_apply_left]
    have hM1_dvd : ∀ i j : Fin (n + 1), M₁ 0 0 ∣ M₁ i j := fun i j => by
      rw [hM1_00]
      dsimp only [M₁, P₁, Q₁, permMatUnit]
      rw [Matrix.mul_assoc, permMat_mul_apply, mul_permMat_apply]
      exact hmin (_, _) (Finset.mem_univ _)
    let r : Fin n → R := fun i => Classical.choose (hM1_dvd i.succ 0)
    have hr : ∀ i : Fin n, M₁ i.succ 0 = M₁ 0 0 * r i := fun i =>
      Classical.choose_spec (hM1_dvd i.succ 0)
    let P₂ := rowElimUnit (-r)
    let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (P₂ : Matrix _ _ R) * M₁
    have hM2_0 : ∀ j : Fin (n + 1), M₂ 0 j = M₁ 0 j := fun j => by
      simp [M₂, P₂, rowElimUnit, Matrix.add_mul, Matrix.mul_apply, colZeroMat]
    have hM2_col0 : ∀ i : Fin n, M₂ i.succ 0 = 0 := fun i => by
      simp [M₂, P₂, rowElimUnit, Matrix.add_mul, Matrix.mul_apply, colZeroMat, hr i]
      ring
    let c : Fin n → R := fun j => Classical.choose (hM1_dvd 0 j.succ)
    have hc : ∀ j : Fin n, M₁ 0 j.succ = M₁ 0 0 * c j := fun j =>
      Classical.choose_spec (hM1_dvd 0 j.succ)
    let Q₂ := colElimUnit (-c)
    let M₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := M₂ * (Q₂ : Matrix _ _ R)
    have hM3_00 : M₃ 0 0 = M₁ 0 0 := by
      simp [M₃, Q₂, colElimUnit, Matrix.mul_add, Matrix.mul_apply, colZeroMat, hM2_0]
    have hM3_row0 : ∀ j : Fin n, M₃ 0 j.succ = 0 := fun j => by
      simp [M₃, Q₂, colElimUnit, Matrix.mul_add, Matrix.mul_apply, colZeroMat, hM2_0, hc j]
    have hM3_col0 : ∀ i : Fin n, M₃ i.succ 0 = 0 := fun i => by
      simp [M₃, Q₂, colElimUnit, Matrix.mul_add, Matrix.mul_apply, colZeroMat, hM2_col0]
    let M' : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => M₃ i.succ j.succ
    obtain ⟨P', Q', d', hdiag'⟩ := ih M'
    let P₃ := liftMatUnit P'
    let Q₃ := liftMatUnit Q'
    refine ⟨P₃ * P₂ * P₁, Q₁ * Q₂ * Q₃, Fin.cases (M₁ 0 0) d', ?_⟩
    have hassoc : ((P₃ * P₂ * P₁ : (Matrix _ _ R)ˣ) : Matrix _ _ R) * M *
        ((Q₁ * Q₂ * Q₃ : (Matrix _ _ R)ˣ) : Matrix _ _ R) =
        (P₃ : Matrix _ _ R) * M₃ * (Q₃ : Matrix _ _ R) := by
      simp only [Units.val_mul, M₃, M₂, M₁, Matrix.mul_assoc]
    rw [hassoc]
    ext i j
    simp only [P₃, Q₃, liftMatUnit, Matrix.mul_apply, liftMat, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [hM3_00]
    · simp [hM3_row0, (Fin.succ_ne_zero j').symm]
    · simp [hM3_col0]
    · have hEntry := congrFun (congrFun hdiag' i') j'
      simp only [Matrix.mul_apply, M', Matrix.of_apply, Matrix.diagonal_apply] at hEntry
      simpa [Fin.succ_inj] using hEntry

/-- **Smith normal form diagonalization over any chain ring**: for any finite index type `α`,
any square matrix `M : Matrix α α R` over a chain ring `R` satisfies `P * M * Q = diagonal d`
for invertible matrices `P, Q : (Matrix α α R)ˣ`. -/
theorem exists_diagonal_of_isChainRing {α : Type*} [Fintype α] [DecidableEq α]
    (hC : IsChainRing R) (M : Matrix α α R) :
    ∃ (P Q : (Matrix α α R)ˣ) (d : α → R),
      (P : Matrix α α R) * M * (Q : Matrix α α R) = Matrix.diagonal d := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let M' : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) R := M.submatrix e.symm e.symm
  obtain ⟨P', Q', d', hdiag'⟩ := exists_diagonal_fin_of_isChainRing hC (Fintype.card α) M'
  let reidx : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) R ≃+* Matrix α α R :=
    Matrix.reindexRingEquiv R e.symm
  let P : (Matrix α α R)ˣ := Units.map reidx.toMonoidHom P'
  let Q : (Matrix α α R)ˣ := Units.map reidx.toMonoidHom Q'
  refine ⟨P, Q, fun i => d' (e i), ?_⟩
  have hM : reidx M' = M := by
    ext i j; simp [reidx, M']
  have hmul : (P : Matrix α α R) * M * (Q : Matrix α α R) =
      reidx ((P' : Matrix _ _ R) * M' * (Q' : Matrix _ _ R)) := by
    rw [map_mul, map_mul, hM]; rfl
  rw [hmul, hdiag']
  ext i j
  simp [reidx, Matrix.diagonal_apply]

end ElementaryMatrices

/-! ### Part 2: Menon et al.'s distributivity lemma over chain rings, products, and equivalences -/

/-- **Distributivity lemma over any commutative chain ring** (arXiv:2508.10714, Lemma in the proof
of Thm. `thm::dzdx`, proved via simultaneous Smith normal form diagonalization). -/
theorem ker_inf_sup_eq_of_isChainRing {R α β γ : Type*} [CommRing R]
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (hC : IsChainRing R) (A₁ : Matrix α α R) (B₁ : Matrix β β R) (C₁ : Matrix γ γ R) :
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  classical
  intro TA TB TC
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  obtain ⟨PA, QA, dA, hA⟩ := exists_diagonal_of_isChainRing hC A₁
  obtain ⟨PB, QB, dB, hB⟩ := exists_diagonal_of_isChainRing hC B₁
  obtain ⟨PC, QC, dC, hC'⟩ := exists_diagonal_of_isChainRing hC C₁
  let Q : Matrix ((α × β) × γ) ((α × β) × γ) R :=
    ((QA : Matrix α α R) ⊗ₖ (QB : Matrix β β R)) ⊗ₖ (QC : Matrix γ γ R)
  let Qinv : Matrix ((α × β) × γ) ((α × β) × γ) R :=
    ((↑QA⁻¹ : Matrix α α R) ⊗ₖ (↑QB⁻¹ : Matrix β β R)) ⊗ₖ (↑QC⁻¹ : Matrix γ γ R)
  have hQQinv : Q * Qinv = 1 := by
    simp only [Q, Qinv, ← Matrix.mul_kronecker_mul, Units.mul_inv, Matrix.one_kronecker_one]
  have hQinvQ : Qinv * Q = 1 := by
    simp only [Q, Qinv, ← Matrix.mul_kronecker_mul, Units.inv_mul, Matrix.one_kronecker_one]
  have hdiagA : ∀ w : (α × β) × γ → R,
      TA *ᵥ (Q *ᵥ w) = 0 ↔ ∀ t : (α × β) × γ, dA t.1.1 * w t = 0 := fun w => by
    let LA : Matrix ((α × β) × γ) ((α × β) × γ) R :=
      ((PA : Matrix α α R) ⊗ₖ (↑QB⁻¹ : Matrix β β R)) ⊗ₖ (↑QC⁻¹ : Matrix γ γ R)
    let LAinv : Matrix ((α × β) × γ) ((α × β) × γ) R :=
      ((↑PA⁻¹ : Matrix α α R) ⊗ₖ (QB : Matrix β β R)) ⊗ₖ (QC : Matrix γ γ R)
    have hLinv : LAinv * LA = 1 := by
      simp only [LA, LAinv, ← Matrix.mul_kronecker_mul, Units.inv_mul, Units.mul_inv,
        Matrix.one_kronecker_one]
    have hprod : LA * TA * Q = Matrix.diagonal (fun t : (α × β) × γ => dA t.1.1) := by
      have h1 : LA * TA * Q = (Matrix.diagonal dA ⊗ₖ (1 : Matrix β β R)) ⊗ₖ (1 : Matrix γ γ R) := by
        simp only [LA, TA, Q, ← Matrix.mul_kronecker_mul, mul_one, Units.inv_mul, hA]
      rw [h1]
      ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;>
        simp [hi, hj, hk]
    constructor
    · intro hw t
      have h0 : (LA * TA * Q) *ᵥ w = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
      rw [hprod] at h0
      simpa [Matrix.mulVec_diagonal] using congrFun h0 t
    · intro hd
      have h0 : (LA * TA * Q) *ᵥ w = 0 := by
        rw [hprod]; funext t; simpa [Matrix.mulVec_diagonal] using hd t
      calc
        TA *ᵥ (Q *ᵥ w) = (LAinv * LA) *ᵥ (TA *ᵥ (Q *ᵥ w)) := by rw [hLinv, Matrix.one_mulVec]
        _ = LAinv *ᵥ ((LA * TA * Q) *ᵥ w) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hdiagB : ∀ w : (α × β) × γ → R,
      TB *ᵥ (Q *ᵥ w) = 0 ↔ ∀ t : (α × β) × γ, dB t.1.2 * w t = 0 := fun w => by
    let LB : Matrix ((α × β) × γ) ((α × β) × γ) R :=
      ((↑QA⁻¹ : Matrix α α R) ⊗ₖ (PB : Matrix β β R)) ⊗ₖ (↑QC⁻¹ : Matrix γ γ R)
    let LBinv : Matrix ((α × β) × γ) ((α × β) × γ) R :=
      ((QA : Matrix α α R) ⊗ₖ (↑PB⁻¹ : Matrix β β R)) ⊗ₖ (QC : Matrix γ γ R)
    have hLinv : LBinv * LB = 1 := by
      simp only [LB, LBinv, ← Matrix.mul_kronecker_mul, Units.inv_mul, Units.mul_inv,
        Matrix.one_kronecker_one]
    have hprod : LB * TB * Q = Matrix.diagonal (fun t : (α × β) × γ => dB t.1.2) := by
      have h1 : LB * TB * Q = ((1 : Matrix α α R) ⊗ₖ Matrix.diagonal dB) ⊗ₖ (1 : Matrix γ γ R) := by
        simp only [LB, TB, Q, ← Matrix.mul_kronecker_mul, mul_one, Units.inv_mul, hB]
      rw [h1]
      ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;>
        simp [hi, hj, hk]
    constructor
    · intro hw t
      have h0 : (LB * TB * Q) *ᵥ w = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
      rw [hprod] at h0
      simpa [Matrix.mulVec_diagonal] using congrFun h0 t
    · intro hd
      have h0 : (LB * TB * Q) *ᵥ w = 0 := by
        rw [hprod]; funext t; simpa [Matrix.mulVec_diagonal] using hd t
      calc
        TB *ᵥ (Q *ᵥ w) = (LBinv * LB) *ᵥ (TB *ᵥ (Q *ᵥ w)) := by rw [hLinv, Matrix.one_mulVec]
        _ = LBinv *ᵥ ((LB * TB * Q) *ᵥ w) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hdiagC : ∀ w : (α × β) × γ → R,
      TC *ᵥ (Q *ᵥ w) = 0 ↔ ∀ t : (α × β) × γ, dC t.2 * w t = 0 := fun w => by
    let LC : Matrix ((α × β) × γ) ((α × β) × γ) R :=
      ((↑QA⁻¹ : Matrix α α R) ⊗ₖ (↑QB⁻¹ : Matrix β β R)) ⊗ₖ (PC : Matrix γ γ R)
    let LCinv : Matrix ((α × β) × γ) ((α × β) × γ) R :=
      ((QA : Matrix α α R) ⊗ₖ (QB : Matrix β β R)) ⊗ₖ (↑PC⁻¹ : Matrix γ γ R)
    have hLinv : LCinv * LC = 1 := by
      simp only [LC, LCinv, ← Matrix.mul_kronecker_mul, Units.inv_mul, Units.mul_inv,
        Matrix.one_kronecker_one]
    have hprod : LC * TC * Q = Matrix.diagonal (fun t : (α × β) × γ => dC t.2) := by
      have h1 : LC * TC * Q = ((1 : Matrix α α R) ⊗ₖ (1 : Matrix β β R)) ⊗ₖ Matrix.diagonal dC := by
        simp only [LC, TC, Q, ← Matrix.mul_kronecker_mul, mul_one, Units.inv_mul, hC']
      rw [h1]
      ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;>
        simp [hi, hj, hk]
    constructor
    · intro hw t
      have h0 : (LC * TC * Q) *ᵥ w = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
      rw [hprod] at h0
      simpa [Matrix.mulVec_diagonal] using congrFun h0 t
    · intro hd
      have h0 : (LC * TC * Q) *ᵥ w = 0 := by
        rw [hprod]; funext t; simpa [Matrix.mulVec_diagonal] using hd t
      calc
        TC *ᵥ (Q *ᵥ w) = (LCinv * LC) *ᵥ (TC *ᵥ (Q *ᵥ w)) := by rw [hLinv, Matrix.one_mulVec]
        _ = LCinv *ᵥ ((LC * TC * Q) *ᵥ w) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
  rintro x ⟨hxA, hxBC⟩
  obtain ⟨y, hyB, z, hzC, rfl⟩ := Submodule.mem_sup.1 hxBC
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hxA hyB hzC
  let wy : (α × β) × γ → R := Qinv *ᵥ y
  let wz : (α × β) × γ → R := Qinv *ᵥ z
  let wx : (α × β) × γ → R := wy + wz
  have hQx : Q *ᵥ wx = y + z := by
    simp only [wx, wy, wz, Matrix.mulVec_add, Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
  have hQy : Q *ᵥ wy = y := by simp only [wy, Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
  have hQz : Q *ᵥ wz = z := by simp only [wz, Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
  have hwxA : ∀ t, dA t.1.1 * wx t = 0 := (hdiagA wx).1 (by rwa [hQx])
  have hwyB : ∀ t, dB t.1.2 * wy t = 0 := (hdiagB wy).1 (by rwa [hQy])
  have hwzC : ∀ t, dC t.2 * wz t = 0 := (hdiagC wz).1 (by rwa [hQz])
  let wy' : (α × β) × γ → R := fun t => if dC t.2 ∣ dB t.1.2 then wx t else 0
  let wz' : (α × β) × γ → R := fun t => if dC t.2 ∣ dB t.1.2 then 0 else wx t
  have hsum : wy' + wz' = wx := by
    funext t; dsimp only [wy', wz', Pi.add_apply]; split_ifs <;> simp
  have hwy'A : ∀ t, dA t.1.1 * wy' t = 0 := fun t => by
    by_cases h : dC t.2 ∣ dB t.1.2 <;> simp [wy', h, hwxA t]
  have hwz'A : ∀ t, dA t.1.1 * wz' t = 0 := fun t => by
    by_cases h : dC t.2 ∣ dB t.1.2 <;> simp [wz', h, hwxA t]
  have hwy'B : ∀ t, dB t.1.2 * wy' t = 0 := fun t => by
    dsimp only [wy']
    split_ifs with hd
    · obtain ⟨s, hs⟩ := hd
      calc
        dB t.1.2 * wx t = dB t.1.2 * wy t + (dC t.2 * s) * wz t := by
          dsimp [wx]; rw [mul_add, ← hs]
        _ = 0 + s * (dC t.2 * wz t) := by rw [hwyB t]; ring
        _ = 0 := by rw [hwzC t, mul_zero, zero_add]
    · simp
  have hwz'C : ∀ t, dC t.2 * wz' t = 0 := fun t => by
    dsimp only [wz']
    split_ifs with hd
    · simp
    · have hbc : dB t.1.2 ∣ dC t.2 := (hC (dB t.1.2) (dC t.2)).resolve_right hd
      obtain ⟨s, hs⟩ := hbc
      calc
        dC t.2 * wx t = (dB t.1.2 * s) * wy t + dC t.2 * wz t := by
          dsimp [wx]; rw [mul_add, ← hs]
        _ = s * (dB t.1.2 * wy t) + 0 := by rw [hwzC t]; ring
        _ = 0 := by rw [hwyB t, mul_zero, add_zero]
  rw [← hQx, ← hsum, Matrix.mulVec_add]
  refine Submodule.add_mem_sup ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact (hdiagA wy').2 hwy'A
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact (hdiagB wy').2 hwy'B
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact (hdiagA wz').2 hwz'A
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact (hdiagC wz').2 hwz'C

/-- Property that a commutative ring `R` satisfies Menon et al.'s distributivity lemma for all
finite index types `α, β, γ` in universes `v₁, v₂, v₃`. -/
def HasTricycleDistributivity.{v₁, v₂, v₃, u} (R : Type u) [CommRing R] : Prop :=
  ∀ (α : Type v₁) (β : Type v₂) (γ : Type v₃) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A₁ : Matrix α α R) (B₁ : Matrix β β R) (C₁ : Matrix γ γ R),
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin

/-- `HasTricycleDistributivity` transfers across ring equivalences. -/
theorem hasTricycleDistributivity_of_ringEquiv.{v₁, v₂, v₃, u} {R S : Type u} [CommRing R]
    [CommRing S] (e : R ≃+* S) (hR : HasTricycleDistributivity.{v₁, v₂, v₃} R) :
    HasTricycleDistributivity.{v₁, v₂, v₃} S := by
  intro α β γ _ _ _ _ _ _ A₁ B₁ C₁ TA TB TC
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  let A₁' : Matrix α α R := A₁.map e.symm
  let B₁' : Matrix β β R := B₁.map e.symm
  let C₁' : Matrix γ γ R := C₁.map e.symm
  let TA' : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁' ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
  let TB' : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁') ⊗ₖ 1
  let TC' : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁'
  have hmap_mulVec : ∀ (M : Matrix ((α × β) × γ) ((α × β) × γ) S) (v : (α × β) × γ → S),
      M.map e.symm *ᵥ (e.symm ∘ v) = e.symm ∘ (M *ᵥ v) := fun M v => by
    funext t; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hTA_map : TA.map e.symm = TA' := by
    ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
    simp only [TA, TA', A₁', Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;> simp [hj, hk]
  have hTB_map : TB.map e.symm = TB' := by
    ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
    simp only [TB, TB', B₁', Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [hi, hk]
  have hTC_map : TC.map e.symm = TC' := by
    ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
    simp only [TC, TC', C₁', Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hker_iff : ∀ (M : Matrix ((α × β) × γ) ((α × β) × γ) S) (M' : Matrix _ _ R)
      (w : (α × β) × γ → R), M.map e.symm = M' →
      (M *ᵥ (e ∘ w) = 0 ↔ M' *ᵥ w = 0) := fun M M' w hM => by
    rw [← hM]
    have hcomp : e.symm ∘ (e ∘ w) = w := funext fun t => e.symm_apply_apply (w t)
    have h1 := hmap_mulVec M (e ∘ w)
    rw [hcomp] at h1
    constructor
    · intro h; rw [h1, h]; funext t; exact map_zero e.symm
    · intro h; funext t; apply e.symm.injective
      simpa [map_zero] using congrFun (h1.symm.trans h) t
  rintro x ⟨hxA, hxBC⟩
  obtain ⟨y, hyB, z, hzC, rfl⟩ := Submodule.mem_sup.1 hxBC
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hxA hyB hzC
  have hmem : e.symm ∘ (y + z) ∈
      LinearMap.ker TA'.mulVecLin ⊓
        (LinearMap.ker TB'.mulVecLin ⊔ LinearMap.ker TC'.mulVecLin) := by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hTA_map,
        hmap_mulVec, hxA]
      funext t; exact map_zero e.symm
    · have hadd : e.symm ∘ (y + z) = (e.symm ∘ y) + (e.symm ∘ z) := by
        funext t; exact map_add e.symm (y t) (z t)
      rw [hadd]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hTB_map, hmap_mulVec, hyB]
        funext t; exact map_zero e.symm
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hTC_map, hmap_mulVec, hzC]
        funext t; exact map_zero e.symm
  rw [hR α β γ A₁' B₁' C₁'] at hmem
  obtain ⟨u, ⟨huA, huB⟩, v, ⟨hvA, hvC⟩, huv⟩ := Submodule.mem_sup.1 hmem
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at huA huB hvA hvC
  have heq : y + z = (e ∘ u) + (e ∘ v) := by
    funext t
    have ht := congrFun huv t
    simpa [map_add] using congrArg e ht.symm
  rw [heq]
  refine Submodule.add_mem_sup ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (hker_iff TA TA' u hTA_map).2 huA
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (hker_iff TB TB' u hTB_map).2 huB
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (hker_iff TA TA' v hTA_map).2 hvA
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (hker_iff TC TC' v hTC_map).2 hvC

/-- `HasTricycleDistributivity` is preserved under finite products of commutative rings. -/
theorem hasTricycleDistributivity_prod.{v₁, v₂, v₃, u} {R S : Type u} [CommRing R]
    [CommRing S] (hR : HasTricycleDistributivity.{v₁, v₂, v₃} R)
    (hS : HasTricycleDistributivity.{v₁, v₂, v₃} S) :
    HasTricycleDistributivity.{v₁, v₂, v₃} (R × S) := by
  intro α β γ _ _ _ _ _ _ A₁ B₁ C₁ TA TB TC
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  let f1 := RingHom.fst R S
  let f2 := RingHom.snd R S
  let A1 : Matrix α α R := A₁.map f1
  let B1 : Matrix β β R := B₁.map f1
  let C1 : Matrix γ γ R := C₁.map f1
  let A2 : Matrix α α S := A₁.map f2
  let B2 : Matrix β β S := B₁.map f2
  let C2 : Matrix γ γ S := C₁.map f2
  let TA1 : Matrix ((α × β) × γ) ((α × β) × γ) R := (A1 ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
  let TB1 : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B1) ⊗ₖ 1
  let TC1 : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C1
  let TA2 : Matrix ((α × β) × γ) ((α × β) × γ) S := (A2 ⊗ₖ (1 : Matrix β β S)) ⊗ₖ 1
  let TB2 : Matrix ((α × β) × γ) ((α × β) × γ) S := ((1 : Matrix α α S) ⊗ₖ B2) ⊗ₖ 1
  let TC2 : Matrix ((α × β) × γ) ((α × β) × γ) S := ((1 : Matrix α α S) ⊗ₖ 1) ⊗ₖ C2
  have hproj1 : ∀ (M : Matrix ((α × β) × γ) ((α × β) × γ) (R × S)) (w : (α × β) × γ → R × S),
      M.map f1 *ᵥ (fun t => (w t).1) = fun t => (M *ᵥ w) t |>.1 := fun M w => by
    funext t; change ∑ s, f1 (M t s) * f1 (w s) = f1 (∑ s, M t s * w s)
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ => (map_mul f1 _ _).symm
  have hproj2 : ∀ (M : Matrix ((α × β) × γ) ((α × β) × γ) (R × S)) (w : (α × β) × γ → R × S),
      M.map f2 *ᵥ (fun t => (w t).2) = fun t => (M *ᵥ w) t |>.2 := fun M w => by
    funext t; change ∑ s, f2 (M t s) * f2 (w s) = f2 (∑ s, M t s * w s)
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ => (map_mul f2 _ _).symm
  have hTA1 : TA.map f1 = TA1 := by
    ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
    simp only [TA, TA1, A1, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;> simp [hj, hk]
  have hTB1 : TB.map f1 = TB1 := by
    ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
    simp only [TB, TB1, B1, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [hi, hk]
  have hTC1 : TC.map f1 = TC1 := by
    ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
    simp only [TC, TC1, C1, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hTA2 : TA.map f2 = TA2 := by
    ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
    simp only [TA, TA2, A2, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;> simp [hj, hk]
  have hTB2 : TB.map f2 = TB2 := by
    ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
    simp only [TB, TB2, B2, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [hi, hk]
  have hTC2 : TC.map f2 = TC2 := by
    ext ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩
    simp only [TC, TC2, C2, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  rintro x ⟨hxA, hxBC⟩
  obtain ⟨y, hyB, z, hzC, rfl⟩ := Submodule.mem_sup.1 hxBC
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hxA hyB hzC
  have hm1 : (fun t => (y t + z t).1) ∈
      LinearMap.ker TA1.mulVecLin ⊓
        (LinearMap.ker TB1.mulVecLin ⊔ LinearMap.ker TC1.mulVecLin) := by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hTA1]
      have := hproj1 TA (y + z); rw [hxA] at this; exact this
    · have hadd : (fun t => (y t + z t).1) = (fun t => (y t).1) + (fun t => (z t).1) := rfl
      rw [hadd]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hTB1]
        have := hproj1 TB y; rw [hyB] at this; exact this
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hTC1]
        have := hproj1 TC z; rw [hzC] at this; exact this
  have hm2 : (fun t => (y t + z t).2) ∈
      LinearMap.ker TA2.mulVecLin ⊓
        (LinearMap.ker TB2.mulVecLin ⊔ LinearMap.ker TC2.mulVecLin) := by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hTA2]
      have := hproj2 TA (y + z); rw [hxA] at this; exact this
    · have hadd : (fun t => (y t + z t).2) = (fun t => (y t).2) + (fun t => (z t).2) := rfl
      rw [hadd]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hTB2]
        have := hproj2 TB y; rw [hyB] at this; exact this
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hTC2]
        have := hproj2 TC z; rw [hzC] at this; exact this
  rw [hR α β γ A1 B1 C1] at hm1
  rw [hS α β γ A2 B2 C2] at hm2
  obtain ⟨u₁, ⟨hu1A, hu1B⟩, v₁, ⟨hv1A, hv1C⟩, huv1⟩ := Submodule.mem_sup.1 hm1
  obtain ⟨u₂, ⟨hu2A, hu2B⟩, v₂, ⟨hv2A, hv2C⟩, huv2⟩ := Submodule.mem_sup.1 hm2
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu1A hu1B hv1A hv1C
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu2A hu2B hv2A hv2C
  let u : (α × β) × γ → R × S := fun t => (u₁ t, u₂ t)
  let v : (α × β) × γ → R × S := fun t => (v₁ t, v₂ t)
  have hrecomb : y + z = u + v := by
    funext t
    exact Prod.ext (congrFun huv1 t).symm (congrFun huv2 t).symm
  have hker_pair : ∀ (M : Matrix ((α × β) × γ) ((α × β) × γ) (R × S))
      (M1 : Matrix _ _ R) (M2 : Matrix _ _ S) (w1 : (α × β) × γ → R) (w2 : (α × β) × γ → S),
      M.map f1 = M1 → M.map f2 = M2 → M1 *ᵥ w1 = 0 → M2 *ᵥ w2 = 0 →
      M *ᵥ (fun t => (w1 t, w2 t)) = 0 := fun M M1 M2 w1 w2 h1 h2 hw1 hw2 => by
    funext t
    refine Prod.ext ?_ ?_
    · have hp := hproj1 M (fun s => (w1 s, w2 s))
      rw [h1, hw1] at hp
      exact (congrFun hp t).symm
    · have hp := hproj2 M (fun s => (w1 s, w2 s))
      rw [h2, hw2] at hp
      exact (congrFun hp t).symm
  rw [hrecomb]
  refine Submodule.add_mem_sup ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hker_pair TA TA1 TA2 u₁ u₂ hTA1 hTA2 hu1A hu2A
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hker_pair TB TB1 TB2 u₁ u₂ hTB1 hTB2 hu1B hu2B
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hker_pair TA TA1 TA2 v₁ v₂ hTA1 hTA2 hv1A hv2A
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hker_pair TC TC1 TC2 v₁ v₂ hTC1 hTC2 hv1C hv2C

/-! ### Part 3: Characteristic-2 cyclic 2-group algebras are chain rings -/

/-- Frobenius identity `(x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)` in characteristic 2. -/
theorem add_pow_two_pow_charTwo {S : Type*} [CommRing S] (h2 : (2 : S) = 0) (x y : S) :
    ∀ k : ℕ, (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, sq, sq, sq]
    calc
      (x ^ 2 ^ k + y ^ 2 ^ k) * (x ^ 2 ^ k + y ^ 2 ^ k)
          = x ^ 2 ^ k * x ^ 2 ^ k + 2 * (x ^ 2 ^ k * y ^ 2 ^ k) +
            y ^ 2 ^ k * y ^ 2 ^ k := by ring
      _ = x ^ 2 ^ k * x ^ 2 ^ k + y ^ 2 ^ k * y ^ 2 ^ k := by
        rw [h2, zero_mul, add_zero]

/-- For any characteristic-2 field `K` and any finite cyclic 2-group `C`, the group algebra
`AddMonoidAlgebra K C` is a chain ring (every nonzero element is `unit * (single g₀ 1 + 1)^k`). -/
theorem isChainRing_addMonoidAlgebra_of_charTwo_field_twoPower_cyclic
    {K C : Type*} [Field K] (h2K : (2 : K) = 0) [AddCommGroup C] [Finite C] [IsAddCyclic C]
    {e : ℕ} (hexp : ∀ g : C, (2 ^ e) • g = 0) :
    IsChainRing (AddMonoidAlgebra K C) := by
  classical
  have := Fintype.ofFinite C
  obtain ⟨g₀, hg₀⟩ := IsAddCyclic.exists_zsmul_surjective (G := C)
  let S := AddMonoidAlgebra K C
  have h2S : (2 : S) = 0 := by
    rw [← one_add_one_eq_two]
    ext g
    change (1 : S).coeff g + (1 : S).coeff g = 0
    rw [← two_mul, h2K, zero_mul]
  let π : S := AddMonoidAlgebra.single g₀ (1 : K) + 1
  have hpow : ∀ n : ℕ, (AddMonoidAlgebra.single g₀ (1 : K)) ^ n =
      AddMonoidAlgebra.single (n • g₀) (1 : K) := fun n => by
    induction n with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ n ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
  have hπ_nil : π ^ (2 ^ e) = 0 := by
    dsimp only [π]
    rw [add_pow_two_pow_charTwo h2S, hpow, hexp g₀, one_pow, ← AddMonoidAlgebra.one_def,
      ← two_mul, mul_one, h2S]
  let φ : Polynomial K →+* S :=
    Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom (AddMonoidAlgebra.single g₀ (1 : K))
  have hφ_X1 : φ (Polynomial.X + 1) = π := by
    change Polynomial.eval₂ AddMonoidAlgebra.singleZeroRingHom
      (AddMonoidAlgebra.single g₀ (1 : K)) (Polynomial.X + 1) = π
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one]
  have hmon : ∀ (n : ℕ) (a : K), φ (Polynomial.monomial n a) =
      AddMonoidAlgebra.single (n • g₀) a := fun n a => by
    change Polynomial.eval₂ AddMonoidAlgebra.singleZeroRingHom
      (AddMonoidAlgebra.single g₀ (1 : K)) (Polynomial.monomial n a) = _
    rw [Polynomial.eval₂_monomial, hpow]
    change AddMonoidAlgebra.single (0 : C) a * AddMonoidAlgebra.single (n • g₀) (1 : K) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hnat : ∀ c : C, ∃ n : ℕ, n • g₀ = c := fun c => by
    obtain ⟨k, rfl⟩ := hg₀ c
    let N : ℕ := Fintype.card C
    have hN : 0 < N := Fintype.card_pos
    have hNg : (N : ℤ) • g₀ = 0 := by rw [natCast_zsmul]; exact card_nsmul_eq_zero
    let r : ℤ := k % (N : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by exact_mod_cast hN.ne')
    refine ⟨r.toNat, ?_⟩
    have hmod : k = (N : ℤ) * (k / (N : ℤ)) + r := (Int.mul_ediv_add_emod k (N : ℤ)).symm
    rw [← natCast_zsmul, Int.toNat_of_nonneg hr0]
    calc
      r • g₀ = ((N : ℤ) * (k / (N : ℤ))) • g₀ + r • g₀ := by
        rw [mul_comm, mul_zsmul, hNg, zsmul_zero, zero_add]
      _ = ((N : ℤ) * (k / (N : ℤ)) + r) • g₀ := (add_zsmul _ _ _).symm
      _ = k • g₀ := by rw [← hmod]
  have hsurj : Function.Surjective φ := fun s => by
    let idx : C → ℕ := fun c => Classical.choose (hnat c)
    have hidx : ∀ c : C, idx c • g₀ = c := fun c => Classical.choose_spec (hnat c)
    refine ⟨∑ c : C, Polynomial.monomial (idx c) (s.coeff c), ?_⟩
    rw [map_sum]
    have hs := AddMonoidAlgebra.sum_coeff_single s
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hs
    conv_rhs => rw [← hs]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hmon, hidx]
  have hpoly_factor : ∀ (d : ℕ) (p : Polynomial K), p.natDegree ≤ d → p ≠ 0 →
      ∃ (q : Polynomial K) (k : ℕ), p = q * (Polynomial.X + 1) ^ k ∧ ¬ (Polynomial.X + 1) ∣ q := by
    intro d
    induction d with
    | zero =>
      intro p hdeg hp0
      refine ⟨p, 0, by simp, fun hdvd => ?_⟩
      obtain ⟨r, hr⟩ := hdvd
      have hr0 : r ≠ 0 := fun h => hp0 (by rw [hr, h, mul_zero])
      have hX1_ne : (Polynomial.X + 1 : Polynomial K) ≠ 0 := Polynomial.X_add_C_ne_zero 1
      have hdeg_eq : p.natDegree = (Polynomial.X + 1 : Polynomial K).natDegree + r.natDegree := by
        rw [hr, Polynomial.natDegree_mul hX1_ne hr0]
      have hX1_deg : (Polynomial.X + 1 : Polynomial K).natDegree = 1 :=
        Polynomial.natDegree_X_add_C 1
      omega
    | succ d ih =>
      intro p hdeg hp0
      by_cases hdvd : (Polynomial.X + 1) ∣ p
      · obtain ⟨r, hr⟩ := hdvd
        have hr0 : r ≠ 0 := fun h => hp0 (by rw [hr, h, mul_zero])
        have hX1_ne : (Polynomial.X + 1 : Polynomial K) ≠ 0 := Polynomial.X_add_C_ne_zero 1
        have hdeg_eq : p.natDegree = (Polynomial.X + 1 : Polynomial K).natDegree + r.natDegree := by
          rw [hr, Polynomial.natDegree_mul hX1_ne hr0]
        have hX1_deg : (Polynomial.X + 1 : Polynomial K).natDegree = 1 :=
          Polynomial.natDegree_X_add_C 1
        have hrdeg : r.natDegree ≤ d := by omega
        obtain ⟨q, k, hq, hnd⟩ := ih r hrdeg hr0
        refine ⟨q, k + 1, ?_, hnd⟩
        rw [hr, hq, pow_succ]; ring
      · exact ⟨p, 0, by simp, hdvd⟩
  have hform : ∀ r : S, r = 0 ∨ ∃ (u : Sˣ) (k : ℕ), r = (u : S) * π ^ k := fun r => by
    obtain ⟨p, rfl⟩ := hsurj r
    by_cases hp0 : p = 0
    · left; rw [hp0, map_zero]
    · obtain ⟨q, k, rfl, hnd⟩ := hpoly_factor p.natDegree p le_rfl hp0
      have hirr : Irreducible (Polynomial.X + 1 : Polynomial K) :=
        Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 1)
      have hcop : IsCoprime (Polynomial.X + 1 : Polynomial K) q :=
        hirr.coprime_iff_not_dvd.2 hnd
      have hcop_pow : IsCoprime ((Polynomial.X + 1 : Polynomial K) ^ (2 ^ e)) q :=
        hcop.pow_left
      obtain ⟨a, b, hab⟩ := hcop_pow
      have hunit : IsUnit (φ q) := by
        refine isUnit_iff_exists_inv.2 ⟨φ b, ?_⟩
        have hmap := congrArg φ hab
        rw [map_add, map_mul, map_mul, map_pow, hφ_X1, hπ_nil, mul_zero, zero_add, map_one,
          mul_comm] at hmap
        exact hmap
      obtain ⟨u, hu⟩ := hunit
      right
      refine ⟨u, k, ?_⟩
      rw [map_mul, map_pow, hφ_X1, hu]
  intro x y
  rcases hform x with rfl | ⟨u, a, rfl⟩
  · right; exact dvd_zero y
  · rcases hform y with rfl | ⟨v, b, rfl⟩
    · left; exact dvd_zero _
    · by_cases hab : a ≤ b
      · left
        refine ⟨(↑u⁻¹ : S) * (v : S) * π ^ (b - a), ?_⟩
        calc
          (v : S) * π ^ b = ((u : S) * (↑u⁻¹ : S)) * (v : S) * (π ^ a * π ^ (b - a)) := by
            rw [Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_of_le hab]
          _ = (u : S) * π ^ a * ((↑u⁻¹ : S) * (v : S) * π ^ (b - a)) := by ring
      · right
        have hba : b ≤ a := by omega
        refine ⟨(↑v⁻¹ : S) * (u : S) * π ^ (a - b), ?_⟩
        calc
          (u : S) * π ^ a = ((v : S) * (↑v⁻¹ : S)) * (u : S) * (π ^ b * π ^ (a - b)) := by
            rw [Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_of_le hba]
          _ = (v : S) * π ^ b * ((↑v⁻¹ : S) * (u : S) * π ^ (a - b)) := by ring

/-! ### Part 4: Distributivity for all cyclic-Sylow-2 finite abelian groups -/

/-- **Sufficiency (`⇐`) of the exact 2-torsion distributivity criterion** (arXiv:2508.10714,
Lemma in the proof of Thm. `thm::dzdx`): Menon et al.'s distributivity lemma holds over `𝔽₂[N]`
for **every** finite abelian group `N` with `Fintype.card {g : N // g + g = 0} ≤ 2` (cyclic
Sylow 2-subgroup), including all cyclic groups `ZMod n` (even or odd) and all odd-order abelian
groups. -/
theorem ker_inf_sup_eq_addMonoidAlgebra_of_twoTorsion_le_two.{v₁, v₂, v₃, u}
    {N : Type u} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (h2 : Fintype.card {g : N // g + g = 0} ≤ 2)
    {α : Type v₁} {β : Type v₂} {γ : Type v₃} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A₁ : Matrix α α (AddMonoidAlgebra F2 N))
    (B₁ : Matrix β β (AddMonoidAlgebra F2 N))
    (C₁ : Matrix γ γ (AddMonoidAlgebra F2 N)) :
    let R := AddMonoidAlgebra F2 N
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  have hD : HasTricycleDistributivity.{v₁, v₂, v₃} (AddMonoidAlgebra F2 N) :=
    prop_addMonoidAlgebra_of_twoTorsion_le_two
      (fun R _ => HasTricycleDistributivity.{v₁, v₂, v₃} R)
      (fun e hR => hasTricycleDistributivity_of_ringEquiv e hR)
      (fun hR hS => hasTricycleDistributivity_prod hR hS)
      (fun {R} _ _ => by
        intro α' β' γ' _ _ _ _ _ _ A' B' C'
        ext x
        constructor <;> (intro _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _))
      (fun {K} _ h2K {C} _ _ _ e hexp => by
        intro α' β' γ' _ _ _ _ _ _ A' B' C'
        exact ker_inf_sup_eq_of_isChainRing
          (isChainRing_addMonoidAlgebra_of_charTwo_field_twoPower_cyclic h2K hexp) A' B' C')
      h2
  exact hD α β γ A₁ B₁ C₁

/-- Menon et al.'s distributivity lemma holds over `𝔽₂[N]` for every finite cyclic group `N`
(even or odd order). -/
theorem ker_inf_sup_eq_addMonoidAlgebra_of_isAddCyclic
    {N α β γ : Type*} [AddCommGroup N] [Finite N] [IsAddCyclic N]
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A₁ : Matrix α α (AddMonoidAlgebra F2 N))
    (B₁ : Matrix β β (AddMonoidAlgebra F2 N))
    (C₁ : Matrix γ γ (AddMonoidAlgebra F2 N)) :
    let R := AddMonoidAlgebra F2 N
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  classical
  have := Fintype.ofFinite N
  exact ker_inf_sup_eq_addMonoidAlgebra_of_twoTorsion_le_two
    twoTorsion_le_two_of_isAddCyclic A₁ B₁ C₁

/-- Menon et al.'s distributivity lemma holds over `𝔽₂[ZMod n]` for every `n ≥ 1`
(including `ℤ₂, ℤ₄, ℤ₆, ...`). -/
theorem ker_inf_sup_eq_addMonoidAlgebra_zmod (n : ℕ) [NeZero n]
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A₁ : Matrix α α (AddMonoidAlgebra F2 (ZMod n)))
    (B₁ : Matrix β β (AddMonoidAlgebra F2 (ZMod n)))
    (C₁ : Matrix γ γ (AddMonoidAlgebra F2 (ZMod n))) :
    let R := AddMonoidAlgebra F2 (ZMod n)
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin :=
  ker_inf_sup_eq_addMonoidAlgebra_of_isAddCyclic A₁ B₁ C₁

/-! ### Part 5: Universal failure when `2 < |N[2]|` and exact four-way equivalence -/

namespace Counterexample

/-- **Universal refutation of Menon et al.'s distributivity lemma for every non-cyclic-Sylow-2
finite abelian group `N`**: whenever `2 < Fintype.card {g : N // g + g = 0}`, there exist
`1 × 1` matrices `A₁, B₁, C₁` over `𝔽₂[N]` (built from two distinct nonzero 2-torsion elements
`g₁, g₂ ∈ N`: `a = 1 + g₂`, `b = 1 + g₁`, `c = g₁ + g₂`) for which
`ker T_A ∩ (ker T_B + ker T_C) ≠ (ker T_A ∩ ker T_B) + (ker T_A ∩ ker T_C)`. -/
theorem not_ker_inf_sup_eq_of_two_lt_twoTorsion {N : Type*} [AddCommGroup N] [Fintype N]
    [DecidableEq N] (h2 : 2 < Fintype.card {g : N // g + g = 0}) :
    ∃ A₁ B₁ C₁ : Matrix Unit Unit (AddMonoidAlgebra F2 N),
      let R := AddMonoidAlgebra F2 N
      let TA : Matrix ((Unit × Unit) × Unit) ((Unit × Unit) × Unit) R :=
        (A₁ ⊗ₖ (1 : Matrix Unit Unit R)) ⊗ₖ 1
      let TB : Matrix ((Unit × Unit) × Unit) ((Unit × Unit) × Unit) R :=
        ((1 : Matrix Unit Unit R) ⊗ₖ B₁) ⊗ₖ 1
      let TC : Matrix ((Unit × Unit) × Unit) ((Unit × Unit) × Unit) R :=
        ((1 : Matrix Unit Unit R) ⊗ₖ 1) ⊗ₖ C₁
      LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) ≠
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
          LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  let t0 : {g : N // g + g = 0} := ⟨0, add_zero 0⟩
  have hcard_erase : 1 < (Finset.univ.erase t0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ]; omega
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.1 hcard_erase
  let g₁ : N := t1.val
  let g₂ : N := t2.val
  have hg1 : g₁ + g₁ = 0 := t1.property
  have hg2 : g₂ + g₂ = 0 := t2.property
  have hg1_ne : g₁ ≠ 0 := fun h => (Finset.mem_erase.1 ht1).1 (Subtype.ext h)
  have hg2_ne : g₂ ≠ 0 := fun h => (Finset.mem_erase.1 ht2).1 (Subtype.ext h)
  have hg12 : g₁ ≠ g₂ := fun h => ht12 (Subtype.ext h)
  let R := AddMonoidAlgebra F2 N
  let e1 : R := AddMonoidAlgebra.single g₁ (1 : F2)
  let e2 : R := AddMonoidAlgebra.single g₂ (1 : F2)
  let a : R := 1 + e2
  let b : R := 1 + e1
  let c : R := e1 + e2
  have h2R : (2 : R) = 0 := two_eq_zero_addMonoidAlgebra
  have hself : ∀ r : R, r + r = 0 := fun r => by rw [← two_mul, h2R, zero_mul]
  have he1_sq : e1 * e1 = 1 := by
    dsimp only [e1]
    rw [AddMonoidAlgebra.single_mul_single, hg1, mul_one]
    exact AddMonoidAlgebra.one_def.symm
  have he2_sq : e2 * e2 = 1 := by
    dsimp only [e2]
    rw [AddMonoidAlgebra.single_mul_single, hg2, mul_one]
    exact AddMonoidAlgebra.one_def.symm
  have ha_sq : a * a = 0 := by
    calc
      a * a = 1 + (e2 + e2) + e2 * e2 := by dsimp [a]; ring
      _ = 1 + 1 := by rw [hself e2, add_zero, he2_sq]
      _ = 0 := hself 1
  have hb_sq : b * b = 0 := by
    calc
      b * b = 1 + (e1 + e1) + e1 * e1 := by dsimp [b]; ring
      _ = 1 + 1 := by rw [hself e1, add_zero, he1_sq]
      _ = 0 := hself 1
  have hab_eq : a + b = c := by
    calc
      a + b = (1 + 1) + (e1 + e2) := by dsimp [a, b]; ring
      _ = c := by rw [hself 1, zero_add]
  have hc_sq : c * c = 0 := by
    calc
      c * c = e1 * e1 + (e1 * e2 + e1 * e2) + e2 * e2 := by dsimp [c]; ring
      _ = 1 + 1 := by rw [he1_sq, he2_sq, hself (e1 * e2), add_zero]
      _ = 0 := hself 1
  have hcoeff_single_mul : ∀ (g : N) (r : R) (h : N),
      (AddMonoidAlgebra.single g (1 : F2) * r).coeff h = r.coeff (h - g) := fun g r h => by
    have hr := AddMonoidAlgebra.sum_coeff_single r
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hr
    conv_lhs => rw [← hr, Finset.mul_sum]
    simp_rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have hpush : (∑ k : N, AddMonoidAlgebra.single (g + k) (r.coeff k)).coeff h =
        ∑ k : N, (AddMonoidAlgebra.single (g + k) (r.coeff k)).coeff h := by
      simp [AddMonoidAlgebra.coeff_sum]
    rw [hpush, Finset.sum_eq_single (h - g)]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro k _ hk
      have hne : g + k ≠ h := fun heq => hk (eq_sub_of_add_eq' heq)
      simp [AddMonoidAlgebra.coeff_single, hne]
    · simp
  have hneg_g1 : (0 : N) - g₁ = g₁ := by
    calc
      0 - g₁ = (g₁ + g₁) - g₁ := by rw [hg1]
      _ = g₁ := by abel
  have hneg_g2 : (0 : N) - g₂ = g₂ := by
    calc
      0 - g₂ = (g₂ + g₂) - g₂ := by rw [hg2]
      _ = g₂ := by abel
  -- `φ r = r.coeff 0 + r.coeff g₁` separates `a` from `(ker a ∩ ker b) + (ker a ∩ ker c)`.
  let φ : R → F2 := fun r => r.coeff 0 + r.coeff g₁
  have hcoeff_add : ∀ (r s : R) (x : N), (r + s).coeff x = r.coeff x + s.coeff x := fun _ _ _ => rfl
  have hcoeff_zero : ∀ (x : N), (0 : R).coeff x = 0 := fun _ => rfl
  have hφ_add : ∀ r s : R, φ (r + s) = φ r + φ s := fun r s => by
    dsimp only [φ]; rw [hcoeff_add, hcoeff_add]; ring
  have hφ_ker_b : ∀ r : R, b * r = 0 → φ r = 0 := fun r hbr => by
    have h0 := congrArg (fun t : R => t.coeff 0) hbr
    dsimp only [b, e1] at h0
    rw [add_mul, one_mul, hcoeff_add, hcoeff_zero, hcoeff_single_mul, hneg_g1] at h0
    exact h0
  have hφ_ker_ac : ∀ r : R, a * r = 0 → c * r = 0 → φ r = 0 := fun r har hcr => by
    have ha0 := congrArg (fun t : R => t.coeff 0) har
    dsimp only [a, e2] at ha0
    rw [add_mul, one_mul, hcoeff_add, hcoeff_zero, hcoeff_single_mul, hneg_g2] at ha0
    have hc0 := congrArg (fun t : R => t.coeff 0) hcr
    dsimp only [c, e1, e2] at hc0
    rw [add_mul, hcoeff_add, hcoeff_zero, hcoeff_single_mul, hcoeff_single_mul,
      hneg_g1, hneg_g2] at hc0
    have hsum : φ r = (r.coeff 0 + r.coeff g₂) + (r.coeff g₁ + r.coeff g₂) := by
      dsimp only [φ]
      calc
        r.coeff 0 + r.coeff g₁ = r.coeff 0 + r.coeff g₁ + (r.coeff g₂ + r.coeff g₂) := by
          rw [F2.add_self, add_zero]
        _ = (r.coeff 0 + r.coeff g₂) + (r.coeff g₁ + r.coeff g₂) := by ring
    rw [hsum, ha0, hc0, add_zero]
  have hφ_a : φ a = 1 := by
    have h1 : (1 : R) = AddMonoidAlgebra.single (0 : N) (1 : F2) := AddMonoidAlgebra.one_def
    dsimp only [φ, a, e2]
    rw [h1, hcoeff_add, hcoeff_add]
    simp [AddMonoidAlgebra.coeff_single, hg1_ne.symm, hg2_ne, hg12.symm]
  let A₁ : Matrix Unit Unit R := Matrix.of fun _ _ => a
  let B₁ : Matrix Unit Unit R := Matrix.of fun _ _ => b
  let C₁ : Matrix Unit Unit R := Matrix.of fun _ _ => c
  refine ⟨A₁, B₁, C₁, ?_⟩
  intro R' TA TB TC heq
  let u0 : (Unit × Unit) × Unit := (((), ()), ())
  have hsum_u0 : ∀ f : (Unit × Unit) × Unit → R, (∑ x, f x) = f u0 := fun f => by
    rw [show (Finset.univ : Finset ((Unit × Unit) × Unit)) = {u0} by
      ext ⟨⟨_, _⟩, _⟩; simp [u0], Finset.sum_singleton]
  have hTA_val : ∀ v : (Unit × Unit) × Unit → R, TA *ᵥ v = 0 ↔ a * v u0 = 0 := fun v => by
    constructor
    · intro hv
      simpa [TA, A₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using congrFun hv u0
    · intro hv
      funext ⟨⟨_, _⟩, _⟩
      simpa [TA, A₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using hv
  have hTB_val : ∀ v : (Unit × Unit) × Unit → R, TB *ᵥ v = 0 ↔ b * v u0 = 0 := fun v => by
    constructor
    · intro hv
      simpa [TB, B₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using congrFun hv u0
    · intro hv
      funext ⟨⟨_, _⟩, _⟩
      simpa [TB, B₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using hv
  have hTC_val : ∀ v : (Unit × Unit) × Unit → R, TC *ᵥ v = 0 ↔ c * v u0 = 0 := fun v => by
    constructor
    · intro hv
      simpa [TC, C₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using congrFun hv u0
    · intro hv
      funext ⟨⟨_, _⟩, _⟩
      simpa [TC, C₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using hv
  let va : (Unit × Unit) × Unit → R := fun _ => a
  let vb : (Unit × Unit) × Unit → R := fun _ => b
  let vc : (Unit × Unit) × Unit → R := fun _ => c
  have hva_mem : va ∈
      LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) := by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hTA_val]; exact ha_sq
    · have hdecomp : va = vb + vc := by
        funext t
        change a = b + c
        rw [← hab_eq]
        calc
          a = a + (b + b) := by rw [hself b, add_zero]
          _ = b + (a + b) := by ring
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hTB_val]; exact hb_sq
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hTC_val]; exact hc_sq
  rw [heq] at hva_mem
  obtain ⟨v1, ⟨hv1A, hv1B⟩, v2, ⟨hv2A, hv2C⟩, hv12⟩ := Submodule.mem_sup.1 hva_mem
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hTA_val] at hv1A hv2A
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hTB_val] at hv1B
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hTC_val] at hv2C
  have hval_eq : v1 u0 + v2 u0 = a := congrFun hv12 u0
  have h0 : φ a = 0 := by
    rw [← hval_eq, hφ_add, hφ_ker_b _ hv1B, hφ_ker_ac _ hv2A hv2C, add_zero]
  rw [hφ_a] at h0
  exact one_ne_zero h0

end Counterexample

/-- **Exact sharp classification of Menon et al.'s distributivity lemma across all finite abelian
groups `N`** (arXiv:2508.10714v2, proof of Thm. `thm::dzdx`): the distributivity identity
`ker T_A ∩ (ker T_B + ker T_C) = (ker T_A ∩ ker T_B) + (ker T_A ∩ ker T_C)` holds for all finite
matrices `A₁, B₁, C₁` over `𝔽₂[N]` if and only if `Fintype.card {g : N // g + g = 0} ≤ 2`
(equivalently, `N` has cyclic Sylow 2-subgroup). -/
theorem distributivity_addMonoidAlgebra_iff_twoTorsion_le_two
    {N : Type*} [AddCommGroup N] [Fintype N] [DecidableEq N] :
    HasTricycleDistributivity.{0, 0, 0} (AddMonoidAlgebra F2 N) ↔
      Fintype.card {g : N // g + g = 0} ≤ 2 := by
  constructor
  · intro hD
    by_contra hnot
    have hgt : 2 < Fintype.card {g : N // g + g = 0} := by omega
    obtain ⟨A₁, B₁, C₁, hne⟩ := Counterexample.not_ker_inf_sup_eq_of_two_lt_twoTorsion hgt
    exact hne (hD Unit Unit Unit A₁ B₁ C₁)
  · intro h2 α β γ _ _ _ _ _ _ A₁ B₁ C₁
    exact ker_inf_sup_eq_addMonoidAlgebra_of_twoTorsion_le_two h2 A₁ B₁ C₁

/-- **Equivalence with the principal ideal ring property**: over `𝔽₂[N]` for any finite abelian
group `N`, Menon et al.'s distributivity lemma holds for all finite matrices if and only if
`AddMonoidAlgebra F2 N` is a principal ideal ring. -/
theorem distributivity_addMonoidAlgebra_iff_isPrincipalIdealRing
    {N : Type*} [AddCommGroup N] [Finite N] :
    HasTricycleDistributivity.{0, 0, 0} (AddMonoidAlgebra F2 N) ↔
      IsPrincipalIdealRing (AddMonoidAlgebra F2 N) := by
  classical
  have := Fintype.ofFinite N
  exact distributivity_addMonoidAlgebra_iff_twoTorsion_le_two.trans
    isPrincipalIdealRing_addMonoidAlgebra_iff_twoTorsion_le_two.symm

end Tricycle

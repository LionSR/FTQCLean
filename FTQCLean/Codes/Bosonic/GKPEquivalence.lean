/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPDistance
import FTQCLean.ForMathlib.LinearAlgebra.HadamardPSD
import FTQCLean.ForMathlib.Symplectic.IntegralStandardForm
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Symplectic equivalence of GKP codes

A symplectic matrix acts on the stabilizer lattice of a GKP code as a Gaussian unitary does on the
code. We classify the lattices up to this action and prove two bounds of Conrad, Eisert and Arzani
(arXiv:2109.14645v3). The statements are about lattices.

## Main definitions

* `GKP.SympEquiv`: symplectic equivalence of lattices.
* `GKP.boxCode D`: the square codes with `D j` levels on the modes `j`.
* `GKP.Code.divisors`: the elementary divisors of the Gram matrix, each a multiple of the next one.

## Main statements

* `GKP.Code.exists_gen_eq_mul_transpose_iff` (Theorem 2): bases with the same Gram matrix differ by
  a symplectic matrix.
* `GKP.Code.sympEquiv_boxCode` (Corollary 1): every code is equivalent to a product of square codes.
* `GKP.Code.sympEquiv_iff_divisors_eq`, `GKP.divisors_boxCode`, `GKP.Code.prod_divisors`: the
  classes with `d` levels correspond to the divisor chains with product `d`. The source counts all
  factorizations of `d`; see `docs/paper-gaps/conrad22_lattice_bases.tex`.
* `GKP.Code.divisors_of_prime` (Corollary 2): the case of a prime number of levels.
* `GKP.Code.logb_numLevels_le` (Theorem 1): `k ≤ 2n log₂ C`.
* `GKP.le_div_sqrt_of_distGE` (Theorem 4): the squeezing bound on the distance.
-/

open Matrix Module

namespace GKP

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two lattices are symplectically equivalent if a symplectic matrix takes one onto the other
(arXiv:2109.14645v3, §4). -/
def SympEquiv (L L' : Submodule ℤ (Symp ι ℝ)) : Prop :=
  ∃ S ∈ symplecticGroup ι ℝ, ∀ y, y ∈ L ↔ S *ᵥ y ∈ L'

omit [DecidableEq ι] in
theorem map_intCast_mul (A B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem exists_mulVec_eq {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hS : S ∈ symplecticGroup ι ℝ)
    (y : Symp ι ℝ) : ∃ x : Symp ι ℝ, S *ᵥ x = y :=
  ⟨S⁻¹ *ᵥ y, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (SymplecticGroup.symplectic_det hS), one_mulVec]⟩

/-- A symplectic equivalence of lattices is one of their symplectic duals. -/
theorem mem_symplecticDual_iff_of_symp {L L' : Submodule ℤ (Symp ι ℝ)}
    {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hS : S ∈ symplecticGroup ι ℝ)
    (h : ∀ y, y ∈ L ↔ S *ᵥ y ∈ L') (y : Symp ι ℝ) :
    y ∈ symplecticDual L ↔ S *ᵥ y ∈ symplecticDual L' := by
  have hf := (Symp.mem_symplecticGroup_iff S).1 hS
  constructor
  · intro hy x hx
    obtain ⟨x, rfl⟩ := exists_mulVec_eq hS x
    rw [hf]
    exact hy x ((h x).2 hx)
  · intro hy x hx
    rw [← hf]
    exact hy _ ((h x).1 hx)

/-- Bases of the same lattice differ by a unimodular matrix. -/
theorem Lattice.exists_unimodular {Λ Λ' : Lattice ι} (h : Λ.carrier = Λ'.carrier) :
    ∃ U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, IsUnit U.det ∧
      Λ'.gen = U.map (Int.cast : ℤ → ℝ) * Λ.gen := by
  let b' : Basis (ι ⊕ ι) ℤ Λ.carrier := Λ'.basis.map (LinearEquiv.ofEq _ _ h.symm)
  have hb' : ∀ i, (b' i : Symp ι ℝ) = Λ'.gen i := fun i => by simp [b']
  refine ⟨(Λ.basis.toMatrix b')ᵀ, ?_, ?_⟩
  · have h1 := Λ.basis.isUnit_det b'
    rwa [Basis.det_apply, ← det_transpose] at h1
  · ext i j
    have h1 := congrArg (Subtype.val (p := (· ∈ Λ.carrier))) (Λ.basis.sum_toMatrix_smul_self b' i)
    rw [hb', Submodule.coe_sum] at h1
    refine (congrFun h1 j).symm.trans ((Finset.sum_apply _ _ _).trans
      (Eq.trans ?_ (Matrix.mul_apply (α := ℝ)).symm))
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [zsmul_eq_mul]

/-- A unimodular change of basis does not change the lattice. -/
theorem Lattice.carrier_eq_of_unimodular {Λ Λ' : Lattice ι} {U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ}
    (hU : IsUnit U.det) (h : Λ'.gen = U.map (Int.cast : ℤ → ℝ) * Λ.gen) :
    Λ'.carrier = Λ.carrier := by
  have key : ∀ {Λ Λ' : Lattice ι} {U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ},
      Λ'.gen = U.map (Int.cast : ℤ → ℝ) * Λ.gen → Λ'.carrier ≤ Λ.carrier := by
    intro Λ Λ' U h
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have : Λ'.gen i = ∑ k, U i k • Λ.gen k := by
      funext j
      refine (congrFun (congrFun h i) j).trans ((Matrix.mul_apply (α := ℝ)).trans
        (Eq.trans ?_ (Finset.sum_apply j _ fun k => U i k • (Λ.gen k : Symp ι ℝ)).symm))
      exact Finset.sum_congr rfl fun k _ => by simp [zsmul_eq_mul]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine le_antisymm (key h) (key (U := U⁻¹) ?_)
  have h1 : (U⁻¹).map (Int.cast : ℤ → ℝ) * U.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul, nonsing_inv_mul U hU]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h, ← Matrix.mul_assoc, h1, Matrix.one_mul]

variable {C C' : Code ι}

theorem Code.gramInt_map_eq (C : Code ι) :
    C.gen * J ι ℝ * C.genᵀ = C.gramInt.map (Int.cast : ℤ → ℝ) := C.gram_eq

/-- **Symplectic equivalence of bases** (arXiv:2109.14645v3, Theorem 2): a symplectic matrix takes
the basis of one code to the basis of another if and only if the Gram matrices are equal. The
source states this for Gram matrices in standard form; that is not needed. -/
theorem Code.exists_gen_eq_mul_transpose_iff :
    (∃ S ∈ symplecticGroup ι ℝ, C'.gen = C.gen * Sᵀ) ↔ C'.gramInt = C.gramInt := by
  constructor
  · rintro ⟨S, hS, h⟩
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_
    simp only
    rw [← C'.gramInt_map_eq, ← C.gramInt_map_eq, h, transpose_mul, transpose_transpose]
    have h1 : Sᵀ * J ι ℝ * S = J ι ℝ := by
      have := (SymplecticGroup.mem_iff (A := Sᵀ)).1 (SymplecticGroup.transpose_mem hS)
      rwa [transpose_transpose] at this
    calc C.gen * Sᵀ * J ι ℝ * (S * C.genᵀ) = C.gen * (Sᵀ * J ι ℝ * S) * C.genᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  · intro h
    have hG : C'.gen * J ι ℝ * C'.genᵀ = C.gen * J ι ℝ * C.genᵀ := by
      rw [C'.gramInt_map_eq, C.gramInt_map_eq, h]
    have hu := C.toLattice.isUnit_det_gen
    have hR : C.gen⁻¹ * C'.gen ∈ symplecticGroup ι ℝ := by
      rw [SymplecticGroup.mem_iff, transpose_mul]
      calc C.gen⁻¹ * C'.gen * J ι ℝ * (C'.genᵀ * C.gen⁻¹ᵀ)
          = C.gen⁻¹ * (C'.gen * J ι ℝ * C'.genᵀ) * C.gen⁻¹ᵀ := by simp only [Matrix.mul_assoc]
        _ = (C.gen⁻¹ * C.gen) * J ι ℝ * (C.gen⁻¹ * C.gen)ᵀ := by
          rw [hG, transpose_mul]; simp only [Matrix.mul_assoc]
        _ = J ι ℝ := by rw [nonsing_inv_mul _ hu]; simp
    refine ⟨(C.gen⁻¹ * C'.gen)ᵀ, SymplecticGroup.transpose_mem hR, ?_⟩
    rw [transpose_transpose, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]

/-- The image of a code under a symplectic matrix. -/
noncomputable def Code.symp (C : Code ι) (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (hS : S ∈ symplecticGroup ι ℝ) : Code ι where
  gen := C.gen * Sᵀ
  det_ne_zero := by
    rw [det_mul, det_transpose]
    exact mul_ne_zero C.det_ne_zero (SymplecticGroup.symplectic_det hS).ne_zero
  gramInt := C.gramInt
  gram_eq := by
    rw [← C.gramInt_map_eq]
    have h1 : Sᵀ * J ι ℝ * S = J ι ℝ := by
      have := (SymplecticGroup.mem_iff (A := Sᵀ)).1 (SymplecticGroup.transpose_mem hS)
      rwa [transpose_transpose] at this
    change C.gen * Sᵀ * J ι ℝ * (C.gen * Sᵀ)ᵀ = _
    rw [transpose_mul, transpose_transpose]
    calc C.gen * Sᵀ * J ι ℝ * (S * C.genᵀ) = C.gen * (Sᵀ * J ι ℝ * S) * C.genᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]

omit [DecidableEq ι] in
theorem gen_mul_transpose_apply (M S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (i : ι ⊕ ι) :
    (M * Sᵀ) i = S *ᵥ M i := by
  funext j
  exact (Matrix.mul_apply (α := ℝ)).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)

theorem Code.mem_symp_iff (C : Code ι) {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hS : S ∈ symplecticGroup ι ℝ) (y : Symp ι ℝ) :
    y ∈ C.carrier ↔ S *ᵥ y ∈ (C.symp S hS).carrier := by
  have hinj : Function.Injective (S *ᵥ · : Symp ι ℝ → Symp ι ℝ) := by
    exact mulVec_injective_of_isUnit
      ((isUnit_iff_isUnit_det S).2 (SymplecticGroup.symplectic_det hS))
  have hmap : (C.symp S hS).carrier = C.carrier.map (S.mulVecLin.restrictScalars ℤ) := by
    rw [Code.carrier, Lattice.carrier, Code.carrier, Lattice.carrier, Submodule.map_span]
    refine congrArg _ (Eq.trans ?_ (Set.range_comp _ _))
    exact congrArg Set.range (funext fun i => gen_mul_transpose_apply C.gen S i)
  rw [hmap, Submodule.mem_map]
  exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨x, hx, h⟩ => hinj h ▸ hx⟩

/-- The lattices of two codes are symplectically equivalent if and only if their integer Gram
matrices are congruent by a unimodular matrix. -/
theorem Code.sympEquiv_iff :
    SympEquiv C.carrier C'.carrier ↔ ∃ U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, IsUnit U.det ∧
      U * C.gramInt * Uᵀ = C'.gramInt := by
  have hcast : ∀ U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ,
      (U * C.gramInt * Uᵀ).map (Int.cast : ℤ → ℝ) =
        (U.map (Int.cast : ℤ → ℝ) * C.gen) * J ι ℝ * (U.map (Int.cast : ℤ → ℝ) * C.gen)ᵀ := by
    intro U
    rw [map_intCast_mul, map_intCast_mul, ← C.gramInt_map_eq, transpose_mul, transpose_map]
    simp only [Matrix.mul_assoc]
  constructor
  · rintro ⟨S, hS, h⟩
    have hL : (C.symp S hS).carrier = C'.carrier := by
      ext y
      obtain ⟨x, rfl⟩ := exists_mulVec_eq hS y
      rw [← C.mem_symp_iff hS, h]
    obtain ⟨U, hU, hgen⟩ := Lattice.exists_unimodular hL
    refine ⟨U, hU, Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_⟩
    simp only
    have h2 : C'.gen = U.map (Int.cast : ℤ → ℝ) * C.gen * Sᵀ := by
      rw [hgen, Matrix.mul_assoc]; rfl
    have h1 : Sᵀ * J ι ℝ * S = J ι ℝ := by
      have := (SymplecticGroup.mem_iff (A := Sᵀ)).1 (SymplecticGroup.transpose_mem hS)
      rwa [transpose_transpose] at this
    rw [hcast, ← C'.gramInt_map_eq, h2, transpose_mul _ Sᵀ, transpose_transpose]
    conv_lhs => rw [← h1]
    simp only [Matrix.mul_assoc]
  · rintro ⟨U, hU, h⟩
    have hUR : IsUnit (U.map (Int.cast : ℤ → ℝ)).det := by
      have := hU.map (Int.castRingHom ℝ)
      rwa [RingHom.map_det] at this
    let C₁ : Code ι :=
      { gen := U.map (Int.cast : ℤ → ℝ) * C.gen
        det_ne_zero := by rw [det_mul]; exact mul_ne_zero hUR.ne_zero C.det_ne_zero
        gramInt := C'.gramInt
        gram_eq := by rw [← h, hcast]; rfl }
    obtain ⟨S, hS, hgen⟩ := (Code.exists_gen_eq_mul_transpose_iff (C := C₁) (C' := C')).2 rfl
    have hC₁ : C₁.carrier = C.carrier := Lattice.carrier_eq_of_unimodular (U := U) hU rfl
    have hC' : C'.carrier = (C₁.symp S hS).carrier := by
      rw [Code.carrier, Lattice.carrier, hgen]; rfl
    exact ⟨S, hS, fun y => by rw [← hC₁, C₁.mem_symp_iff hS, hC']⟩

/-- The code of `D j` levels of the square code on mode `j`: its lattice is `⨁ √(D j) ℤ²`. The basis
lists the shifts of `p` first, so that the Gram matrix is `J₂ ⊗ D` in the convention of the
source. -/
noncomputable def boxCode (D : ι → ℕ) (hD : ∀ i, 0 < D i) : Code ι where
  gen := fromBlocks 0 (diagonal fun i => Real.sqrt (D i)) (diagonal fun i => Real.sqrt (D i)) 0
  det_ne_zero := by
    have h : IsUnit (fromBlocks 0 (diagonal fun i => Real.sqrt (D i))
        (diagonal fun i => Real.sqrt (D i)) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
      refine IsUnit.of_mul_eq_one (fromBlocks 0 (diagonal fun i => (Real.sqrt (D i))⁻¹)
        (diagonal fun i => (Real.sqrt (D i))⁻¹) 0) ?_
      have h1 : ∀ i, Real.sqrt (D i) * (Real.sqrt (D i))⁻¹ = 1 := fun i =>
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by exact_mod_cast hD i))
      simp [fromBlocks_multiply, h1]
    exact ((isUnit_iff_isUnit_det _).1 h).ne_zero
  gramInt := altDiagonal fun i => (D i : ℤ)
  gram_eq := by
    have h1 : ∀ i, Real.sqrt (D i) * Real.sqrt (D i) = D i := fun i =>
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [Lattice.gram, altDiagonal, J, fromBlocks_transpose, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_map]
    congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [hij, h1]

end General

section Divisors

variable {n : ℕ} (C : Code (Fin n))

theorem Code.exists_divisors : ∃ D : Fin n → ℕ, (∀ i, 0 < D i) ∧ (∀ i j, i ≤ j → D j ∣ D i) ∧
    ∃ U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ, IsUnit U.det ∧
      U * C.gramInt * Uᵀ = altDiagonal fun i => (D i : ℤ) := by
  have hdet : C.gramInt.det ≠ 0 := by
    intro h
    have := C.natAbs_det_gramInt
    rw [h, Int.natAbs_zero, Nat.cast_zero] at this
    exact pow_ne_zero 2 C.det_ne_zero this.symm
  obtain ⟨U, D, hU, h0, hc, h⟩ :=
    exists_mul_mul_transpose_eq_altDiagonal C.gramInt C.gramInt_transpose hdet
  exact ⟨D, h0, hc, U, hU, h⟩

/-- The elementary divisors `D 0, D 1, …` of the Gram matrix of a code, each a multiple of the
next one. -/
noncomputable def Code.divisors : Fin n → ℕ := C.exists_divisors.choose

theorem Code.divisors_pos (i : Fin n) : 0 < C.divisors i := C.exists_divisors.choose_spec.1 i

theorem Code.divisors_dvd {i j : Fin n} (h : i ≤ j) : C.divisors j ∣ C.divisors i :=
  C.exists_divisors.choose_spec.2.1 i j h

/-- **Normal form** (arXiv:2109.14645v3, eq. (50) and Corollary 1): every code is symplectically
equivalent to the product of the square codes with `D j` levels on the modes `j`. -/
theorem Code.sympEquiv_boxCode :
    SympEquiv C.carrier (boxCode C.divisors C.divisors_pos).carrier :=
  Code.sympEquiv_iff.2 C.exists_divisors.choose_spec.2.2

theorem Code.divisors_eq_of_sympEquiv {D : Fin n → ℕ} (hD : ∀ i, 0 < D i)
    (hc : ∀ i j, i ≤ j → D j ∣ D i) (h : SympEquiv C.carrier (boxCode D hD).carrier) :
    C.divisors = D := by
  obtain ⟨U, hU, h1⟩ := Code.sympEquiv_iff.1 h
  obtain ⟨V, hV, h2⟩ := C.exists_divisors.choose_spec.2.2
  have hVi : IsUnit V⁻¹.det := isUnit_nonsing_inv_det V hV
  refine altDiagonal_unique C.divisors_pos hD (fun i j => C.divisors_dvd) hc
    (U := U * V⁻¹) (by rw [det_mul]; exact hU.mul hVi) ?_
  change U * C.gramInt * Uᵀ = altDiagonal fun i => (D i : ℤ) at h1
  change V * C.gramInt * Vᵀ = altDiagonal fun i => (C.divisors i : ℤ) at h2
  rw [← h1, ← h2, transpose_mul]
  calc U * V⁻¹ * (V * C.gramInt * Vᵀ) * (V⁻¹ᵀ * Uᵀ)
      = U * (V⁻¹ * V) * C.gramInt * (V⁻¹ * V)ᵀ * Uᵀ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [nonsing_inv_mul V hV]; simp

theorem divisors_boxCode {D : Fin n → ℕ} (hD : ∀ i, 0 < D i) (hc : ∀ i j, i ≤ j → D j ∣ D i) :
    (boxCode D hD).divisors = D :=
  (boxCode D hD).divisors_eq_of_sympEquiv hD hc
    (Code.sympEquiv_iff.2 ⟨1, by simp, by simp⟩)

variable {C} {C' : Code (Fin n)}

/-- **Classification of GKP codes up to symplectic equivalence**: two codes are equivalent if and
only if their elementary divisors agree. The source (arXiv:2109.14645v3, §4) states this for its
standard form, which is not unique (`GKP.exists_unimodular_standardForm`). -/
theorem Code.sympEquiv_iff_divisors_eq :
    SympEquiv C.carrier C'.carrier ↔ C.divisors = C'.divisors := by
  obtain ⟨V, hV, h2⟩ := C.exists_divisors.choose_spec.2.2
  obtain ⟨V', hV', h2'⟩ := C'.exists_divisors.choose_spec.2.2
  change V * C.gramInt * Vᵀ = altDiagonal fun i => (C.divisors i : ℤ) at h2
  change V' * C'.gramInt * V'ᵀ = altDiagonal fun i => (C'.divisors i : ℤ) at h2'
  constructor
  · intro h
    refine C.divisors_eq_of_sympEquiv C'.divisors_pos (fun i j => C'.divisors_dvd) ?_
    obtain ⟨U, hU, h1⟩ := Code.sympEquiv_iff.1 h
    refine Code.sympEquiv_iff.2 ⟨V' * U, by rw [det_mul]; exact hV'.mul hU, ?_⟩
    change _ = altDiagonal fun i => (C'.divisors i : ℤ)
    rw [← h2', ← h1, transpose_mul]
    simp only [Matrix.mul_assoc]
  · intro h
    refine Code.sympEquiv_iff.2 ⟨V'⁻¹ * V, by
      rw [det_mul]; exact (isUnit_nonsing_inv_det V' hV').mul hV, ?_⟩
    calc V'⁻¹ * V * C.gramInt * (V'⁻¹ * V)ᵀ
        = V'⁻¹ * (V * C.gramInt * Vᵀ) * V'⁻¹ᵀ := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (V'⁻¹ * V') * C'.gramInt * (V'⁻¹ * V')ᵀ := by
          rw [h2, h, ← h2', transpose_mul]; simp only [Matrix.mul_assoc]
      _ = C'.gramInt := by rw [nonsing_inv_mul V' hV']; simp

/-- The product of the elementary divisors is the number of levels
(arXiv:2109.14645v3, eq. (56)). -/
theorem Code.prod_divisors (C : Code (Fin n)) : ∏ i, C.divisors i = C.numLevels := by
  obtain ⟨V, hV, h2⟩ := C.exists_divisors.choose_spec.2.2
  change V * C.gramInt * Vᵀ = altDiagonal fun i => (C.divisors i : ℤ) at h2
  have h3 := congrArg (fun A => (det A).natAbs) h2
  have hV1 : V.det.natAbs = 1 := Int.isUnit_iff_natAbs_eq.1 hV
  have hbox : ((altDiagonal fun i => (C.divisors i : ℤ)).det.natAbs : ℝ) =
      ((∏ i, C.divisors i : ℕ) : ℝ) ^ 2 := by
    have hf : (altDiagonal fun i => (C.divisors i : ℤ)) =
        fromBlocks (diagonal fun i => (C.divisors i : ℤ)) 0 0
          (diagonal fun i => (C.divisors i : ℤ)) * -J (Fin n) ℤ := by
      rw [altDiagonal, J, fromBlocks_neg, fromBlocks_multiply]
      simp
    have hJ : (-J (Fin n) ℤ).det.natAbs = 1 := by
      refine Int.isUnit_iff_natAbs_eq.1 ((isUnit_iff_isUnit_det _).1 ?_)
      exact IsUnit.of_mul_eq_one (J (Fin n) ℤ) (by rw [Matrix.neg_mul, J_squared, neg_neg])
    rw [hf, det_mul, Int.natAbs_mul, hJ, mul_one, det_fromBlocks_zero₂₁, det_diagonal,
      Int.natAbs_mul]
    simp only [← Nat.cast_prod, Int.natAbs_natCast]
    rw [Nat.cast_mul, sq]
  simp only [det_mul, det_transpose, Int.natAbs_mul, hV1, one_mul, mul_one] at h3
  have h4 : ((C.numLevels : ℕ) : ℝ) ^ 2 = ((∏ i, C.divisors i : ℕ) : ℝ) ^ 2 := by
    rw [C.numLevels_eq_abs_det, sq_abs, ← C.natAbs_det_gramInt, h3, hbox]
  exact_mod_cast ((pow_left_inj₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 h4).symm

/-- A symplectically self-dual lattice (one level) has standard form `J₂ ⊗ 1`
(arXiv:quant-ph/0008040v3, §VI). -/
theorem Code.divisors_of_numLevels_eq_one (h : C.numLevels = 1) : C.divisors = fun _ => 1 := by
  funext i
  exact Nat.dvd_one.1 ((Finset.dvd_prod_of_mem C.divisors (Finset.mem_univ i)).trans
    (C.prod_divisors.trans h).dvd)

/-- Any two symplectically self-dual lattices are related by a symplectic matrix
(arXiv:quant-ph/0008040v3, §XII). -/
theorem Code.sympEquiv_of_numLevels_eq_one (h : C.numLevels = 1) (h' : C'.numLevels = 1) :
    SympEquiv C.carrier C'.carrier := by
  rw [Code.sympEquiv_iff_divisors_eq, C.divisors_of_numLevels_eq_one h,
    C'.divisors_of_numLevels_eq_one h']

/-- **Codes with a prime number of levels** (arXiv:2109.14645v3, Corollary 2): the elementary
divisors are `p, 1, …, 1`, so the code is equivalent to the square code with `p` levels on the
first mode and one level on the other modes. -/
theorem Code.divisors_of_prime {n : ℕ} (C : Code (Fin (n + 1))) (hp : C.numLevels.Prime) :
    C.divisors = Fin.cons C.numLevels fun _ => 1 := by
  have h := C.prod_divisors
  rw [Fin.prod_univ_succ] at h
  have h0 : C.divisors 0 ≠ 1 := by
    intro h0
    have h1 : ∀ i, C.divisors i = 1 := fun i =>
      Nat.dvd_one.1 ((C.divisors_dvd (Fin.zero_le i)).trans h0.dvd)
    simp only [h1, Finset.prod_const_one, mul_one] at h
    exact hp.one_lt.ne h
  have h1 : C.divisors 0 = C.numLevels :=
    (hp.eq_one_or_self_of_dvd _ (h ▸ Dvd.intro _ rfl)).resolve_left h0
  rw [h1] at h
  have h2 : ∏ i : Fin n, C.divisors i.succ = 1 :=
    Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (mul_one _).symm)
  funext i
  refine Fin.cases h1 (fun j => ?_) i
  exact Nat.dvd_one.1 ((Finset.dvd_prod_of_mem (fun i : Fin n => C.divisors i.succ)
    (Finset.mem_univ j)).trans h2.dvd)

end Divisors

/-! ### Bounds -/

section Bounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hadamard's inequality for the basis of a code: the number of levels is at most the product of
the lengths of the basis vectors. -/
theorem Code.numLevels_le_prod (C : Code ι) : (C.numLevels : ℝ) ≤ ∏ i, pnorm (C.gen i) := by
  let e := Fintype.equivFin (ι ⊕ ι)
  have h := HadamardPSD.det_gram_le (C.genᵀ.submatrix e.symm e.symm)
  have h1 : (C.genᵀ.submatrix e.symm e.symm)ᵀ * C.genᵀ.submatrix e.symm e.symm =
      (C.gen * C.genᵀ).submatrix e.symm e.symm := by
    rw [transpose_submatrix, transpose_transpose, submatrix_mul_equiv]
  rw [h1, det_submatrix_equiv_self, det_mul, det_transpose, ← sq] at h
  have h2 : ∏ j, ∑ i, (C.genᵀ.submatrix e.symm e.symm) i j ^ 2 = ∏ i, pnorm (C.gen i) ^ 2 := by
    rw [← e.symm.prod_comp fun i => pnorm (C.gen i) ^ 2]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pnorm_sq, ← e.symm.sum_comp]
    rfl
  rw [h2, Finset.prod_pow, ← sq_abs, ← C.numLevels_eq_abs_det] at h
  exact le_of_sq_le_sq h (Finset.prod_nonneg fun i _ => pnorm_nonneg _)

/-- **Bound on the number of encoded qubits** (arXiv:2109.14645v3, Theorem 1): if the stabilizer
generators have length at most `r`, the code has `log₂ d ≤ 2n log₂ r` qubits. -/
theorem Code.logb_numLevels_le (C : Code ι) {r : ℝ} (hr : ∀ i, pnorm (C.gen i) ≤ r) :
    Real.logb 2 C.numLevels ≤ 2 * Fintype.card ι * Real.logb 2 r := by
  have h0 : (0 : ℝ) < C.numLevels := by exact_mod_cast C.one_le_numLevels
  have h1 : (C.numLevels : ℝ) ≤ r ^ (2 * Fintype.card ι) := by
    refine C.numLevels_le_prod.trans ((Finset.prod_le_prod₀ (fun i _ => pnorm_nonneg _)
      fun i _ => hr i).trans_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_sum, two_mul]
  refine (Real.logb_le_logb_of_le one_lt_two h0 h1).trans_eq ?_
  rw [Real.logb_pow]
  push_cast
  ring

/-- The shift by `1/√(D j)` is a logical operator of the product of square codes, nontrivial if
`D j ≥ 2`. -/
theorem boxCode_single_mem {D : ι → ℕ} (hD : ∀ i, 0 < D i) {j : ι} (hj : 2 ≤ D j) :
    (Pi.single (Sum.inl j) (1 / Real.sqrt (D j)) : Symp ι ℝ) ∈
        symplecticDual (boxCode D hD).carrier ∧
      (Pi.single (Sum.inl j) (1 / Real.sqrt (D j)) : Symp ι ℝ) ∉ (boxCode D hD).carrier := by
  have hs : ∀ i, Real.sqrt (D i) ≠ 0 := fun i => Real.sqrt_ne_zero'.2 (by exact_mod_cast hD i)
  have hl : ∀ i, (boxCode D hD).gen (Sum.inl i) = Pi.single (Sum.inr i) (Real.sqrt (D i)) := by
    intro i
    funext k
    rcases k with k | k
    · simp [boxCode]
    · by_cases h : i = k
      · subst h; simp [boxCode]
      · simp [boxCode, h, Ne.symm h]
  have hr : ∀ i, (boxCode D hD).gen (Sum.inr i) = Pi.single (Sum.inl i) (Real.sqrt (D i)) := by
    intro i
    funext k
    rcases k with k | k
    · by_cases h : i = k
      · subst h; simp [boxCode]
      · simp [boxCode, h, Ne.symm h]
    · simp [boxCode]
  constructor
  · rw [Code.carrier, Lattice.mem_symplecticDual_carrier]
    rintro (i | i)
    · refine ⟨if i = j then 1 else 0, ?_⟩
      change Symp.form ((boxCode D hD).gen (Sum.inl i)) _ = _
      rw [hl, form_single_inr]
      by_cases h : i = j
      · subst h; simp [hs]
      · simp [h]
    · refine ⟨0, ?_⟩
      change Symp.form ((boxCode D hD).gen (Sum.inr i)) _ = _
      rw [hr, form_single_inl]
      simp
  · intro hmem
    -- the pairing with the other shift by `1/√(D j)` is `1/D j`
    have hdual : (Pi.single (Sum.inr j) (1 / Real.sqrt (D j)) : Symp ι ℝ) ∈
        symplecticDual (boxCode D hD).carrier := by
      rw [Code.carrier, Lattice.mem_symplecticDual_carrier]
      rintro (i | i)
      · refine ⟨0, ?_⟩
        change Symp.form ((boxCode D hD).gen (Sum.inl i)) _ = _
        rw [hl, form_single_inr]
        simp
      · refine ⟨if i = j then -1 else 0, ?_⟩
        change Symp.form ((boxCode D hD).gen (Sum.inr i)) _ = _
        rw [hr, form_single_inl]
        by_cases h : i = j
        · subst h; simp [hs]
        · simp [h]
    obtain ⟨k, hk⟩ := hdual _ hmem
    rw [form_single_inl, Pi.single_eq_same, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)] at hk
    have h2 : (D j : ℝ) * k = -1 := by
      rw [← hk]
      have : (D j : ℝ) ≠ 0 := by exact_mod_cast (hD j).ne'
      field_simp
    have h3 : (D j : ℤ) * k = -1 := by exact_mod_cast h2
    have h4 : (D j : ℤ) ∣ 1 := ⟨-k, by linarith⟩
    have := Int.le_of_dvd one_pos h4
    omega

/-- **Squeezing bound on the distance** (arXiv:2109.14645v3, Theorem 4): if the symplectic matrix
`S` takes the product of the square codes with `D j` levels to the lattice of the code, and
stretches lengths by at most the factor `K`, then `Δ ≤ K/√(D j)` for every `j` with `D j ≥ 2`. The
source takes the largest `D j`, and for `K` the largest singular value of `S`. -/
theorem le_div_sqrt_of_distGE {L : Submodule ℤ (Symp ι ℝ)} {δ : ℝ} (hδ : DistGE L δ)
    {D : ι → ℕ} (hD : ∀ i, 0 < D i) {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hS : S ∈ symplecticGroup ι ℝ) (hL : ∀ y, y ∈ (boxCode D hD).carrier ↔ S *ᵥ y ∈ L) {K : ℝ}
    (hK : ∀ y : Symp ι ℝ, pnorm (S *ᵥ y) ≤ K * pnorm y) {j : ι} (hj : 2 ≤ D j) :
    δ ≤ K / Real.sqrt (D j) := by
  obtain ⟨h1, h2⟩ := boxCode_single_mem hD hj
  refine (hδ _ ((mem_symplecticDual_iff_of_symp hS hL _).1 h1) fun h => h2 ((hL _).2 h)).trans
    ((hK _).trans_eq ?_)
  have h3 : pnorm (Pi.single (Sum.inl j) (1 / Real.sqrt (D j)) : Symp ι ℝ) =
      1 / Real.sqrt (D j) := by
    have h0 : 0 ≤ 1 / Real.sqrt (D j) := by positivity
    refine (pow_left_inj₀ (pnorm_nonneg _) h0 two_ne_zero).1 ?_
    rw [pnorm_sq, Finset.sum_eq_single (Sum.inl j)] <;> simp +contextual
  rw [h3, mul_one_div]

end Bounds

end GKP

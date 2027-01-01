/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle
import FTQCLean.Stabilizer.GroupAlgebra.PermLift
import FTQCLean.Stabilizer.ProductCodes.BalancedProduct.Lifted
import FTQCLean.Codes.Quantum.CSSReindex

/-!
# Relations between group-algebra codes recorded in the Error Correction Zoo

A two-block code over an additive abelian group `G`, with circulant blocks `a(g - h)` and
`b(g - h)`, is the two-block group-algebra code over the multiplicative copy of `G`, with the
second symbol reflected; a two-block group-algebra code over a finite group is the lifted product
of two `1 × 1` matrices over the group algebra, and hence, by
`BalancedLifted.balancedProductCSS_eq_groupLiftedProduct`, the balanced product of the two
one-cell complexes. The toric code of linear size `L` is the bivariate bicycle code over
`ℤ_L × ℤ_L` with polynomials `1 + x⁻¹` and `1 + y`, on the same qubits.

Zoo entries related here (ids of <https://errorcorrectionzoo.org/c/ID>): `abelian_2bga`, `2bga`,
`lifted_product`, `balanced_product`, `qcga`, `toric`.

## Main statements

* `CodeRelations.abelianTwoBlock_eq_reindex_twoBlockGroupAlgebra`: an abelian two-block code is a
  two-block group-algebra code.
* `CodeRelations.groupLiftedProduct_unit_eq_reindex_twoBlockGroupAlgebra`: the lifted product of
  two `1 × 1` matrices is a two-block group-algebra code.
* `CodeRelations.balancedProductCSS_unit_eq_reindex_twoBlockGroupAlgebra`: the same code as a
  balanced product.
* `CodeRelations.toricCode_eq_bivariateBicycle`: the toric code is a bivariate bicycle code.
* `CodeRelations.toricCode_eq_reindex_groupLiftedProduct`: the toric code is a lifted product.
-/

open Matrix

namespace CodeRelations

/-- Relabelling along `e.symm` and then along `e` gives back the code. -/
theorem reindex_reindex_symm {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (C : CSSCode κ) :
    (C.reindex e.symm).reindex e = C := by
  apply CSSCode.ext <;> ext y
  · rw [CSSCode.mem_reindex_C_X, CSSCode.mem_reindex_C_X, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id]
  · rw [CSSCode.mem_reindex_C_Z, CSSCode.mem_reindex_C_Z, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id]

section GroupAlgebra

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- An abelian two-block code `[A | B]`, `A g h = a (g - h)`, `B g h = b (g - h)`, is the
two-block group-algebra code over `Multiplicative G` with symbols `a` and `g ↦ b (-g)`, relabelled
along `Multiplicative.toAdd` on both blocks.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/abelian_2bga> ⊂
<https://errorcorrectionzoo.org/c/2bga> -/
theorem abelianTwoBlock_eq_reindex_twoBlockGroupAlgebra (a b : G → F2) :
    CSSCode.abelianTwoBlock a b =
      (CSSCode.twoBlockGroupAlgebra (a ∘ Multiplicative.toAdd)
        (fun x => b (-(Multiplicative.toAdd x)))).reindex
        (Equiv.sumCongr Multiplicative.toAdd Multiplicative.toAdd) := by
  set a' : Multiplicative G → F2 := a ∘ Multiplicative.toAdd
  set b' : Multiplicative G → F2 := fun x => b (-(Multiplicative.toAdd x))
  set e : G ⊕ G ≃ Multiplicative G ⊕ Multiplicative G :=
    (Equiv.sumCongr Multiplicative.toAdd Multiplicative.toAdd).symm
  have hX : twoBlockMatrixHX (circMatrix a) (circMatrix b) =
      (twoBlockMatrixHX (leftRegMatrix a') (rightRegMatrix b')).submatrix
        Multiplicative.ofAdd e := by
    ext g (h | h)
    · exact circMatrix_eq_leftRegMatrix_multiplicative a (Multiplicative.ofAdd g)
        (Multiplicative.ofAdd h)
    · exact circMatrix_eq_rightRegMatrix_multiplicative b (Multiplicative.ofAdd g)
        (Multiplicative.ofAdd h)
  have hZ : twoBlockMatrixHZ (circMatrix a) (circMatrix b) =
      (twoBlockMatrixHZ (leftRegMatrix a') (rightRegMatrix b')).submatrix
        Multiplicative.ofAdd e := by
    ext g (h | h)
    · exact circMatrix_eq_rightRegMatrix_multiplicative b (Multiplicative.ofAdd h)
        (Multiplicative.ofAdd g)
    · exact circMatrix_eq_leftRegMatrix_multiplicative a (Multiplicative.ofAdd h)
        (Multiplicative.ofAdd g)
  have key := CSSCode.ofCheck_submatrix _ _
    (twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose (leftRegMatrix_mul_rightRegMatrix a' b'))
    Multiplicative.ofAdd Multiplicative.ofAdd e
    (by rw [← hX, ← hZ]
        exact twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose (circMatrix_mul_comm a b))
  apply CSSCode.ext
  · exact (congrArg LinearCode.ofGenerator hX).trans (congrArg CSSCode.C_X key)
  · exact (congrArg LinearCode.ofGenerator hZ).trans (congrArg CSSCode.C_Z key)

end GroupAlgebra

/-- The identification of `Unit × Unit × G` with `G`. -/
def unitUnitProdEquiv (G : Type*) : Unit × Unit × G ≃ G :=
  (Equiv.punitProd _).trans (Equiv.punitProd G)

@[simp] theorem unitUnitProdEquiv_apply {G : Type*} (p : Unit × Unit × G) :
    unitUnitProdEquiv G p = p.2.2 :=
  rfl

@[simp] theorem unitUnitProdEquiv_symm_apply {G : Type*} (g : G) :
    (unitUnitProdEquiv G).symm g = ((), (), g) :=
  rfl

section LiftedProduct

variable {G : Type*} [Group G] [Fintype G]

/-- The lifted product of the `1 × 1` matrices `(a)` and `(b)` over the group algebra `𝔽₂[G]`
is the two-block group-algebra code of `a` and `b`, after dropping the trivial `Unit`
coordinates.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/2bga> ⊂
<https://errorcorrectionzoo.org/c/lifted_product> -/
theorem groupLiftedProduct_unit_eq_reindex_twoBlockGroupAlgebra (a b : G → F2) :
    CSSCode.groupLiftedProduct (fun (_ : Unit) (_ : Unit) => a) (fun (_ : Unit) (_ : Unit) => b) =
      (CSSCode.twoBlockGroupAlgebra a b).reindex
        (Equiv.sumCongr (unitUnitProdEquiv G) (unitUnitProdEquiv G)).symm := by
  set e : Unit × Unit × G ≃ G := unitUnitProdEquiv G
  have hX : lpHX (fun (_ : Unit) (_ : Unit) => leftRegMatrix a)
      (fun (_ : Unit) (_ : Unit) => rightRegMatrix b) =
      (twoBlockMatrixHX (leftRegMatrix a) (rightRegMatrix b)).submatrix e
        (Equiv.sumCongr e e) := by
    ext r (p | p) <;> simp [lpHX, e]
  have hZ : lpHZ (fun (_ : Unit) (_ : Unit) => leftRegMatrix a)
      (fun (_ : Unit) (_ : Unit) => rightRegMatrix b) =
      (twoBlockMatrixHZ (leftRegMatrix a) (rightRegMatrix b)).submatrix e
        (Equiv.sumCongr e e) := by
    ext r (p | p) <;> simp [lpHZ, e]
  have key := CSSCode.ofCheck_submatrix _ _
    (twoBlockMatrixHX_mul_twoBlockMatrixHZ_transpose (leftRegMatrix_mul_rightRegMatrix a b))
    e e (Equiv.sumCongr e e)
    (by rw [← hX, ← hZ]
        exact lpHX_mul_lpHZ_transpose _ _
          (fun _ _ _ _ => leftRegMatrix_mul_rightRegMatrix a b))
  apply CSSCode.ext
  · exact (congrArg LinearCode.ofGenerator hX).trans (congrArg CSSCode.C_X key)
  · exact (congrArg LinearCode.ofGenerator hZ).trans (congrArg CSSCode.C_Z key)

end LiftedProduct

/-- The balanced product over a finite group `G` of the one-cell complexes of `(a)` and `(b)`
(with `G` acting freely by right and left translation) is the two-block group-algebra code of `a`
and `b`, up to relabelling the qubits.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/2bga> ~
<https://errorcorrectionzoo.org/c/balanced_product> -/
theorem balancedProductCSS_unit_eq_reindex_twoBlockGroupAlgebra {G : Type} [Group G]
    [Fintype G] [DecidableEq G] (a b : G → F2) :
    (BalancedLifted.actA (fun (_ : Unit) (_ : Unit) => a)).balancedProductCSS
        (BalancedLifted.actB (fun (_ : Unit) (_ : Unit) => b)) 0 =
      ((CSSCode.twoBlockGroupAlgebra a b).reindex
        (Equiv.sumCongr (unitUnitProdEquiv G) (unitUnitProdEquiv G)).symm).reindex
        (BalancedLifted.E₁ (fun (_ : Unit) (_ : Unit) => a)
          (fun (_ : Unit) (_ : Unit) => b)).symm := by
  rw [BalancedLifted.balancedProductCSS_eq_groupLiftedProduct,
    groupLiftedProduct_unit_eq_reindex_twoBlockGroupAlgebra]

section Toric

private theorem ringRepCheck_apply_zmod (n : ℕ) (h : 2 ≤ n + 2) (i j : ZMod (n + 2)) :
    ringRepCheck (n + 2) h i j = if j = i ∨ j = i + 1 then 1 else 0 := by
  have : Fact (1 < n + 2) := ⟨by omega⟩
  have hc : (⟨(ZMod.val i + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)) =
      (show Fin (n + 2) from (i + 1 : ZMod (n + 2))) := by
    apply Fin.ext
    change _ = ZMod.val (i + 1)
    rw [ZMod.val_add, ZMod.val_one]
  change (if (show Fin (n + 2) from j) = (show Fin (n + 2) from i) ∨ (show Fin (n + 2) from j) =
      (⟨(ZMod.val i + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2))
    then (1 : F2) else 0) = _
  rw [hc]
  rfl

variable {R : Type*} [CommRing R] [DecidableEq R]

private theorem mem_toricA (x x' y y' : R) :
    ((x, y) - (x', y') ∈ ({(0, 0), (-1, 0)} : Finset (R × R))) ↔
      y' = y ∧ (x' = x ∨ x' = x + 1) := by
  have e : x - x' = -1 ↔ x' = x + 1 := ⟨fun h => by linear_combination -h,
    fun h => by linear_combination -h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    sub_eq_zero, e]
  tauto

private theorem mem_toricB (x x' y y' : R) :
    ((x, y) - (x', y') ∈ ({(0, 0), (0, 1)} : Finset (R × R))) ↔
      x = x' ∧ (y = y' ∨ y = y' + 1) := by
  have e : y - y' = 1 ↔ y = y' + 1 := ⟨fun h => by linear_combination h,
    fun h => by linear_combination h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    sub_eq_zero, e]
  tauto

/-- The toric code of linear size `L = n + 2` (the hypergraph product of two cyclic repetition
checks) is the bivariate bicycle code over `ℤ_L × ℤ_L` with polynomials `1 + x⁻¹` and `1 + y`,
on the same qubits (`Fin L` and `ZMod L` coincide).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/toric> ⊂
<https://errorcorrectionzoo.org/c/qcga> -/
theorem toricCode_eq_bivariateBicycle (n : ℕ) (h : 2 ≤ n + 2) :
    toricCode (n + 2) h = CSSCode.bivariateBicycle (n + 2) (n + 2) {(0, 0), (-1, 0)}
      {(0, 0), (0, 1)} := by
  have hX : hgpHX (ringRepCheck (n + 2) h) (ringRepCheck (n + 2) h) =
      twoBlockMatrixHX (circMatrix (bbPoly (n + 2) (n + 2) {(0, 0), (-1, 0)}))
        (circMatrix (bbPoly (n + 2) (n + 2) {(0, 0), (0, 1)})) := by
    funext (p : ZMod (n + 2) × ZMod (n + 2)) (q : (ZMod (n + 2) × ZMod (n + 2)) ⊕
      (ZMod (n + 2) × ZMod (n + 2)))
    obtain ⟨x, y⟩ := p
    rcases q with ⟨x', y'⟩ | ⟨x', y'⟩
    · refine (hgpHX_apply_inl (ringRepCheck (n + 2) h) (ringRepCheck (n + 2) h) x y x' y').trans
        ?_
      change _ =
        (if (x, y) - (x', y') ∈ ({(0, 0), (-1, 0)} : Finset (ZMod (n + 2) × ZMod (n + 2)))
          then 1 else 0)
      rw [ringRepCheck_apply_zmod]
      by_cases hm : (x, y) - (x', y') ∈ ({(0, 0), (-1, 0)}
        : Finset (ZMod (n + 2) × ZMod (n + 2)))
      · obtain ⟨h1, h2⟩ := (mem_toricA x x' y y').1 hm
        rw [ite_eq_left hm, ite_eq_left (by exact h1.symm), ite_eq_left h2]
      · rw [ite_eq_right hm]
        split_ifs with h1 h2
        · exact absurd ((mem_toricA x x' y y').2 ⟨h1.symm, h2⟩) hm
        · rfl
        · rfl
    · refine (hgpHX_apply_inr (ringRepCheck (n + 2) h) (ringRepCheck (n + 2) h) x y x' y').trans
        ?_
      change _ =
        (if (x, y) - (x', y') ∈ ({(0, 0), (0, 1)} : Finset (ZMod (n + 2) × ZMod (n + 2)))
          then 1 else 0)
      rw [ringRepCheck_apply_zmod]
      by_cases hm : (x, y) - (x', y') ∈ ({(0, 0), (0, 1)}
        : Finset (ZMod (n + 2) × ZMod (n + 2)))
      · obtain ⟨h1, h2⟩ := (mem_toricB x x' y y').1 hm
        rw [ite_eq_left hm, ite_eq_left (by exact h1), ite_eq_left h2]
      · rw [ite_eq_right hm]
        split_ifs with h1 h2
        · exact absurd ((mem_toricB x x' y y').2 ⟨h1, h2⟩) hm
        · rfl
        · rfl
  have hZ : hgpHZ (ringRepCheck (n + 2) h) (ringRepCheck (n + 2) h) =
      twoBlockMatrixHZ (circMatrix (bbPoly (n + 2) (n + 2) {(0, 0), (-1, 0)}))
        (circMatrix (bbPoly (n + 2) (n + 2) {(0, 0), (0, 1)})) := by
    funext (p : ZMod (n + 2) × ZMod (n + 2)) (q : (ZMod (n + 2) × ZMod (n + 2)) ⊕
      (ZMod (n + 2) × ZMod (n + 2)))
    obtain ⟨x, y⟩ := p
    rcases q with ⟨x', y'⟩ | ⟨x', y'⟩
    · refine (hgpHZ_apply_inl (ringRepCheck (n + 2) h) (ringRepCheck (n + 2) h) x y x' y').trans
        ?_
      change _ =
        (if (x', y') - (x, y) ∈ ({(0, 0), (0, 1)} : Finset (ZMod (n + 2) × ZMod (n + 2)))
          then 1 else 0)
      rw [ringRepCheck_apply_zmod]
      by_cases hm : (x', y') - (x, y) ∈ ({(0, 0), (0, 1)}
        : Finset (ZMod (n + 2) × ZMod (n + 2)))
      · obtain ⟨h1, h2⟩ := (mem_toricB x' x y' y).1 hm
        rw [ite_eq_left hm, ite_eq_left (by exact h1.symm), ite_eq_left h2]
      · rw [ite_eq_right hm]
        split_ifs with h1 h2
        · exact absurd ((mem_toricB x' x y' y).2 ⟨h1.symm, h2⟩) hm
        · rfl
        · rfl
    · refine (hgpHZ_apply_inr (ringRepCheck (n + 2) h) (ringRepCheck (n + 2) h) x y x' y').trans
        ?_
      change _ =
        (if (x', y') - (x, y) ∈ ({(0, 0), (-1, 0)} : Finset (ZMod (n + 2) × ZMod (n + 2)))
          then 1 else 0)
      rw [ringRepCheck_apply_zmod]
      by_cases hm : (x', y') - (x, y) ∈ ({(0, 0), (-1, 0)}
        : Finset (ZMod (n + 2) × ZMod (n + 2)))
      · obtain ⟨h1, h2⟩ := (mem_toricA x' x y' y).1 hm
        rw [ite_eq_left hm, ite_eq_left (by exact h1), ite_eq_left h2]
      · rw [ite_eq_right hm]
        split_ifs with h1 h2
        · exact absurd ((mem_toricA x' x y' y).2 ⟨h1, h2⟩) hm
        · rfl
        · rfl
  apply CSSCode.ext
  · exact congrArg LinearCode.ofGenerator hX
  · exact congrArg LinearCode.ofGenerator hZ

/-- The toric code of linear size `L = n + 2` is, up to relabelling the qubits, the lifted product
of the `1 × 1` matrices `(1 + x⁻¹)` and `(1 + y⁻¹)` over the group algebra of
`Multiplicative (ℤ_L × ℤ_L)`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/lifted_product> ~
<https://errorcorrectionzoo.org/c/toric> -/
theorem toricCode_eq_reindex_groupLiftedProduct (n : ℕ) (h : 2 ≤ n + 2) :
    toricCode (n + 2) h =
      ((CSSCode.groupLiftedProduct
        (fun (_ : Unit) (_ : Unit) =>
          bbPoly (n + 2) (n + 2) {(0, 0), (-1, 0)} ∘ Multiplicative.toAdd)
        (fun (_ : Unit) (_ : Unit) =>
          fun x => bbPoly (n + 2) (n + 2) {(0, 0), (0, 1)} (-(Multiplicative.toAdd x)))).reindex
        (Equiv.sumCongr (unitUnitProdEquiv _) (unitUnitProdEquiv _))).reindex
        (Equiv.sumCongr Multiplicative.toAdd Multiplicative.toAdd) := by
  rw [toricCode_eq_bivariateBicycle, CSSCode.bivariateBicycle,
    abelianTwoBlock_eq_reindex_twoBlockGroupAlgebra,
    groupLiftedProduct_unit_eq_reindex_twoBlockGroupAlgebra]
  rw [reindex_reindex_symm]

end Toric

end CodeRelations

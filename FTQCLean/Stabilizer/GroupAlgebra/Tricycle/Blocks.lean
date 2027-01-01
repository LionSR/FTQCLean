/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Basic

/-!
# Blocks, group-algebra coordinates and symmetries of tricycle codes

The three blocks of a vector on `Fin 3 × G`, the identification of `G → 𝔽₂` with `𝔽₂[G]`,
membership in the check spaces of `Tricycle.groupCode`, and the invariance of the distances
under permutations of the three symbols.
-/

open Finset Matrix Module

namespace Tricycle

section BlockBasic

variable {G : Type*}

/-- Extract sector `j : Fin 3` from a vector on `Fin 3 × G`. -/
def blk (x : Fin 3 × G → F2) (j : Fin 3) : G → F2 := fun g => x (j, g)

/-- Assemble three block vectors on `G` into a vector on `Fin 3 × G`. -/
def ofBlks (v₀ v₁ v₂ : G → F2) : Fin 3 × G → F2 := fun ⟨j, g⟩ =>
  match j with
  | ⟨0, _⟩ => v₀ g
  | ⟨1, _⟩ => v₁ g
  | ⟨2, _⟩ => v₂ g

@[simp] theorem blk_ofBlks_zero (v₀ v₁ v₂ : G → F2) : blk (ofBlks v₀ v₁ v₂) 0 = v₀ := rfl
@[simp] theorem blk_ofBlks_one (v₀ v₁ v₂ : G → F2) : blk (ofBlks v₀ v₁ v₂) 1 = v₁ := rfl
@[simp] theorem blk_ofBlks_two (v₀ v₁ v₂ : G → F2) : blk (ofBlks v₀ v₁ v₂) 2 = v₂ := rfl

theorem eq_ofBlks (x : Fin 3 × G → F2) : x = ofBlks (blk x 0) (blk x 1) (blk x 2) := by
  funext ⟨j, g⟩
  fin_cases j <;> rfl

end BlockBasic

section GroupBasic

variable {G : Type*} [AddCommGroup G]

/-- The antipode involution `rev v g = v (-g)` on `G → F2`. -/
def rev (v : G → F2) : G → F2 := fun g => v (-g)

@[simp] theorem rev_apply (v : G → F2) (g : G) : rev v g = v (-g) := rfl

@[simp] theorem rev_rev (v : G → F2) : rev (rev v) = v := by
  funext g; simp [rev]

@[simp] theorem rev_zero : rev (0 : G → F2) = 0 := rfl

theorem rev_add (u v : G → F2) : rev (u + v) = rev u + rev v := rfl

/-- The three antipode-reversed two-block `Z`-logical candidates induced by `x = (x₀, x₁, x₂)`:
* `zOfX x 0 = (0, rev x₂, rev x₁)`,
* `zOfX x 1 = (rev x₂, 0, rev x₀)`,
* `zOfX x 2 = (rev x₁, rev x₀, 0)`. -/
def zOfX (x : Fin 3 × G → F2) : Fin 3 → (Fin 3 × G → F2)
  | ⟨0, _⟩ => ofBlks 0 (rev (blk x 2)) (rev (blk x 1))
  | ⟨1, _⟩ => ofBlks (rev (blk x 2)) 0 (rev (blk x 0))
  | ⟨2, _⟩ => ofBlks (rev (blk x 1)) (rev (blk x 0)) 0

end GroupBasic

section FiniteMatrixHelpers

variable {G : Type*} [Fintype G]

/-- Linear equivalence identifying `G → F2` with the group algebra `AddMonoidAlgebra F2 G`. -/
noncomputable def toAlg : (G → F2) ≃ₗ[F2] AddMonoidAlgebra F2 G where
  toFun v := ∑ g : G, AddMonoidAlgebra.single g (v g)
  map_add' u v := by
    simp only [Pi.add_apply, AddMonoidAlgebra.single_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, RingHom.id_apply, ← AddMonoidAlgebra.smul_single, Finset.smul_sum]
  invFun r g := r.coeff g
  left_inv v := by
    classical
    funext g
    simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  right_inv r := by
    have h1 := AddMonoidAlgebra.sum_coeff_single r
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    exact h1

@[simp] theorem coeff_toAlg (v : G → F2) (g : G) : (toAlg v).coeff g = v g := by
  classical
  simp [toAlg, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp] theorem toAlg_symm_apply (r : AddMonoidAlgebra F2 G) (g : G) :
    toAlg.symm r g = r.coeff g :=
  rfl

/-- Total Hamming weight of a three-block vector is the sum of its three block weights. -/
theorem hammingNorm_eq_sum_blk (x : Fin 3 × G → F2) :
    hammingNorm x = hammingNorm (blk x 0) + hammingNorm (blk x 1) + hammingNorm (blk x 2) := by
  simp only [hammingNorm]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

/-- Componentwise expansion of `hZ *ᵥ x = 0`. -/
theorem hZ_mulVec_eq_zero_iff (A B C : Matrix G G F2) (x : Fin 3 × G → F2) :
    hZ A B C *ᵥ x = 0 ↔
      C *ᵥ blk x 0 + A *ᵥ blk x 2 = 0 ∧
      C *ᵥ blk x 1 + B *ᵥ blk x 2 = 0 ∧
      B *ᵥ blk x 0 + A *ᵥ blk x 1 = 0 := by
  have hrow : ∀ r : Fin 3, ∀ g : G, (hZ A B C *ᵥ x) (r, g) =
      match r with
      | ⟨0, _⟩ => (C *ᵥ blk x 0 + A *ᵥ blk x 2) g
      | ⟨1, _⟩ => (C *ᵥ blk x 1 + B *ᵥ blk x 2) g
      | ⟨2, _⟩ => (B *ᵥ blk x 0 + A *ᵥ blk x 1) g := by
    intro r g
    simp only [Matrix.mulVec, dotProduct, hZ, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Pi.add_apply, blk]
    fin_cases r <;> simp [zBlock]
  constructor
  · intro h
    refine ⟨funext fun g => ?_, funext fun g => ?_, funext fun g => ?_⟩
    · simpa [hrow 0 g] using congrFun h (0, g)
    · simpa [hrow 1 g] using congrFun h (1, g)
    · simpa [hrow 2 g] using congrFun h (2, g)
  · rintro ⟨h0, h1, h2⟩
    funext ⟨r, g⟩
    rw [hrow r g]
    fin_cases r
    · exact congrFun h0 g
    · exact congrFun h1 g
    · exact congrFun h2 g

/-- Componentwise expansion of `hX *ᵥ z = 0`. -/
theorem hX_mulVec_eq_zero_iff (A B C : Matrix G G F2) (z : Fin 3 × G → F2) :
    hX A B C *ᵥ z = 0 ↔ Aᵀ *ᵥ blk z 0 + Bᵀ *ᵥ blk z 1 + Cᵀ *ᵥ blk z 2 = 0 := by
  have hrow : ∀ g : G, (hX A B C *ᵥ z) g =
      (Aᵀ *ᵥ blk z 0 + Bᵀ *ᵥ blk z 1 + Cᵀ *ᵥ blk z 2) g := by
    intro g
    simp [Matrix.mulVec, dotProduct, hX, xBlock, Fintype.sum_prod_type, Fin.sum_univ_three, blk]
  constructor
  · intro h; funext g; rw [← hrow g]; exact congrFun h g
  · intro h; funext g; rw [hrow g]; exact congrFun h g

/-- Componentwise expansion of `hMeta *ᵥ s = 0`. -/
theorem hMeta_mulVec_eq_zero_iff (A B C : Matrix G G F2) (s : Fin 3 × G → F2) :
    hMeta A B C *ᵥ s = 0 ↔ B *ᵥ blk s 0 + A *ᵥ blk s 1 + C *ᵥ blk s 2 = 0 := by
  have hrow : ∀ g : G, (hMeta A B C *ᵥ s) g =
      (B *ᵥ blk s 0 + A *ᵥ blk s 1 + C *ᵥ blk s 2) g := by
    intro g
    simp [Matrix.mulVec, dotProduct, hMeta, metaBlock, Fintype.sum_prod_type, Fin.sum_univ_three,
      blk]
  constructor
  · intro h; funext g; rw [← hrow g]; exact congrFun h g
  · intro h; funext g; rw [hrow g]; exact congrFun h g

/-- Componentwise characterization of `x ∈ LinearCode.ofGenerator (hX A B C)`. -/
theorem mem_ofGenerator_hX_iff (A B C : Matrix G G F2) (x : Fin 3 × G → F2) :
    x ∈ LinearCode.ofGenerator (hX A B C) ↔
      ∃ u : G → F2, blk x 0 = A *ᵥ u ∧ blk x 1 = B *ᵥ u ∧ blk x 2 = C *ᵥ u := by
  rw [LinearCode.mem_ofGenerator]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_, ?_, ?_⟩
    · funext g
      have hg := congrFun hu (0, g)
      simpa [blk, Matrix.vecMul, Matrix.mulVec, dotProduct, hX, xBlock, mul_comm] using hg.symm
    · funext g
      have hg := congrFun hu (1, g)
      simpa [blk, Matrix.vecMul, Matrix.mulVec, dotProduct, hX, xBlock, mul_comm] using hg.symm
    · funext g
      have hg := congrFun hu (2, g)
      simpa [blk, Matrix.vecMul, Matrix.mulVec, dotProduct, hX, xBlock, mul_comm] using hg.symm
  · rintro ⟨u, h0, h1, h2⟩
    refine ⟨u, funext fun ⟨j, g⟩ => ?_⟩
    fin_cases j
    · simpa [blk, Matrix.vecMul, Matrix.mulVec, dotProduct, hX, xBlock, mul_comm] using
        (congrFun h0 g).symm
    · simpa [blk, Matrix.vecMul, Matrix.mulVec, dotProduct, hX, xBlock, mul_comm] using
        (congrFun h1 g).symm
    · simpa [blk, Matrix.vecMul, Matrix.mulVec, dotProduct, hX, xBlock, mul_comm] using
        (congrFun h2 g).symm

/-- Componentwise characterization of `z ∈ LinearCode.ofGenerator (hZ A B C)`. -/
theorem mem_ofGenerator_hZ_iff (A B C : Matrix G G F2) (z : Fin 3 × G → F2) :
    z ∈ LinearCode.ofGenerator (hZ A B C) ↔
      ∃ u v w : G → F2,
        blk z 0 = Cᵀ *ᵥ u + Bᵀ *ᵥ w ∧
        blk z 1 = Cᵀ *ᵥ v + Aᵀ *ᵥ w ∧
        blk z 2 = Aᵀ *ᵥ u + Bᵀ *ᵥ v := by
  rw [LinearCode.mem_ofGenerator]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨blk y 0, blk y 1, blk y 2, ?_, ?_, ?_⟩
    · funext g
      have hg := congrFun hy (0, g)
      simp only [Matrix.vecMul, dotProduct, hZ, Matrix.of_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, zBlock] at hg
      simpa [blk, Matrix.mulVec, dotProduct, mul_comm] using hg.symm
    · funext g
      have hg := congrFun hy (1, g)
      simp only [Matrix.vecMul, dotProduct, hZ, Matrix.of_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, zBlock] at hg
      simpa [blk, Matrix.mulVec, dotProduct, mul_comm] using hg.symm
    · funext g
      have hg := congrFun hy (2, g)
      simp only [Matrix.vecMul, dotProduct, hZ, Matrix.of_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, zBlock] at hg
      simpa [blk, Matrix.mulVec, dotProduct, mul_comm] using hg.symm
  · rintro ⟨u, v, w, h0, h1, h2⟩
    refine ⟨ofBlks u v w, funext fun ⟨j, g⟩ => ?_⟩
    simp only [Matrix.vecMul, dotProduct, hZ, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three]
    fin_cases j
    · simpa [zBlock, ofBlks, blk, Matrix.mulVec, dotProduct, mul_comm] using (congrFun h0 g).symm
    · simpa [zBlock, ofBlks, blk, Matrix.mulVec, dotProduct, mul_comm] using (congrFun h1 g).symm
    · simpa [zBlock, ofBlks, blk, Matrix.mulVec, dotProduct, mul_comm] using (congrFun h2 g).symm

end FiniteMatrixHelpers

section GroupDictionary

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Group-circulant matrix-vector multiplication corresponds to multiplication in `𝔽₂[G]`. -/
theorem toAlg_circMatrix_mulVec (a v : G → F2) :
    toAlg (circMatrix a *ᵥ v) = toAlg a * toAlg v := by
  classical
  ext g
  rw [coeff_toAlg]
  change (∑ h : G, a (g - h) * v h) =
    ((∑ x : G, AddMonoidAlgebra.single x (a x)) *
      (∑ y : G, AddMonoidAlgebra.single y (v y))).coeff g
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  have hpush : (∑ x : G, ∑ y : G, AddMonoidAlgebra.single (x + y) (a x * v y)).coeff g =
      ∑ x : G, ∑ y : G, if x + y = g then a x * v y else 0 := by
    simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hpush, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hcond : ∀ x : G, (x + h = g) ↔ (x = g - h) := fun x => eq_sub_iff_add_eq.symm
  simp_rw [hcond]
  simp

/-- The antipode preserves Hamming weight. -/
theorem hammingNorm_rev (v : G → F2) : hammingNorm (rev v) = hammingNorm v :=
  hammingNorm_comp_equiv (Equiv.neg G) v

/-- Transpose of a circulant matrix intertwines with the antipode:
`(circMatrix a)ᵀ *ᵥ rev v = rev (circMatrix a *ᵥ v)`. -/
theorem circMatrix_transpose_mulVec_rev (a v : G → F2) :
    (circMatrix a)ᵀ *ᵥ rev v = rev (circMatrix a *ᵥ v) := by
  funext g
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, circMatrix_apply, rev_apply]
  rw [← Equiv.sum_comp (Equiv.neg G)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [sub_eq_add_neg, add_comm]

/-- Dual form of `circMatrix_transpose_mulVec_rev`:
`rev ((circMatrix a)ᵀ *ᵥ v) = circMatrix a *ᵥ rev v`. -/
theorem rev_circMatrix_transpose_mulVec (a v : G → F2) :
    rev ((circMatrix a)ᵀ *ᵥ v) = circMatrix a *ᵥ rev v := by
  have h := congrArg rev (circMatrix_transpose_mulVec_rev a (rev v))
  simpa using h

/-! ### Membership in the codes of a group-algebra triple -/

omit [AddCommGroup G] in
theorem hammingNorm_ofBlks (v₀ v₁ v₂ : G → F2) :
    hammingNorm (ofBlks v₀ v₁ v₂) = hammingNorm v₀ + hammingNorm v₁ + hammingNorm v₂ :=
  hammingNorm_eq_sum_blk _

section GroupCodeMem

variable [DecidableEq G] (a b c : G → F2)

theorem mem_C_X_dual_groupCode (z : Fin 3 × G → F2) :
    z ∈ (groupCode a b c).C_X.dual ↔ (circMatrix a)ᵀ *ᵥ blk z 0 +
      (circMatrix b)ᵀ *ᵥ blk z 1 + (circMatrix c)ᵀ *ᵥ blk z 2 = 0 := by
  rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
    hX_mulVec_eq_zero_iff]

theorem mem_C_Z_groupCode (z : Fin 3 × G → F2) :
    z ∈ (groupCode a b c).C_Z ↔ ∃ u v w : G → F2,
      blk z 0 = (circMatrix c)ᵀ *ᵥ u + (circMatrix b)ᵀ *ᵥ w ∧
      blk z 1 = (circMatrix c)ᵀ *ᵥ v + (circMatrix a)ᵀ *ᵥ w ∧
      blk z 2 = (circMatrix a)ᵀ *ᵥ u + (circMatrix b)ᵀ *ᵥ v := by
  rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff]

theorem mem_C_Z_dual_groupCode (x : Fin 3 × G → F2) :
    x ∈ (groupCode a b c).C_Z.dual ↔
      circMatrix c *ᵥ blk x 0 + circMatrix a *ᵥ blk x 2 = 0 ∧
      circMatrix c *ᵥ blk x 1 + circMatrix b *ᵥ blk x 2 = 0 ∧
      circMatrix b *ᵥ blk x 0 + circMatrix a *ᵥ blk x 1 = 0 := by
  rw [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
    hZ_mulVec_eq_zero_iff]

theorem mem_C_X_groupCode (x : Fin 3 × G → F2) :
    x ∈ (groupCode a b c).C_X ↔ ∃ u : G → F2,
      blk x 0 = circMatrix a *ᵥ u ∧ blk x 1 = circMatrix b *ᵥ u ∧
        blk x 2 = circMatrix c *ᵥ u := by
  rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]

/-- The antipode-reversed vector `(q₀, q₁, q₂)` is a `Z`-cocycle exactly when
`a q₀ + b q₁ + c q₂ = 0` in the group algebra. -/
theorem ofBlks_rev_mem_C_X_dual {q₀ q₁ q₂ : G → F2} :
    ofBlks (rev q₀) (rev q₁) (rev q₂) ∈ (groupCode a b c).C_X.dual ↔
      toAlg a * toAlg q₀ + toAlg b * toAlg q₁ + toAlg c * toAlg q₂ = 0 := by
  simp only [mem_C_X_dual_groupCode, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two,
    circMatrix_transpose_mulVec_rev, ← rev_add, ← toAlg_circMatrix_mulVec, ← map_add,
    LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h => by simpa using congrArg rev h, fun h => by rw [h, rev_zero]⟩

/-- The antipode-reversed vector `(q₀, q₁, q₂)` is a `Z`-coboundary exactly when it solves the
dual Koszul equations in the group algebra. -/
theorem ofBlks_rev_mem_C_Z {q₀ q₁ q₂ : G → F2} :
    ofBlks (rev q₀) (rev q₁) (rev q₂) ∈ (groupCode a b c).C_Z ↔
      ∃ u v w : AddMonoidAlgebra F2 G,
        toAlg q₀ = toAlg c * u + toAlg b * w ∧
        toAlg q₁ = toAlg c * v + toAlg a * w ∧
        toAlg q₂ = toAlg a * u + toAlg b * v := by
  have key : ∀ q f g u w : G → F2, rev q = (circMatrix f)ᵀ *ᵥ u + (circMatrix g)ᵀ *ᵥ w ↔
      toAlg q = toAlg f * toAlg (rev u) + toAlg g * toAlg (rev w) := fun q f g u w => by
    rw [← toAlg_circMatrix_mulVec, ← toAlg_circMatrix_mulVec, ← map_add,
      toAlg.injective.eq_iff, ← rev_circMatrix_transpose_mulVec,
      ← rev_circMatrix_transpose_mulVec, ← rev_add]
    exact ⟨fun h => by rw [← h, rev_rev], fun h => by rw [h, rev_rev]⟩
  simp only [mem_C_Z_groupCode, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, key]
  constructor
  · rintro ⟨u, v, w, h⟩
    exact ⟨_, _, _, h⟩
  · rintro ⟨u, v, w, h⟩
    refine ⟨rev (toAlg.symm u), rev (toAlg.symm v), rev (toAlg.symm w), ?_⟩
    simpa only [rev_rev, LinearEquiv.apply_symm_apply] using h

theorem ofBlks_mem_C_X_dual_zero {q : G → F2} (h : toAlg a * toAlg q = 0) :
    ofBlks (rev q) 0 0 ∈ (groupCode a b c).C_X.dual := by
  simpa using (ofBlks_rev_mem_C_X_dual a b c (q₀ := q) (q₁ := 0) (q₂ := 0)).2 (by simpa)

theorem ofBlks_mem_C_X_dual_one {q : G → F2} (h : toAlg b * toAlg q = 0) :
    ofBlks 0 (rev q) 0 ∈ (groupCode a b c).C_X.dual := by
  simpa using (ofBlks_rev_mem_C_X_dual a b c (q₀ := 0) (q₁ := q) (q₂ := 0)).2 (by simpa)

theorem ofBlks_mem_C_X_dual_two {q : G → F2} (h : toAlg c * toAlg q = 0) :
    ofBlks 0 0 (rev q) ∈ (groupCode a b c).C_X.dual := by
  simpa using (ofBlks_rev_mem_C_X_dual a b c (q₀ := 0) (q₁ := 0) (q₂ := q)).2 (by simpa)

end GroupCodeMem

/-! ### Permuting the three blocks -/

section Reindex

variable {m n : Type*} [Fintype m] [Fintype n] (C : CSSCode n) (D : CSSCode m) (e : m ≃ n)

/-- A relabelling of qubits that carries the `Z`-cocycles of `C` to those of `D`, and reflects
coboundaries, shows `d_Z(D) ≤ d_Z(C)`. -/
theorem zDistance_le_of_comp (hX : ∀ v ∈ C.C_X.dual, v ∘ e ∈ D.C_X.dual)
    (hZ : ∀ v, v ∘ e ∈ D.C_Z → v ∈ C.C_Z) : D.zDistance ≤ C.zDistance :=
  le_iInf fun ⟨v, hv, hn⟩ =>
    (CSSCode.zDistance_le (hX v hv) fun h => hn (hZ v h)).trans_eq
      (by rw [hammingNorm_comp_equiv])

/-- The `X`-side form of `zDistance_le_of_comp`. -/
theorem xDistance_le_of_comp (hZ : ∀ v ∈ C.C_Z.dual, v ∘ e ∈ D.C_Z.dual)
    (hX : ∀ v, v ∘ e ∈ D.C_X → v ∈ C.C_X) : D.xDistance ≤ C.xDistance :=
  le_iInf fun ⟨v, hv, hn⟩ =>
    (CSSCode.xDistance_le (hZ v hv) fun h => hn (hX v h)).trans_eq
      (by rw [hammingNorm_comp_equiv])

end Reindex

section Relabel

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [DecidableEq G] (e : H ≃+ G)

omit [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G] in
theorem circMatrix_comp_addEquiv (f : G → F2) :
    circMatrix (f ∘ e) = (circMatrix f).submatrix e e := by
  ext i j
  simp [circMatrix]

omit [DecidableEq H] [DecidableEq G] in
private theorem circMatrix_mulVec_comp (f w : G → F2) :
    circMatrix (f ∘ e) *ᵥ (w ∘ e) = (circMatrix f *ᵥ w) ∘ e ∧
      (circMatrix (f ∘ e))ᵀ *ᵥ (w ∘ e) = ((circMatrix f)ᵀ *ᵥ w) ∘ e := by
  have hw : (w ∘ e) ∘ e.toEquiv.symm = w := funext fun g => by simp
  rw [circMatrix_comp_addEquiv, Matrix.transpose_submatrix]
  exact ⟨(Matrix.submatrix_mulVec_equiv _ (w ∘ e) e e.toEquiv).trans (by rw [hw]),
    (Matrix.submatrix_mulVec_equiv _ (w ∘ e) e e.toEquiv).trans (by rw [hw])⟩

private theorem distance_groupCode_comp_le (a b c : G → F2) :
    (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).zDistance ≤ (groupCode a b c).zDistance ∧
      (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).xDistance ≤ (groupCode a b c).xDistance := by
  let pe : Fin 3 × H ≃ Fin 3 × G := Equiv.prodCongr (Equiv.refl (Fin 3)) e.toEquiv
  have hblk : ∀ (v : Fin 3 × G → F2) (j : Fin 3), blk (v ∘ pe) j = blk v j ∘ e := fun _ _ => rfl
  have hsurj : ∀ u : H → F2, ∃ u' : G → F2, u = u' ∘ e := fun u =>
    ⟨u ∘ e.symm, funext fun h => by simp⟩
  have hinj : ∀ f g : G → F2, f ∘ e = g ∘ e ↔ f = g := fun f g =>
    ⟨fun h => e.surjective.injective_comp_right h, fun h => h ▸ rfl⟩
  have hadd : ∀ f g : G → F2, f ∘ e + g ∘ e = (f + g) ∘ e := fun _ _ => rfl
  have h0 : (0 : H → F2) = (0 : G → F2) ∘ e := rfl
  have hc := fun f w => (circMatrix_mulVec_comp e f w).1
  have ht := fun f w => (circMatrix_mulVec_comp e f w).2
  constructor
  · refine zDistance_le_of_comp _ _ pe (fun v hv => ?_) fun v hv => ?_
    · simp only [mem_C_X_dual_groupCode, hblk, ht, hadd] at hv ⊢
      rw [hv, h0]
    · rw [mem_C_Z_groupCode] at hv ⊢
      obtain ⟨u, w, t, h1, h2, h3⟩ := hv
      obtain ⟨u, rfl⟩ := hsurj u
      obtain ⟨w, rfl⟩ := hsurj w
      obtain ⟨t, rfl⟩ := hsurj t
      simp only [hblk, ht, hadd, hinj] at h1 h2 h3
      exact ⟨u, w, t, h1, h2, h3⟩
  · refine xDistance_le_of_comp _ _ pe (fun v hv => ?_) fun v hv => ?_
    · simp only [mem_C_Z_dual_groupCode, hblk, hc, hadd] at hv ⊢
      rw [hv.1, hv.2.1, hv.2.2, h0]
      exact ⟨rfl, rfl, rfl⟩
    · rw [mem_C_X_groupCode] at hv ⊢
      obtain ⟨u, h1, h2, h3⟩ := hv
      obtain ⟨u, rfl⟩ := hsurj u
      simp only [hblk, hc, hinj] at h1 h2 h3
      exact ⟨u, h1, h2, h3⟩

/-- A group isomorphism does not change the `Z`-distance. -/
theorem zDistance_groupCode_comp_addEquiv (a b c : G → F2) :
    (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).zDistance = (groupCode a b c).zDistance := by
  have hback : ∀ f : G → F2, (f ∘ e) ∘ e.symm = f := fun f => funext fun g => by simp
  refine le_antisymm (distance_groupCode_comp_le e a b c).1 ?_
  have h := (distance_groupCode_comp_le e.symm (a ∘ e) (b ∘ e) (c ∘ e)).1
  rwa [hback, hback, hback] at h

/-- A group isomorphism does not change the `X`-distance. -/
theorem xDistance_groupCode_comp_addEquiv (a b c : G → F2) :
    (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).xDistance = (groupCode a b c).xDistance := by
  have hback : ∀ f : G → F2, (f ∘ e) ∘ e.symm = f := fun f => funext fun g => by simp
  refine le_antisymm (distance_groupCode_comp_le e a b c).2 ?_
  have h := (distance_groupCode_comp_le e.symm (a ∘ e) (b ∘ e) (c ∘ e)).2
  rwa [hback, hback, hback] at h

end Relabel

section Swap

private def swap01 : Fin 3 × G ≃ Fin 3 × G := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl G)

private def swap12 : Fin 3 × G ≃ Fin 3 × G := Equiv.prodCongr (Equiv.swap 1 2) (Equiv.refl G)

omit [AddCommGroup G] [Fintype G] in
private theorem blk_comp_swap01 (v : Fin 3 × G → F2) :
    blk (v ∘ swap01) 0 = blk v 1 ∧ blk (v ∘ swap01) 1 = blk v 0 ∧
      blk (v ∘ swap01) 2 = blk v 2 :=
  ⟨rfl, rfl, rfl⟩

omit [AddCommGroup G] [Fintype G] in
private theorem blk_comp_swap12 (v : Fin 3 × G → F2) :
    blk (v ∘ swap12) 0 = blk v 0 ∧ blk (v ∘ swap12) 1 = blk v 2 ∧
      blk (v ∘ swap12) 2 = blk v 1 :=
  ⟨rfl, rfl, rfl⟩

variable [DecidableEq G] (a b c : G → F2)

theorem zDistance_groupCode_swap01 : (groupCode b a c).zDistance = (groupCode a b c).zDistance := by
  have key : ∀ a b : G → F2, (groupCode b a c).zDistance ≤ (groupCode a b c).zDistance := by
    refine fun a b => zDistance_le_of_comp _ _ swap01 (fun v hv => ?_) fun v hv => ?_
    · simp only [mem_C_X_dual_groupCode, blk_comp_swap01] at hv ⊢
      rw [← hv]; abel
    · simp only [mem_C_Z_groupCode, blk_comp_swap01] at hv ⊢
      obtain ⟨u, w, t, h0, h1, h2⟩ := hv
      exact ⟨w, u, t, h1, h0, by rw [h2, add_comm]⟩
  exact le_antisymm (key a b) (key b a)

theorem zDistance_groupCode_swap12 : (groupCode a c b).zDistance = (groupCode a b c).zDistance := by
  have key : ∀ b c : G → F2, (groupCode a c b).zDistance ≤ (groupCode a b c).zDistance := by
    refine fun b c => zDistance_le_of_comp _ _ swap12 (fun v hv => ?_) fun v hv => ?_
    · simp only [mem_C_X_dual_groupCode, blk_comp_swap12] at hv ⊢
      rw [← hv]; abel
    · simp only [mem_C_Z_groupCode, blk_comp_swap12] at hv ⊢
      obtain ⟨u, w, t, h0, h1, h2⟩ := hv
      exact ⟨t, w, u, by rw [h0, add_comm], by rw [h2, add_comm], by rw [h1, add_comm]⟩
  exact le_antisymm (key b c) (key c b)

theorem xDistance_groupCode_swap01 : (groupCode b a c).xDistance = (groupCode a b c).xDistance := by
  have key : ∀ a b : G → F2, (groupCode b a c).xDistance ≤ (groupCode a b c).xDistance := by
    refine fun a b => xDistance_le_of_comp _ _ swap01 (fun v hv => ?_) fun v hv => ?_
    · simp only [mem_C_Z_dual_groupCode, blk_comp_swap01] at hv ⊢
      exact ⟨hv.2.1, hv.1, by rw [add_comm]; exact hv.2.2⟩
    · simp only [mem_C_X_groupCode, blk_comp_swap01] at hv ⊢
      obtain ⟨u, h0, h1, h2⟩ := hv
      exact ⟨u, h1, h0, h2⟩
  exact le_antisymm (key a b) (key b a)

theorem xDistance_groupCode_swap12 : (groupCode a c b).xDistance = (groupCode a b c).xDistance := by
  have key : ∀ b c : G → F2, (groupCode a c b).xDistance ≤ (groupCode a b c).xDistance := by
    refine fun b c => xDistance_le_of_comp _ _ swap12 (fun v hv => ?_) fun v hv => ?_
    · simp only [mem_C_Z_dual_groupCode, blk_comp_swap12] at hv ⊢
      exact ⟨hv.2.2, by rw [add_comm]; exact hv.2.1, hv.1⟩
    · simp only [mem_C_X_groupCode, blk_comp_swap12] at hv ⊢
      obtain ⟨u, h0, h1, h2⟩ := hv
      exact ⟨u, h0, h2, h1⟩
  exact le_antisymm (key b c) (key c b)

theorem zDistance_groupCode_swap02 :
    (groupCode c b a).zDistance = (groupCode a b c).zDistance := by
  rw [zDistance_groupCode_swap01 b c a, zDistance_groupCode_swap12 b a c,
    zDistance_groupCode_swap01 a b c]

end Swap

end GroupDictionary

end Tricycle

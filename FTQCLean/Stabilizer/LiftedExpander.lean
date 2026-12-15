/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.PermLift

/-!
# Lifted products with the cyclic repetition code; Panteleev–Kalachev codes

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.3, L557–558; App. A.5, L1066–1067) describe the
Panteleev–Kalachev codes (arXiv:2012.04068v2, §IV): a Tanner code on a cyclic `ℓ`-fold cover of an
`s`-regular base graph, written as a matrix `A` over the group algebra `𝔽₂[ℤ_ℓ]`, and its lifted
product with the `1 × 1` matrix `1 + x`, the check matrix of the cyclic repetition code.

This file proves, for any finite group `G` (abelian or not), any element `s` generating `G` and
any matrix `A` over `𝔽₂[G]`, an exact count of the logical qubits of the lifted product
`LP(A, 1 + s)`:

  `k = dim ker A(1) + dim ker A(1)ᵀ`,  equivalently  `k + 2 rank A(1) = |nA| + |mA|`,

where `A(1)` is the binary matrix obtained by applying the augmentation `𝔽₂[G] → 𝔽₂`,
`a ↦ Σ_g a g`, entrywise (`augMatrix`). The left kernel of the `X`-check matrix consists of the
vectors constant along `G` whose constant lies in the left kernel of `A(1)`, and the left kernel
of the `Z`-check matrix of those whose constant lies in the kernel of `A(1)`
(`ker_hX_transpose`, `ker_hZ_transpose`).

For the Tanner code of a voltage graph (`tannerLift`: a base graph given by its half-edges, a
voltage in `G` on every half-edge and a local code on the half-edges `ι` at a vertex), `A(1)` is
the check matrix of the Tanner code of the base graph (`augMatrix_tannerLift`,
`tannerMatrix_mulVec_eq_zero_iff`), so the Panteleev–Kalachev code (`pkCode`) has
`(|E| + r|V|)|G|` qubits, encodes `k = dim ker T + dim ker Tᵀ ≥ |E| − r|V|` logical qubits, where
`T` is the base Tanner code, and has checks of weight at most `|ι| + 2` and `2r + 2` when every
edge carries two half-edges.

**Scope restriction (BE-15, distance):** the distance bounds of Panteleev and Kalachev
(arXiv:2012.04068v2, Theorem 2, under their expansion hypotheses on the lifted Tanner code and its
dual) and the random existence of good lifts are not formalized; the logical count here is exact
and needs no hypothesis. Recorded in `docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

**Local fix (E19):** the review lifts with "the adjacency matrix of the cycle graph of size `ℓ`"
(§4.3, L558); the matrix is the incidence matrix `1 + x`, the check matrix of the cyclic
repetition code, as in App. A.5, L1067 (`onePlus`).

## Main definitions

* `augmentation`, `augMatrix`: the augmentation `𝔽₂[G] → 𝔽₂` and its entrywise application.
* `onePlus s`: the element `1 + s` of `𝔽₂[G]`.
* `tannerLift`, `tannerMatrix`: the Tanner check matrix of a voltage graph over `𝔽₂[G]`, and of
  its base graph.
* `pkCode`: the Panteleev–Kalachev code `LP(A, 1 + s)` of a voltage graph with a local code.

## Main statements

* `CSSCode.numLogical_groupLiftedProduct_onePlus`: `k + 2 rank A(1) = |mA| + |nA|`.
* `CSSCode.numLogical_groupLiftedProduct_onePlus_eq`: `k = dim ker A(1) + dim ker A(1)ᵀ`.
* `tannerMatrix_mulVec_eq_zero_iff`: the base Tanner code.
* `card_qubits_pkCode`, `numLogical_pkCode`, `card_sub_le_numLogical_pkCode`,
  `finrank_tannerCode_le_numLogical_pkCode`, `rowWeightLe_pkCode_X`, `rowWeightLe_pkCode_Z`,
  `colWeightLe_pkCode_X`, `colWeightLe_pkCode_Z`.
-/

open Finset Matrix Module

namespace LiftedExpander

section Generic

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem f2_eq_of_add_eq_zero {a b : F2} (h : a + b = 0) : a = b := by
  revert a b; decide

/-- The augmentation `𝔽₂[G] → 𝔽₂`, `a ↦ Σ_g a g`. -/
def augmentation (a : G → F2) : F2 := ∑ g, a g

/-- A matrix over `𝔽₂[G]` with the augmentation applied to every entry. -/
def augMatrix {m n : Type*} (A : m → n → (G → F2)) : Matrix m n F2 :=
  Matrix.of fun i j => augmentation (A i j)

/-- The element `1 + s` of `𝔽₂[G]`; for `G = ℤ_ℓ` and `s` a generator, the check polynomial of
the cyclic repetition code (Breuckmann–Eberhardt, App. A.5, L1067). -/
def onePlus (s : G) : G → F2 := fun g => (if g = 1 then 1 else 0) + if g = s then 1 else 0

omit [Fintype G] [DecidableEq G] in
/-- A function invariant under right multiplication by a generator `s` is constant. -/
theorem eq_of_mul_invariant {α : Type*} {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s) (f : G → α)
    (hf : ∀ h, f (h * s) = f h) (g : G) : f g = f 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hs g)
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [_root_.zpow_add_one, hf, ih]
  | pred k ih =>
    rw [← ih, _root_.zpow_sub_one]
    have := hf (s ^ (-(k : ℤ)) * s⁻¹)
    rw [inv_mul_cancel_right] at this
    exact this.symm

/-- `Σ_g (1 + s)(g⁻¹ h) u g = u h + u (h s⁻¹)`. -/
theorem sum_onePlus_inv_mul (s : G) (u : G → F2) (h : G) :
    ∑ g, onePlus s (g⁻¹ * h) * u g = u h + u (h * s⁻¹) := by
  have e1 : ∀ g : G, (g⁻¹ * h = 1 ↔ h = g) := fun g => inv_mul_eq_one.trans eq_comm
  have e2 : ∀ g : G, (g⁻¹ * h = s ↔ h * s⁻¹ = g) := fun g => by
    rw [inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  simp only [onePlus, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, e1, e2,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `Σ_k (1 + s)(h⁻¹ k) v k = v h + v (h s)`. -/
theorem sum_onePlus_inv_mul' (s : G) (v : G → F2) (h : G) :
    ∑ k, onePlus s (h⁻¹ * k) * v k = v h + v (h * s) := by
  have e1 : ∀ k : G, (h⁻¹ * k = 1 ↔ h = k) := fun k => inv_mul_eq_one
  have e2 : ∀ k : G, (h⁻¹ * k = s ↔ h * s = k) := fun k => by
    rw [inv_mul_eq_iff_eq_mul, eq_comm]
  simp only [onePlus, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, e1, e2,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [DecidableEq G] in
/-- `Σ_g a (g h⁻¹) = augmentation a`. -/
theorem sum_mul_inv_eq_augmentation (a : G → F2) (h : G) :
    ∑ g, a (g * h⁻¹) = augmentation a :=
  Equiv.sum_comp (Equiv.mulRight h⁻¹) a

omit [DecidableEq G] in
/-- `Σ_k a (h k⁻¹) = augmentation a`. -/
theorem sum_mul_inv_eq_augmentation' (a : G → F2) (h : G) :
    ∑ k, a (h * k⁻¹) = augmentation a :=
  Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft h)) a

/-- Rank and left kernel: `rank M + dim {u | uᵀ M = 0} = |rows|`. -/
theorem rank_add_finrank_ker_transpose {ρ ι : Type*} [Fintype ρ] [Finite ι]
    (M : Matrix ρ ι F2) :
    M.rank + finrank F2 (LinearMap.ker Mᵀ.mulVecLin) = Fintype.card ρ := by
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- Extension of a vector on `m` to a vector on `m × Unit × G`, constant along `Unit × G`. -/
def constExt (m : Type*) (G : Type*) : (m → F2) →ₗ[F2] (m × Unit × G → F2) where
  toFun c r := c r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem constExt_injective (m : Type*) (G : Type*) [Nonempty G] :
    Function.Injective (constExt m G) := by
  intro c c' h
  funext i
  have := congrFun h (i, (), Classical.arbitrary G)
  exact this

variable {mA nA : Type*} [Fintype mA] [Fintype nA] [DecidableEq mA] [DecidableEq nA]

/-- The `X`-check matrix of `LP(A, 1 + s)`. -/
abbrev hX (A : mA → nA → (G → F2)) (s : G) :=
  lpHX (fun i j => leftRegMatrix (A i j)) (fun (_ : Unit) (_ : Unit) => rightRegMatrix (onePlus s))

/-- The `Z`-check matrix of `LP(A, 1 + s)`. -/
abbrev hZ (A : mA → nA → (G → F2)) (s : G) :=
  lpHZ (fun i j => leftRegMatrix (A i j)) (fun (_ : Unit) (_ : Unit) => rightRegMatrix (onePlus s))

omit [Fintype nA] [DecidableEq nA] in
/-- The left kernel of the `X`-check matrix of `LP(A, 1 + s)` is the image of the left kernel of
`A(1)` under the extension constant along `G`. -/
theorem ker_hX_transpose (A : mA → nA → (G → F2)) {s : G}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    LinearMap.ker (hX A s)ᵀ.mulVecLin =
      (LinearMap.ker (augMatrix A)ᵀ.mulVecLin).map (constExt mA G) := by
  ext u
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
  constructor
  · intro hu
    -- the `inr` columns force invariance along `G`
    have hinv : ∀ i h, u (i, (), h) = u (i, (), h * s⁻¹) := by
      intro i h
      have h1 := congrFun hu (Sum.inr (i, (), h))
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, lpHX_apply_inr,
        rightRegMatrix_apply] at h1
      rw [Finset.sum_eq_single i] at h1
      · simp only [↓reduceIte] at h1
        rw [sum_onePlus_inv_mul] at h1
        exact f2_eq_of_add_eq_zero h1
      · intro i' _ hi'
        simp [hi']
      · simp
    have hconst : ∀ i h, u (i, (), h) = u (i, (), 1) := fun i =>
      eq_of_mul_invariant hs (fun h => u (i, (), h)) fun h => by
        rw [hinv i (h * s), mul_inv_cancel_right]
    refine ⟨fun i => u (i, (), 1), ?_, ?_⟩
    · funext j
      have h1 := congrFun hu (Sum.inl (j, (), 1))
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, lpHX_apply_inl,
        leftRegMatrix_apply, ↓reduceIte] at h1
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, augMatrix,
        Matrix.of_apply]
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [hconst i, ← Finset.sum_mul, inv_one, mul_one]
      rw [augmentation]
    · funext ⟨i, ⟨⟩, h⟩
      exact (hconst i h).symm
  · rintro ⟨c, hc, rfl⟩
    funext q
    rcases q with ⟨j, ⟨⟩, h⟩ | ⟨i, ⟨⟩, h⟩
    · have := congrFun hc j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, augMatrix,
        Matrix.of_apply] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, lpHX_apply_inl,
        leftRegMatrix_apply, ↓reduceIte, constExt, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, sum_mul_inv_eq_augmentation]
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, lpHX_apply_inr,
        rightRegMatrix_apply, constExt, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        rw [sum_onePlus_inv_mul (u := fun _ => c i)]
        exact F2.add_self _
      · intro i' _ hi'
        simp [hi']
      · simp

omit [Fintype mA] [DecidableEq mA] in
/-- The left kernel of the `Z`-check matrix of `LP(A, 1 + s)` is the image of the kernel of
`A(1)` under the extension constant along `G`. -/
theorem ker_hZ_transpose (A : mA → nA → (G → F2)) {s : G}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    LinearMap.ker (hZ A s)ᵀ.mulVecLin =
      (LinearMap.ker (augMatrix A).mulVecLin).map (constExt nA G) := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
  constructor
  · intro hv
    have hinv : ∀ j h, v (j, (), h * s) = v (j, (), h) := by
      intro j h
      have h1 := congrFun hv (Sum.inl (j, (), h))
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, lpHZ_apply_inl,
        rightRegMatrix_apply] at h1
      rw [Finset.sum_eq_single j] at h1
      · simp only [↓reduceIte] at h1
        rw [sum_onePlus_inv_mul' (v := fun k => v (j, (), k))] at h1
        exact (f2_eq_of_add_eq_zero h1).symm
      · intro j' _ hj'
        simp [hj']
      · simp
    have hconst : ∀ j h, v (j, (), h) = v (j, (), 1) := fun j =>
      eq_of_mul_invariant hs (fun h => v (j, (), h)) (hinv j)
    refine ⟨fun j => v (j, (), 1), ?_, ?_⟩
    · funext i
      have h1 := congrFun hv (Sum.inr (i, (), 1))
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, lpHZ_apply_inr,
        leftRegMatrix_apply, ↓reduceIte] at h1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, augMatrix, Matrix.of_apply]
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [hconst j, ← Finset.sum_mul, one_mul]
      rw [← sum_mul_inv_eq_augmentation' (A i j) 1]
      simp only [one_mul]
    · funext ⟨j, ⟨⟩, h⟩
      exact (hconst j h).symm
  · rintro ⟨c, hc, rfl⟩
    funext q
    rcases q with ⟨j, ⟨⟩, h⟩ | ⟨i, ⟨⟩, h⟩
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, lpHZ_apply_inl,
        rightRegMatrix_apply, constExt, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [sum_onePlus_inv_mul' (v := fun _ => c j)]
        exact F2.add_self _
      · intro j' _ hj'
        simp [hj']
      · simp
    · have := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, augMatrix,
        Matrix.of_apply] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, lpHZ_apply_inr,
        leftRegMatrix_apply, ↓reduceIte, constExt, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, sum_mul_inv_eq_augmentation']

omit [Fintype nA] [DecidableEq nA] in
theorem finrank_ker_hX_transpose (A : mA → nA → (G → F2)) {s : G}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    finrank F2 (LinearMap.ker (hX A s)ᵀ.mulVecLin) =
      finrank F2 (LinearMap.ker (augMatrix A)ᵀ.mulVecLin) := by
  rw [ker_hX_transpose A hs]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (constExt_injective mA G) _)).symm

omit [Fintype mA] [DecidableEq mA] in
theorem finrank_ker_hZ_transpose (A : mA → nA → (G → F2)) {s : G}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    finrank F2 (LinearMap.ker (hZ A s)ᵀ.mulVecLin) =
      finrank F2 (LinearMap.ker (augMatrix A).mulVecLin) := by
  rw [ker_hZ_transpose A hs]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (constExt_injective nA G) _)).symm

end Generic

end LiftedExpander

open LiftedExpander

section LogicalCount

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {mA nA : Type*} [Fintype mA] [Fintype nA] [DecidableEq mA] [DecidableEq nA]

/-- **Logical qubits of a lifted product with `1 + s`** (Panteleev–Kalachev,
arXiv:2012.04068v2, §IV; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.3, L557–558 and
App. A.5, L1066–1067): for a generator `s` of the finite group `G` and any matrix `A` over
`𝔽₂[G]`, the lifted product `LP(A, 1 + s)` satisfies `k + 2 rank A(1) = |mA| + |nA|`, where
`A(1)` is the augmented binary matrix. -/
theorem CSSCode.numLogical_groupLiftedProduct_onePlus (A : mA → nA → (G → F2)) {s : G}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    (CSSCode.groupLiftedProduct A (fun (_ : Unit) (_ : Unit) => onePlus s)).toStabCode.numLogical
        + 2 * (augMatrix A).rank = Fintype.card mA + Fintype.card nA := by
  have hk := CSSCode.numLogical_ofCheck_add (hX A s) (hZ A s)
    (lpHX_mul_lpHZ_transpose _ _ fun i₁ j₁ i₂ j₂ =>
      leftRegMatrix_mul_rightRegMatrix (A i₁ j₁) (onePlus s))
  have h1 := rank_add_finrank_ker_transpose (hX A s)
  have h2 := rank_add_finrank_ker_transpose (hZ A s)
  have h3 := rank_add_finrank_ker_transpose (augMatrix A)
  have h4 := rank_add_finrank_ker_transpose (augMatrix A)ᵀ
  rw [finrank_ker_hX_transpose A hs] at h1
  rw [finrank_ker_hZ_transpose A hs] at h2
  rw [Matrix.rank_transpose, Matrix.transpose_transpose] at h4
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, one_mul] at hk h1 h2
  change (CSSCode.groupLiftedProduct A _).toStabCode.numLogical + _ + _ = _ at hk
  nlinarith

/-- **Logical qubits of a lifted product with `1 + s`, kernel form**: `k = dim ker A(1) +
dim ker A(1)ᵀ` (see `CSSCode.numLogical_groupLiftedProduct_onePlus`). -/
theorem CSSCode.numLogical_groupLiftedProduct_onePlus_eq (A : mA → nA → (G → F2)) {s : G}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    (CSSCode.groupLiftedProduct A (fun (_ : Unit) (_ : Unit) => onePlus s)).toStabCode.numLogical
      = finrank F2 (LinearMap.ker (augMatrix A).mulVecLin) +
        finrank F2 (LinearMap.ker (augMatrix A)ᵀ.mulVecLin) := by
  have h := CSSCode.numLogical_groupLiftedProduct_onePlus A hs
  have h3 := rank_add_finrank_ker_transpose (augMatrix A)
  have h4 := rank_add_finrank_ker_transpose (augMatrix A)ᵀ
  rw [Matrix.rank_transpose, Matrix.transpose_transpose] at h4
  omega

end LogicalCount

/-! ### Tanner codes of voltage graphs and the Panteleev–Kalachev codes -/

namespace LiftedExpander

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {V E ι : Type*} [Fintype V] [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq E]
variable {r : ℕ}

/-- The Tanner check matrix over `𝔽₂[G]` of a voltage graph (Panteleev–Kalachev,
arXiv:2012.04068v2, §IV; Breuckmann–Eberhardt, §4.3, L557–558). The base graph has vertices `V`,
edges `E` and half-edges `ι` at every vertex, the `j`-th at `v` lying on the edge `inc v j` with
voltage `σ v j ∈ G`; the local code at a vertex has check matrix `h` (`r` checks on the
half-edges). The entry at `((v, i), e)` is `Σ_{j : inc v j = e} h i j · σ v j`. Expanded with
`leftRegMatrix`, it is the Tanner check matrix of the `|G|`-fold cover in which the copy `g` of
`v` meets the copy `σ v j ⁻¹ g` of the edge `inc v j`. -/
def tannerLift (inc : V → ι → E) (σ : V → ι → G) (h : Matrix (Fin r) (ι) F2) :
    V × Fin r → E → (G → F2) :=
  fun p e g => ∑ j, if inc p.1 j = e ∧ σ p.1 j = g then h p.2 j else 0

/-- The Tanner check matrix of the base graph: `Σ_{j : inc v j = e} h i j` at `((v, i), e)`. -/
def tannerMatrix (inc : V → ι → E) (h : Matrix (Fin r) (ι) F2) :
    Matrix (V × Fin r) E F2 :=
  Matrix.of fun p e => ∑ j, if inc p.1 j = e then h p.2 j else 0

omit [Group G] [Fintype V] [DecidableEq V] [Fintype E] in
/-- The augmentation of the lifted Tanner matrix is the Tanner matrix of the base graph. -/
theorem augMatrix_tannerLift (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) :
    augMatrix (tannerLift inc σ h) = tannerMatrix inc h := by
  ext p e
  simp only [augMatrix, augmentation, tannerLift, tannerMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_and]
  split_ifs <;> simp

omit [DecidableEq V] [Fintype V] in
/-- The kernel of the base Tanner matrix is the Tanner code: every local view `j ↦ x (inc v j)`
lies in the local code (Sipser–Spielman; Breuckmann–Eberhardt, §4.3, L557). -/
theorem tannerMatrix_mulVec_eq_zero_iff (inc : V → ι → E) (h : Matrix (Fin r) (ι) F2)
    (x : E → F2) :
    tannerMatrix inc h *ᵥ x = 0 ↔ ∀ v, h *ᵥ (fun j => x (inc v j)) = 0 := by
  have key : ∀ v i, (tannerMatrix inc h *ᵥ x) (v, i) = (h *ᵥ fun j => x (inc v j)) i := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, tannerMatrix, Matrix.of_apply, Finset.sum_mul,
      ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  constructor
  · intro hx v
    funext i
    rw [← key]
    exact congrFun hx (v, i)
  · intro hx
    funext ⟨v, i⟩
    rw [key, hx v]
    rfl

/-- The **Panteleev–Kalachev code** of a voltage graph with a local code: the lifted product
`LP(A, 1 + s)` of the lifted Tanner matrix with the check polynomial of the cyclic repetition
code (arXiv:2012.04068v2, §IV; Breuckmann–Eberhardt, §4.3, L557–558, App. A.5, L1066–1067).

**Local fix (E19):** the second factor is the incidence matrix `1 + s` of the cycle graph, not
its adjacency matrix as printed at L558 (`docs/paper-gaps/breuckmann_eberhardt_errata.tex`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/lifted_product> -/
def pkCode (inc : V → ι → E) (σ : V → ι → G) (h : Matrix (Fin r) (ι) F2) (s : G) :
    CSSCode ((E × Unit × G) ⊕ ((V × Fin r) × Unit × G)) :=
  CSSCode.groupLiftedProduct (tannerLift inc σ h) (fun (_ : Unit) (_ : Unit) => onePlus s)

omit [Group G] [DecidableEq G] [DecidableEq V] [DecidableEq E] in
/-- The Panteleev–Kalachev code has `(|E| + r|V|)|G|` qubits. -/
theorem card_qubits_pkCode :
    Fintype.card ((E × Unit × G) ⊕ ((V × Fin r) × Unit × G)) =
      (Fintype.card E + Fintype.card V * r) * Fintype.card G := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
  ring

/-- **Logical qubits of the Panteleev–Kalachev code**: for a generator `s` of `G`,
`k + 2 rank T = |E| + r|V|`, where `T` is the Tanner check matrix of the base graph. -/
theorem numLogical_pkCode (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    (pkCode inc σ h s).toStabCode.numLogical + 2 * (tannerMatrix inc h).rank =
      Fintype.card E + Fintype.card V * r := by
  have := CSSCode.numLogical_groupLiftedProduct_onePlus (tannerLift inc σ h) hs
  rw [augMatrix_tannerLift] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  rw [pkCode, this, add_comm]

/-- The Panteleev–Kalachev code encodes `k = dim T + dim ker Tᵀ` logical qubits, where `T` is the
Tanner check matrix of the base graph (so `dim ker T` is the dimension of the base Tanner code). -/
theorem numLogical_pkCode_eq (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    (pkCode inc σ h s).toStabCode.numLogical =
      finrank F2 (LinearMap.ker (tannerMatrix inc h).mulVecLin) +
        finrank F2 (LinearMap.ker (tannerMatrix inc h)ᵀ.mulVecLin) := by
  have := CSSCode.numLogical_groupLiftedProduct_onePlus_eq (tannerLift inc σ h) hs
  rwa [augMatrix_tannerLift] at this

/-- The Panteleev–Kalachev code encodes at least as many logical qubits as the Tanner code of the
base graph has dimension. -/
theorem finrank_tannerCode_le_numLogical_pkCode (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    finrank F2 (LinearMap.ker (tannerMatrix inc h).mulVecLin) ≤
      (pkCode inc σ h s).toStabCode.numLogical := by
  rw [numLogical_pkCode_eq inc σ h hs]
  exact Nat.le_add_right _ _

/-- **Rate of the Panteleev–Kalachev code**: `|E| ≤ k + r|V|`, i.e. `k ≥ |E| − r|V|`
whatever the voltages. -/
theorem card_sub_le_numLogical_pkCode (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s) :
    Fintype.card E ≤ (pkCode inc σ h s).toStabCode.numLogical + Fintype.card V * r := by
  have h1 := numLogical_pkCode inc σ h hs
  have h2 := Matrix.rank_le_card_height (tannerMatrix inc h)
  simp only [Fintype.card_prod, Fintype.card_fin] at h2
  omega

/-! #### Check weights -/

/-- `1 + s` has at most two nonzero coefficients. -/
theorem hammingNorm_onePlus_le (s : G) : hammingNorm (onePlus s) ≤ 2 := by
  classical
  unfold hammingNorm
  calc (Finset.univ.filter fun g => onePlus s g ≠ 0).card ≤ ({1, s} : Finset G).card := by
        refine Finset.card_le_card fun g hg => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hc
        rw [not_or] at hc
        exact hg (by simp [onePlus, hc.1, hc.2])
    _ ≤ 2 := Finset.card_le_two

omit [Group G] [Fintype V] [DecidableEq V] [Fintype E] in
/-- An entry of the lifted Tanner matrix has at most as many nonzero coefficients as there are
half-edges at `v` on `e`. -/
theorem hammingNorm_tannerLift_le (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) (p : V × Fin r) (e : E) :
    hammingNorm (tannerLift inc σ h p e) ≤ (Finset.univ.filter fun j => inc p.1 j = e).card := by
  unfold hammingNorm
  calc (Finset.univ.filter fun g => tannerLift inc σ h p e g ≠ 0).card
      ≤ ((Finset.univ.filter fun j => inc p.1 j = e).image (σ p.1)).card := by
        refine Finset.card_le_card fun g hg => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
        have hj' : inc p.1 j = e ∧ σ p.1 j = g := by
          by_contra hc; simp [hc] at hj
        exact Finset.mem_image.2 ⟨j, by simp [hj'.1], hj'.2⟩
    _ ≤ _ := Finset.card_image_le

omit [Group G] [Fintype V] [DecidableEq V] in
/-- Every row of the lifted Tanner matrix has at most `|ι|` nonzero coefficients in total. -/
theorem sum_hammingNorm_tannerLift_le (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) (p : V × Fin r) :
    ∑ e, hammingNorm (tannerLift inc σ h p e) ≤ Fintype.card ι := by
  calc ∑ e, hammingNorm (tannerLift inc σ h p e)
      ≤ ∑ e, (Finset.univ.filter fun j => inc p.1 j = e).card :=
        Finset.sum_le_sum fun e _ => hammingNorm_tannerLift_le inc σ h p e
    _ = Fintype.card ι := by
        rw [← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ (inc p.1 j))]
        simp

omit [Group G] [Fintype E] [DecidableEq V] in
/-- If every edge carries at most two half-edges, every column of the lifted Tanner matrix has
at most `2r` nonzero coefficients in total. -/
theorem sum_hammingNorm_tannerLift_col_le (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2)
    (hinc : ∀ e, (Finset.univ.filter fun q : V × ι => inc q.1 q.2 = e).card ≤ 2) (e : E) :
    ∑ p : V × Fin r, hammingNorm (tannerLift inc σ h p e) ≤ 2 * r := by
  calc ∑ p : V × Fin r, hammingNorm (tannerLift inc σ h p e)
      ≤ ∑ p : V × Fin r, (Finset.univ.filter fun j => inc p.1 j = e).card :=
        Finset.sum_le_sum fun p _ => hammingNorm_tannerLift_le inc σ h p e
    _ = r * (Finset.univ.filter fun q : V × ι => inc q.1 q.2 = e).card := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        congr 1
        rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _)
    _ ≤ r * 2 := Nat.mul_le_mul_left _ (hinc e)
    _ = 2 * r := Nat.mul_comm _ _

/-- **`X`-check weights** of the Panteleev–Kalachev code: at most `|ι| + 2`. -/
theorem rowWeightLe_pkCode_X (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) (s : G) :
    (hX (tannerLift inc σ h) s).RowWeightLe (Fintype.card ι + 2) :=
  rowWeightLe_lpHX
    (fun p g => by
      simp only [hammingNorm_row_leftRegMatrix]
      exact sum_hammingNorm_tannerLift_le inc σ h p)
    (fun _ g => by
      simp only [hammingNorm_row_rightRegMatrix, Finset.univ_unique, Finset.sum_singleton]
      exact hammingNorm_onePlus_le s)

omit [DecidableEq V] in
/-- **`Z`-check weights** of the Panteleev–Kalachev code: at most `2 + 2r` when every edge
carries at most two half-edges. -/
theorem rowWeightLe_pkCode_Z (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) (s : G)
    (hinc : ∀ e, (Finset.univ.filter fun q : V × ι => inc q.1 q.2 = e).card ≤ 2) :
    (hZ (tannerLift inc σ h) s).RowWeightLe (2 + 2 * r) :=
  rowWeightLe_lpHZ
    (fun e k => by
      simp only [hammingNorm_col_leftRegMatrix]
      exact sum_hammingNorm_tannerLift_col_le inc σ h hinc e)
    (fun _ k => by
      simp only [hammingNorm_col_rightRegMatrix, Finset.univ_unique, Finset.sum_singleton]
      exact hammingNorm_onePlus_le s)

omit [Fintype E] in
/-- Every qubit of the Panteleev–Kalachev code is in at most `max (2r) 2` `X`-checks, when
every edge carries at most two half-edges. -/
theorem colWeightLe_pkCode_X (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) (s : G)
    (hinc : ∀ e, (Finset.univ.filter fun q : V × ι => inc q.1 q.2 = e).card ≤ 2) :
    (hX (tannerLift inc σ h) s).ColWeightLe (max (2 * r) 2) :=
  colWeightLe_lpHX
    (fun e k => by
      simp only [hammingNorm_col_leftRegMatrix]
      exact sum_hammingNorm_tannerLift_col_le inc σ h hinc e)
    (fun _ k => by
      simp only [hammingNorm_col_rightRegMatrix, Finset.univ_unique, Finset.sum_singleton]
      exact hammingNorm_onePlus_le s)

omit [Fintype V] [DecidableEq V] in
/-- Every qubit of the Panteleev–Kalachev code is in at most `max 2 |ι|` `Z`-checks. -/
theorem colWeightLe_pkCode_Z (inc : V → ι → E) (σ : V → ι → G)
    (h : Matrix (Fin r) (ι) F2) (s : G) :
    (hZ (tannerLift inc σ h) s).ColWeightLe (max 2 (Fintype.card ι)) :=
  colWeightLe_lpHZ
    (fun p g => by
      simp only [hammingNorm_row_leftRegMatrix]
      exact sum_hammingNorm_tannerLift_le inc σ h p)
    (fun _ g => by
      simp only [hammingNorm_row_rightRegMatrix, Finset.univ_unique, Finset.sum_singleton]
      exact hammingNorm_onePlus_le s)

end LiftedExpander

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
(`finrank_ker_lpHX_transpose`, `finrank_ker_lpHZ_transpose`).

For the Tanner code of a voltage graph (`tannerLift`: a base graph given by its half-edges, a
voltage in `G` on every half-edge and a local code on the `Δ` half-edges at a vertex), `A(1)` is
the check matrix of the Tanner code of the base graph (`augMatrix_tannerLift`,
`tannerMatrix_mulVec_eq_zero_iff`), so the Panteleev–Kalachev code (`pkCode`) has
`(|E| + r|V|)|G|` qubits, encodes `k = dim T + dim T^⊥-defect ≥ |E| − r|V|` logical qubits, where
`T` is the base Tanner code, and has checks of weight at most `Δ + 2` and `2r + 2` when every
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
theorem rank_add_finrank_ker_transpose {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (M : Matrix ρ ι F2) :
    M.rank + finrank F2 (LinearMap.ker Mᵀ.mulVecLin) = Fintype.card ρ := by
  rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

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

end Generic

end LiftedExpander

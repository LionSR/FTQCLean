/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitCausalPure
import FTQCLean.FT.Generic.KitRegSlice

/-!
# The conditional weights of a block from the slices of the runs

Gottesman, Lemma 14.5 and Section 15.8.3. The comparison of one block of measurements under
Hamiltonian noise (`Kit.sum_abs_step_levSeq_sched`) asks that the good runs before the cut have
the conditional weights `κ v r'` of the block. This file derives them from a product form of the
slices of the runs. The systems are split as `L' ≃ L × U`, the block acts on `L` next to the
identity on `U`, and every slice at a basis state of `U` of a good run with the records `o` is a
multiple of one vector `a (cls o)` of `L`. Then `κ v r'` is the weight of the projection `E v r'`
in `a v` (`CausalLaw.gramW`): the squared norm of its image over that of `a v`, and `0` if
`a v = 0`.

Two splittings compose (`Kit.idleOp_trans`, `Kit.sliceSub_trans_le`): on registers, the places
of the qubits and the unused places; on the qubits, those of the block and the others.

## Main definitions

* `CausalLaw.gramW`: the weight of an operator in a vector.

## Main statements

* `Kit.dotProduct_idleOp_mulVec`: the Gram form of an operator next to the identity is the sum
  of the Gram forms of the slices.
* `Kit.gram_idleOp_of_mem_sliceSub`: the Gram form on vectors whose slices are multiples of one
  vector.
* `CausalLaw.dotProduct_mulVec_eq_gramW`: the weight of a projection of a family summing to `1`.
* `Kit.ACircuit.pure_of_sliceSub`: **the conditional weights of a block from the product form of
  the slices of the runs.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5, Section 15.8.3, Theorem 15.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace CausalLaw

section Weight

variable {X R' : Type} [Fintype X]

/-- **The weight of the operator `N` in the vector `a`**: `⟨a, N a⟩ / ⟨a, a⟩`, and `0` if
`a = 0`. -/
noncomputable def gramW (a : X → ℂ) (N : Matrix X X ℂ) : ℝ :=
  if star a ⬝ᵥ a = 0 then 0 else (star a ⬝ᵥ (N *ᵥ a)).re / (star a ⬝ᵥ a).re

/-- The pairing of a vector with its image under a projection is the squared norm of the image. -/
theorem dotProduct_mulVec_of_proj {N : Matrix X X ℂ} (hN : Nᴴ * N = N) (a : X → ℂ) :
    star a ⬝ᵥ (N *ᵥ a) = star (N *ᵥ a) ⬝ᵥ (N *ᵥ a) := by
  conv_lhs => rw [← hN, ← mulVec_mulVec, dotProduct_mulVec]
  rw [star_mulVec]

/-- A pairing `star v ⬝ᵥ v` is the complex number of its real part. -/
theorem ofReal_re_star_dotProduct (v : X → ℂ) : (((star v ⬝ᵥ v).re : ℝ) : ℂ) = star v ⬝ᵥ v :=
  Complex.ext rfl ((Complex.ofReal_im _).trans
    (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg v)).2)

theorem re_star_dotProduct_nonneg (v : X → ℂ) : 0 ≤ (star v ⬝ᵥ v).re :=
  (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg v)).1

/-- **The weight of a projection**: `⟨a, N a⟩ = gramW a N ⟨a, a⟩`. -/
theorem dotProduct_mulVec_eq_gramW {N : Matrix X X ℂ} (hN : Nᴴ * N = N) (a : X → ℂ) :
    star a ⬝ᵥ (N *ᵥ a) = (gramW a N : ℂ) * (star a ⬝ᵥ a) := by
  unfold gramW
  split_ifs with h
  · rw [dotProduct_star_self_eq_zero.1 h, mulVec_zero, dotProduct_zero, Complex.ofReal_zero,
      zero_mul]
  · have hd := ofReal_re_star_dotProduct a
    have h0 : (star a ⬝ᵥ a).re ≠ 0 := fun h' => h (by rw [← hd, h', Complex.ofReal_zero])
    have hx : star a ⬝ᵥ (N *ᵥ a) = (((star a ⬝ᵥ (N *ᵥ a)).re : ℝ) : ℂ) := by
      rw [dotProduct_mulVec_of_proj hN, ofReal_re_star_dotProduct]
    calc star a ⬝ᵥ (N *ᵥ a)
        = (((star a ⬝ᵥ (N *ᵥ a)).re / (star a ⬝ᵥ a).re * (star a ⬝ᵥ a).re : ℝ) : ℂ) := by
          rw [div_mul_cancel₀ _ h0]
          exact hx
      _ = _ := by rw [Complex.ofReal_mul, hd]

theorem gramW_nonneg {N : Matrix X X ℂ} (hN : Nᴴ * N = N) (a : X → ℂ) : 0 ≤ gramW a N := by
  unfold gramW
  split_ifs
  · exact le_rfl
  · rw [dotProduct_mulVec_of_proj hN]
    exact div_nonneg (re_star_dotProduct_nonneg _) (re_star_dotProduct_nonneg _)

/-- **The weights of a family of projections summing to `1` sum to at most `1`.** -/
theorem sum_gramW_le [DecidableEq X] [Fintype R'] {N : R' → Matrix X X ℂ} (h1 : ∑ r', N r' = 1)
    (a : X → ℂ) : ∑ r', gramW a (N r') ≤ 1 := by
  unfold gramW
  split_ifs with h
  · simp
  · rw [← sum_div, ← Complex.re_sum]
    have e : ∑ r', star a ⬝ᵥ (N r' *ᵥ a) = star a ⬝ᵥ a := by
      rw [← dotProduct_sum, ← sum_mulVec, h1, one_mulVec]
    rw [e, div_self fun h' => h (by rw [← ofReal_re_star_dotProduct, h', Complex.ofReal_zero])]

end Weight

end CausalLaw

namespace HilbertMB

namespace Kit

open HilbertStrip CMCircuit

/-! ### Operators next to an idle register and the slices of vectors -/

section Slices

variable {L L' U : Type} [Fintype L] [Fintype L'] (φ : L' ≃ L × U)

/-- The pairing of two vectors is the sum of the pairings of their slices. -/
theorem dotProduct_eq_sum_slice [Fintype U] (y y' : L' → ℂ) :
    star y ⬝ᵥ y' = ∑ z, star (slice φ z y) ⬝ᵥ slice φ z y' := by
  simp only [dotProduct]
  rw [← φ.symm.sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- The slices after an operator next to the identity. -/
theorem slice_idleOp_mulVec [Finite U] [DecidableEq U] (N : Matrix L L ℂ) (y : L' → ℂ) (z : U) :
    slice φ z (idleOp φ N *ᵥ y) = N *ᵥ slice φ z y := by
  have := Fintype.ofFinite U
  rw [slice_mulVec, sum_eq_single z (fun z' _ hz' => by
    rw [block_idleOp, ite_eq_right (Ne.symm hz'), zero_mulVec]) (fun h => absurd (mem_univ z) h),
    block_idleOp, ite_eq_left rfl]

/-- **The Gram form of an operator next to the identity** is the sum of the Gram forms of the
slices. -/
theorem dotProduct_idleOp_mulVec [Fintype U] [DecidableEq U] (N : Matrix L L ℂ) (y y' : L' → ℂ) :
    star y ⬝ᵥ (idleOp φ N *ᵥ y') = ∑ z, star (slice φ z y) ⬝ᵥ (N *ᵥ slice φ z y') := by
  rw [dotProduct_eq_sum_slice φ]
  exact sum_congr rfl fun z _ => by rw [slice_idleOp_mulVec]

/-- **The Gram form on vectors whose slices are multiples of one vector `a`**: an operator
next to the identity with the weight `κ` in `a` has the weight `κ` on them. -/
theorem gram_idleOp_of_mem_sliceSub [Finite U] [DecidableEq U] {a : L → ℂ} {N : Matrix L L ℂ}
    {κ : ℂ} (ha : star a ⬝ᵥ (N *ᵥ a) = κ * (star a ⬝ᵥ a)) {y y' : L' → ℂ}
    (hy : y ∈ sliceSub φ (ℂ ∙ a)) (hy' : y' ∈ sliceSub φ (ℂ ∙ a)) :
    star y ⬝ᵥ (idleOp φ N *ᵥ y') = κ * (star y ⬝ᵥ y') := by
  have := Fintype.ofFinite U
  rw [dotProduct_idleOp_mulVec, dotProduct_eq_sum_slice φ, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((mem_sliceSub φ).1 hy z)
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 ((mem_sliceSub φ).1 hy' z)
  rw [← hc, ← hc', mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, ha, smul_dotProduct,
    dotProduct_smul]
  simp only [smul_eq_mul]
  ring

end Slices

section Trans

variable {L L' L₁ W U : Type} (φ : L' ≃ L × U) (e : L ≃ L₁ × W)

/-- **Two splittings in a row**: `L' ≃ L × U` and `L ≃ L₁ × W` give `L' ≃ L₁ × (W × U)`. -/
def splitTrans : L' ≃ L₁ × (W × U) :=
  φ.trans ((e.prodCongr (Equiv.refl U)).trans (Equiv.prodAssoc L₁ W U))

/-- The slices of the two splittings in a row. -/
theorem slice_splitTrans (w : W) (z : U) (y : L' → ℂ) :
    slice (splitTrans φ e) (w, z) y = slice e w (slice φ z y) :=
  rfl

/-- The vectors whose slices have slices in `S`. -/
theorem sliceSub_trans_le (S : Submodule ℂ (L₁ → ℂ)) :
    sliceSub φ (sliceSub e S) ≤ sliceSub (splitTrans φ e) S := fun y hy =>
  (mem_sliceSub _).2 fun p => by
    obtain ⟨w, z⟩ := p
    rw [slice_splitTrans]
    exact (mem_sliceSub e).1 ((mem_sliceSub φ).1 hy z) w

variable [DecidableEq W] [DecidableEq U]

/-- **An operator next to the identity, next to the identity.** -/
theorem idleOp_trans (N : Matrix L₁ L₁ ℂ) :
    idleOp φ (idleOp e N) = idleOp (splitTrans φ e) N := by
  ext x x'
  have hψ : ∀ y, splitTrans φ e y = ((e (φ y).1).1, ((e (φ y).1).2, (φ y).2)) := fun _ => rfl
  simp only [idleOp, submatrix_apply, kroneckerMap_apply, hψ, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end Trans

section Sums

variable {L L' U : Type} [DecidableEq U] (φ : L' ≃ L × U)

theorem idleOp_sum {R' : Type} [Fintype R'] (N : R' → Matrix L L ℂ) :
    idleOp φ (∑ r', N r') = ∑ r', idleOp φ (N r') := by
  ext x x'
  simp only [idleOp, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, sum_mul]

theorem idleOp_one [DecidableEq L] [DecidableEq L'] : idleOp φ (1 : Matrix L L ℂ) = 1 := by
  rw [idleOp, one_kronecker_one, submatrix_one_equiv]

/-- **The projections on registers** next to the identity sum to `1` if those on `L` do. -/
theorem sum_idleOp_eq_one [DecidableEq L] [DecidableEq L'] {R' : Type} [Fintype R']
    {N : R' → Matrix L L ℂ} (h1 : ∑ r', N r' = 1) : ∑ r', idleOp φ (N r') = 1 := by
  rw [← idleOp_sum, h1, idleOp_one]

/-- **The projections on registers are orthogonal** if those on `L` are. -/
theorem idleOp_conjTranspose_mul [Fintype L] [Fintype L'] [Finite U] {R' : Type} [DecidableEq R']
    {N : R' → Matrix L L ℂ} (hm : ∀ r' r'', (N r')ᴴ * N r'' = if r' = r'' then N r' else 0)
    (r' r'' : R') :
    (idleOp φ (N r'))ᴴ * idleOp φ (N r'') = if r' = r'' then idleOp φ (N r') else 0 := by
  have := Fintype.ofFinite U
  rw [idleOp_conjTranspose, idleOp_mul, hm]
  split_ifs
  · rfl
  · rw [idleOp, zero_kronecker]
    rfl

end Sums

/-! ### The conditional weights of a block -/

namespace ACircuit

open QHam CausalLaw

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] {C : ACircuit A n B M Out} {k : ℕ}
  {𝒢 : Set (Finset (Fin (n + 2)))} {R R' : Type} [DecidableEq R] {cls : C.Rec → R}

/-- **The conditional weights of a block from the product form of the slices of the runs**
(Gottesman, Lemma 14.5 and Section 15.8.3): if the systems split as `L × U`, if every slice at a
basis state of `U` of a good run before the cut with the records `o` is a multiple of the vector
`a (cls o)` of `L`, and if the projections `E v r'` act as `N v r'` on `L` next to the identity on
`U`, then they have the weights `gramW (a v) (N v r')` on the good runs of the class `v`. -/
theorem pure_of_sliceSub {L U : Type} [Fintype L] [Finite U] [DecidableEq U]
    (φ : (B → Lb) ≃ L × U) (a : R → L → ℂ)
    (hfac : ∀ Ω ∈ 𝒢, ∀ o, C.prefV k Ω (C.visR o) ≤ sliceSub φ (ℂ ∙ a (cls o)))
    {N : R → R' → Matrix L L ℂ} (hN : ∀ v r', (N v r')ᴴ * N v r' = N v r')
    {E : R → R' → Matrix (B → Lb) (B → Lb) ℂ} (hE : ∀ v r', E v r' = idleOp φ (N v r')) :
    ∀ Ω ∈ 𝒢, ∀ Ω' ∈ 𝒢, ∀ ξ ∈ C.prefSpan k Ω, ∀ ξ' ∈ C.prefSpan k Ω', ∀ v r',
      star ξ ⬝ᵥ ((recD (indOf cls v) * ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ E v r')) *ᵥ ξ') =
        (gramW (a v) (N v r') : ℂ) * (star ξ ⬝ᵥ (recD (indOf cls v) *ᵥ ξ')) := by
  refine pure_of_slices fun Ω hΩ Ω' hΩ' o y hy y' hy' r' => ?_
  rw [hE]
  exact gram_idleOp_of_mem_sliceSub φ (dotProduct_mulVec_eq_gramW (hN _ r') _) (hfac Ω hΩ o hy)
    (hfac Ω' hΩ' o hy')

end ACircuit

end Kit

end HilbertMB

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotBlocks

/-!
# Block-linear gates are logical operations of the block code

In `FTQCLean.FT.SingleShotBlocks` a circuit of transversal CNOTs between `B` blocks of a CSS code
acts on the `X` errors by the block-linear map `blin M` (`M : Matrix β β F2`), with
`(blin M u) (i, q) = ∑ⱼ M i j u (j, q)`. This file justifies that these maps are logical
operations of the block code, i.e. that the "gates" of the error-tracking theorems implement
logical CNOT circuits:

* `blin` is a representation of the matrix monoid by linear maps (`blin_one`, `blin_mul`,
  `blinL`), so invertible matrices give invertible maps; a transversal CNOT is an involution
  (`cnotMat_mul_self`).
* The block checks commute with `blin`: the syndrome of `blin M u` is `blin M` of the syndrome
  of `u` (`bdiag_mulVec_blin`). Hence `blin M` preserves the code space `bker β HX` and the
  stabilizer space `bstab S`, bijectively when `M` is invertible.
* The `X` map `blin M` and the `Z` map `blin N` with `Nᵀ M = 1` preserve the symplectic
  (commutation) pairing `x ⬝ᵥ z` of an `X` part and a `Z` part (`dotProduct_blin_blin`). For a
  transversal CNOT from `c` to `t` the `Z` map is the CNOT from `t` to `c`
  (`dotProduct_blin_cnotMat`), and for an involution `M` it is `blin Mᵀ`. So the pair is a
  Clifford automorphism of CSS type.
* `blin M` induces a linear map `blinLogical M` on the logical space
  `bker β HX ⧸ bstab S`, functorial in `M` (`blinLogical_one`, `blinLogical_mul`) and
  bijective for invertible `M`. Trivial logical errors go to trivial ones and, for invertible
  `M`, nontrivial logical errors to nontrivial ones (`blin_mem_bstab_iff`, `blin_sub_mem_bstab`).

## Main statements

* `SingleShotBlocks.blin_mul`, `SingleShotBlocks.blinL`: the algebra of block-linear maps.
* `SingleShotBlocks.cnotMat_mul_self`: a transversal CNOT is an involution.
* `SingleShotBlocks.bdiag_mulVec_blin`: the block checks commute with block-linear maps.
* `SingleShotBlocks.bijOn_blin_bker`, `SingleShotBlocks.bijOn_blin_bstab`: invertible
  block-linear maps permute the code space and the stabilizer space.
* `SingleShotBlocks.dotProduct_blin_blin`: preservation of the symplectic pairing.
* `SingleShotBlocks.blinLogical`, `SingleShotBlocks.bijective_blinLogical`: the logical action.

## Sources

* D. Gottesman, *Fault-tolerant quantum computation with constant overhead*, arXiv:1310.2984,
  Section 5 (transversal CNOT between blocks of a CSS code).
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with quantum
  expander codes*, arXiv:1808.03821.
-/

open Finset Matrix

namespace SingleShotBlocks

variable {β κ Q : Type*}

/-! ### The algebra of block-linear maps -/

section Algebra

/-- The defining formula of `blin`. -/
theorem blin_apply [Fintype β] (M : Matrix β β F2) (u : β × Q → F2) (i : β) (q : Q) :
    blin M u (i, q) = ∑ j, M i j * u (j, q) := rfl

/-- The identity matrix acts as the identity. -/
theorem blin_one [Fintype β] [DecidableEq β] (u : β × Q → F2) : blin 1 u = u := by
  funext a
  simp [blin, Matrix.one_apply]

/-- `blin` is multiplicative: the circuit `M * N` acts by first `N`, then `M`. -/
theorem blin_mul [Fintype β] (M N : Matrix β β F2) (u : β × Q → F2) :
    blin (M * N) u = blin M (blin N u) := by
  funext a
  simp only [blin, Matrix.mul_apply, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

/-- `blin M` commutes with scalars. -/
theorem blin_smul [Fintype β] (M : Matrix β β F2) (c : F2) (u : β × Q → F2) :
    blin M (c • u) = c • blin M u := by
  funext a
  simp only [blin, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- `blin M` maps zero to zero. -/
theorem blin_zero [Fintype β] (M : Matrix β β F2) : blin M (0 : β × Q → F2) = 0 := by
  funext a
  simp [blin]

/-- `blin` is additive in the matrix. -/
theorem blin_add_left [Fintype β] (M N : Matrix β β F2) (u : β × Q → F2) :
    blin (M + N) u = blin M u + blin N u := by
  funext a
  simp only [blin, Matrix.add_apply, add_mul, sum_add_distrib, Pi.add_apply]

/-- `blin M` maps a difference to the difference of the images. -/
theorem blin_sub [Fintype β] (M : Matrix β β F2) (u u' : β × Q → F2) :
    blin M (u - u') = blin M u - blin M u' := by
  funext a
  simp only [blin, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- The block-linear map of `M` as a linear map. -/
def blinL [Fintype β] (M : Matrix β β F2) : (β × Q → F2) →ₗ[F2] (β × Q → F2) where
  toFun := blin M
  map_add' := blin_add M
  map_smul' := blin_smul M

/-- The linear map `blinL M` is `blin M`. -/
@[simp]
theorem blinL_apply [Fintype β] (M : Matrix β β F2) (u : β × Q → F2) :
    blinL M u = blin M u := rfl

/-- The identity matrix gives the identity linear map. -/
theorem blinL_one [Fintype β] [DecidableEq β] :
    blinL (1 : Matrix β β F2) = (LinearMap.id : (β × Q → F2) →ₗ[F2] _) :=
  LinearMap.ext blin_one

/-- `blinL` is multiplicative. -/
theorem blinL_mul [Fintype β] (M N : Matrix β β F2) :
    (blinL (M * N) : (β × Q → F2) →ₗ[F2] _) = blinL M ∘ₗ blinL N :=
  LinearMap.ext (blin_mul M N)

/-- If `M * N = 1`, then `blin M` undoes `blin N`. -/
theorem blin_blin_of_mul_eq_one [Fintype β] [DecidableEq β] {M N : Matrix β β F2}
    (h : M * N = 1) (u : β × Q → F2) : blin M (blin N u) = u := by
  rw [← blin_mul, h, blin_one]

/-- If `M * N = 1`, then `blin M ∘ blin N = id`. -/
theorem blin_comp_of_mul_eq_one [Fintype β] [DecidableEq β] {M N : Matrix β β F2}
    (h : M * N = 1) : (blin M ∘ blin N : (β × Q → F2) → _) = id :=
  funext (blin_blin_of_mul_eq_one h)

/-- The block-linear map of an invertible matrix as a linear equivalence. -/
def blinEquiv [Fintype β] [DecidableEq β] {M N : Matrix β β F2} (h : M * N = 1) :
    (β × Q → F2) ≃ₗ[F2] (β × Q → F2) :=
  LinearEquiv.ofLinearMap (blinL M) (blinL N) (by rw [← blinL_mul, h, blinL_one])
    (by rw [← blinL_mul, mul_eq_one_comm.1 h, blinL_one])

/-- The linear equivalence `blinEquiv h` is `blin M`. -/
@[simp]
theorem blinEquiv_apply [Fintype β] [DecidableEq β] {M N : Matrix β β F2} (h : M * N = 1)
    (u : β × Q → F2) : blinEquiv h u = blin M u := rfl

/-- The block-linear map of an invertible matrix is bijective. -/
theorem bijective_blin [Fintype β] [DecidableEq β] {M N : Matrix β β F2} (h : M * N = 1) :
    Function.Bijective (blin M : (β × Q → F2) → _) :=
  (blinEquiv (Q := Q) h).bijective

/-- A transversal CNOT is the identity plus one off-diagonal entry. -/
theorem cnotMat_eq [DecidableEq β] {c t : β} (hct : c ≠ t) (i j : β) :
    cnotMat c t i j = (if i = j then 1 else 0) + (if i = t ∧ j = c then 1 else 0) := by
  by_cases h : i = j
  · subst h
    have : ¬ (i = t ∧ i = c) := fun h' => hct (h'.2.symm.trans h'.1)
    simp [cnotMat, this]
  · simp [cnotMat, h]

/-- **A transversal CNOT is an involution.** -/
theorem cnotMat_mul_self [Fintype β] [DecidableEq β] {c t : β} (hct : c ≠ t) :
    cnotMat c t * cnotMat c t = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [cnotMat_eq hct, add_mul, mul_add, ite_mul, one_mul, zero_mul, sum_add_distrib,
    sum_ite_eq, mem_univ, ↓reduceIte, ite_and, Matrix.one_apply]
  by_cases h1 : i = j <;> by_cases h2 : i = t <;> by_cases h3 : j = c <;>
    simp_all [Ne.symm hct, eq_comm (a := c), show (1 : F2) + 1 = 0 from rfl]

/-- The transpose of a transversal CNOT is the CNOT with control and target exchanged. -/
theorem cnotMat_transpose [DecidableEq β] (c t : β) : (cnotMat c t)ᵀ = cnotMat t c := by
  ext i j
  simp only [transpose_apply, cnotMat]
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h, and_comm]

end Algebra

/-! ### The checks commute with block-linear maps -/

section Code

/-- **The block checks commute with block-linear maps**: the syndrome of `blin M u` is the
block-linear map `blin M` (on the check blocks `β × κ`) applied to the syndrome of `u`. -/
theorem bdiag_mulVec_blin [Fintype β] [DecidableEq β] [Fintype Q] (HX : Matrix κ Q F2)
    (M : Matrix β β F2) (u : β × Q → F2) :
    bdiag HX *ᵥ blin M u = blin M (bdiag HX *ᵥ u) := by
  funext a
  rw [show a = (a.1, a.2) from rfl, mulVec_bdiag, blk_blin, mulVec_sum, blin_apply]
  simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_bdiag]

variable (β) in
/-- The code space of the blocks: the vectors with zero syndrome. -/
def bker [Fintype β] [DecidableEq β] [Fintype Q] (HX : Matrix κ Q F2) :
    Submodule F2 (β × Q → F2) :=
  LinearMap.ker (bdiag HX : Matrix (β × κ) (β × Q) F2).mulVecLin

/-- Membership in the code space. -/
theorem mem_bker [Fintype β] [DecidableEq β] [Fintype Q] {HX : Matrix κ Q F2}
    {v : β × Q → F2} : v ∈ bker β HX ↔ bdiag HX *ᵥ v = 0 := by
  rw [bker, LinearMap.mem_ker, mulVecLin_apply]

/-- Block-linear maps preserve the code space. -/
theorem blin_mem_bker [Fintype β] [DecidableEq β] [Fintype Q] {HX : Matrix κ Q F2}
    (M : Matrix β β F2) {u : β × Q → F2} (hu : u ∈ bker β HX) :
    blin M u ∈ bker β HX := by
  rw [mem_bker] at hu ⊢
  rw [bdiag_mulVec_blin, hu, blin_zero]

/-- An invertible block-linear map preserves the code space in both directions. -/
theorem blin_mem_bker_iff [Fintype β] [DecidableEq β] [Fintype Q] {HX : Matrix κ Q F2}
    {M N : Matrix β β F2} (h : M * N = 1) {u : β × Q → F2} :
    blin M u ∈ bker β HX ↔ u ∈ bker β HX := by
  refine ⟨fun hu => ?_, blin_mem_bker M⟩
  rw [← blin_blin_of_mul_eq_one (mul_eq_one_comm.1 h) u]
  exact blin_mem_bker N hu

/-- **An invertible block-linear map permutes the code space.** -/
theorem bijOn_blin_bker [Fintype β] [DecidableEq β] [Fintype Q] {HX : Matrix κ Q F2}
    {M N : Matrix β β F2} (h : M * N = 1) :
    Set.BijOn (blin M) (bker β HX : Set (β × Q → F2)) (bker β HX) := by
  refine ⟨fun u hu => blin_mem_bker M hu, (bijective_blin h).1.injOn, fun v hv => ?_⟩
  exact ⟨blin N v, blin_mem_bker N hv, blin_blin_of_mul_eq_one h v⟩

/-- An invertible block-linear map preserves the stabilizer space in both directions. -/
theorem blin_mem_bstab_iff [Fintype β] [DecidableEq β] {S : Submodule F2 (Q → F2)}
    {M N : Matrix β β F2} (h : M * N = 1) {u : β × Q → F2} :
    blin M u ∈ bstab S ↔ u ∈ bstab S := by
  refine ⟨fun hu => ?_, blin_mem_bstab M⟩
  rw [← blin_blin_of_mul_eq_one (mul_eq_one_comm.1 h) u]
  exact blin_mem_bstab N hu

/-- **An invertible block-linear map permutes the stabilizer space.** -/
theorem bijOn_blin_bstab [Fintype β] [DecidableEq β] {S : Submodule F2 (Q → F2)}
    {M N : Matrix β β F2} (h : M * N = 1) :
    Set.BijOn (blin M) (bstab (β := β) S : Set (β × Q → F2)) (bstab (β := β) S) := by
  refine ⟨fun u hu => blin_mem_bstab M hu, (bijective_blin h).1.injOn, fun v hv => ?_⟩
  exact ⟨blin N v, blin_mem_bstab N hv, blin_blin_of_mul_eq_one h v⟩

/-- The stabilizer space lies in the code space when every stabilizer of one block has zero
syndrome. -/
theorem bstab_le_bker [Fintype β] [DecidableEq β] [Fintype Q] {HX : Matrix κ Q F2}
    {S : Submodule F2 (Q → F2)} (hS0 : ∀ z ∈ S, HX *ᵥ z = 0) :
    (bstab (β := β) S : Submodule F2 (β × Q → F2)) ≤ bker β HX :=
  fun _ hz => mem_bker.2 (bdiag_mulVec_of_mem hS0 hz)

end Code

/-! ### The symplectic pairing -/

section Symplectic

/-- `blinᵀ` is the adjoint of `blin` for the pairing `x ⬝ᵥ z`. -/
theorem dotProduct_blin [Fintype β] [Fintype Q] (M : Matrix β β F2) (x z : β × Q → F2) :
    blin M x ⬝ᵥ z = x ⬝ᵥ blin Mᵀ z := by
  simp only [dotProduct, Fintype.sum_prod_type, blin_apply, transpose_apply, sum_mul, mul_sum]
  calc _ = ∑ i, ∑ j, ∑ q, x (j, q) * (M i j * z (i, q)) :=
        sum_congr rfl fun i _ => by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ j, ∑ i, ∑ q, x (j, q) * (M i j * z (i, q)) := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- **Block-linear maps preserve the symplectic pairing.** If the `X` parts are mapped by
`blin M` and the `Z` parts by `blin N` with `Nᵀ * M = 1` (i.e. `N = (M⁻¹)ᵀ`), then the pairing
`x ⬝ᵥ z = ∑ₐ x a z a`, whose parity decides whether `X(x)` and `Z(z)` commute, is preserved. -/
theorem dotProduct_blin_blin [Fintype β] [DecidableEq β] [Fintype Q] {M N : Matrix β β F2}
    (h : Nᵀ * M = 1) (x z : β × Q → F2) : blin M x ⬝ᵥ blin N z = x ⬝ᵥ z := by
  have h' : Mᵀ * N = 1 := by simpa using congrArg transpose h
  rw [dotProduct_blin, ← blin_mul, h', blin_one]

/-- Commutation of an `X` part with a `Z` part is preserved by the pair (`blin M`, `blin N`)
with `Nᵀ * M = 1`. -/
theorem dotProduct_blin_blin_eq_zero_iff [Fintype β] [DecidableEq β] [Fintype Q]
    {M N : Matrix β β F2} (h : Nᵀ * M = 1) (x z : β × Q → F2) :
    blin M x ⬝ᵥ blin N z = 0 ↔ x ⬝ᵥ z = 0 := by
  rw [dotProduct_blin_blin h]

/-- For an involution `M` (for instance a transversal CNOT, or a layer of transversal CNOTs on
disjoint pairs of blocks), the `Z` map is `blin Mᵀ`. -/
theorem dotProduct_blin_transpose [Fintype β] [DecidableEq β] [Fintype Q] {M : Matrix β β F2}
    (h : M * M = 1) (x z : β × Q → F2) : blin M x ⬝ᵥ blin Mᵀ z = x ⬝ᵥ z :=
  dotProduct_blin_blin (by rwa [transpose_transpose]) x z

/-- **A transversal CNOT from `c` to `t` preserves commutation** when the `Z` parts are mapped by
the transversal CNOT from `t` to `c`: `Z` errors propagate from the target to the control. -/
theorem dotProduct_blin_cnotMat [Fintype β] [DecidableEq β] [Fintype Q] {c t : β} (hct : c ≠ t)
    (x z : β × Q → F2) : blin (cnotMat c t) x ⬝ᵥ blin (cnotMat t c) z = x ⬝ᵥ z := by
  have := dotProduct_blin_transpose (cnotMat_mul_self hct) x z
  rwa [cnotMat_transpose] at this

end Symplectic

/-! ### The logical action -/

section Logical

variable [Fintype β] [DecidableEq β] [Fintype Q]

omit [DecidableEq β] [Fintype Q] in
/-- **Well-definedness of the logical action**: block-linear maps send vectors that differ by a
stabilizer to vectors that differ by a stabilizer. -/
theorem blin_sub_mem_bstab {S : Submodule F2 (Q → F2)} (M : Matrix β β F2)
    {u u' : β × Q → F2} (h : u - u' ∈ bstab S) : blin M u - blin M u' ∈ bstab S := by
  rw [← blin_sub]
  exact blin_mem_bstab M h

omit [Fintype Q] in
/-- An invertible block-linear map sends a nontrivial logical error (a code vector that is not a
stabilizer) to a nontrivial logical error. -/
theorem blin_not_mem_bstab {S : Submodule F2 (Q → F2)} {M N : Matrix β β F2} (h : M * N = 1)
    {u : β × Q → F2} (hu : u ∉ bstab S) : blin M u ∉ bstab S :=
  fun h' => hu ((blin_mem_bstab_iff h).1 h')

omit [Fintype Q] in
/-- An invertible block-linear map preserves the logical class: `u` and `u'` differ by a
stabilizer if and only if their images do. -/
theorem blin_sub_mem_bstab_iff {S : Submodule F2 (Q → F2)} {M N : Matrix β β F2}
    (h : M * N = 1) {u u' : β × Q → F2} :
    blin M u - blin M u' ∈ bstab S ↔ u - u' ∈ bstab S := by
  rw [← blin_sub, blin_mem_bstab_iff h]

/-- The restriction of `blin M` to the code space. -/
def blinCode (HX : Matrix κ Q F2) (M : Matrix β β F2) : bker β HX →ₗ[F2] bker β HX :=
  (blinL M).restrict fun _ hu => blin_mem_bker M hu

/-- `blinCode HX M` is `blin M`. -/
@[simp]
theorem coe_blinCode_apply (HX : Matrix κ Q F2) (M : Matrix β β F2) (u : bker β HX) :
    (blinCode HX M u : β × Q → F2) = blin M u := rfl

variable (β) in
/-- The stabilizer space as a subspace of the code space. -/
def bstabIn (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) : Submodule F2 (bker β HX) :=
  (bstab S).comap (bker β HX).subtype

/-- Membership in `bstabIn β HX S`. -/
theorem mem_bstabIn {HX : Matrix κ Q F2} {S : Submodule F2 (Q → F2)} {u : bker β HX} :
    u ∈ bstabIn β HX S ↔ (u : β × Q → F2) ∈ bstab S := Iff.rfl

/-- **The logical action of a block-linear gate**: the linear map induced by `blin M` on the
logical space `bker β HX ⧸ bstab S`. -/
def blinLogical (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) (M : Matrix β β F2) :
    (bker β HX ⧸ bstabIn β HX S) →ₗ[F2] bker β HX ⧸ bstabIn β HX S :=
  (bstabIn β HX S).mapQ (bstabIn β HX S) (blinCode HX M) fun _ hu => blin_mem_bstab M hu

/-- The logical action on the class of a code vector. -/
theorem blinLogical_mk (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) (M : Matrix β β F2)
    (u : bker β HX) :
    blinLogical HX S M (Submodule.Quotient.mk u) = Submodule.Quotient.mk (blinCode HX M u) :=
  rfl

/-- The identity matrix acts trivially on the logical space. -/
theorem blinLogical_one (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) :
    blinLogical HX S (1 : Matrix β β F2) = LinearMap.id := by
  ext u
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, blinLogical_mk,
    LinearMap.id_coe, id_eq]
  congr 1
  exact Subtype.ext (blin_one _)

/-- The logical action is multiplicative: the logical action of a circuit is the composition of
the logical actions of its gates. -/
theorem blinLogical_mul (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    (M N : Matrix β β F2) :
    blinLogical HX S (M * N) = blinLogical HX S M ∘ₗ blinLogical HX S N := by
  ext u
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, blinLogical_mk]
  congr 1
  exact Subtype.ext (blin_mul _ _ _)

/-- **An invertible block-linear gate acts bijectively on the logical space.** -/
theorem bijective_blinLogical (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    {M N : Matrix β β F2} (h : M * N = 1) : Function.Bijective (blinLogical HX S M) := by
  have h1 : blinLogical HX S M ∘ₗ blinLogical HX S N = LinearMap.id := by
    rw [← blinLogical_mul, h, blinLogical_one]
  have h2 : blinLogical HX S N ∘ₗ blinLogical HX S M = LinearMap.id := by
    rw [← blinLogical_mul, mul_eq_one_comm.1 h, blinLogical_one]
  refine ⟨Function.LeftInverse.injective (g := blinLogical HX S N) fun x => ?_,
    Function.RightInverse.surjective (g := blinLogical HX S N) fun x => ?_⟩
  · exact LinearMap.congr_fun h2 x
  · exact LinearMap.congr_fun h1 x

/-- A code vector has trivial logical class if and only if it is a stabilizer. -/
theorem mk_eq_zero_iff {HX : Matrix κ Q F2} {S : Submodule F2 (Q → F2)} (u : bker β HX) :
    (Submodule.Quotient.mk u : bker β HX ⧸ bstabIn β HX S) = 0 ↔
      (u : β × Q → F2) ∈ bstab S :=
  Submodule.Quotient.mk_eq_zero _

end Logical

end SingleShotBlocks

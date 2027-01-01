/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.BlocksLogical
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# The logical space of several blocks and the logical action of block-linear gates

`FTQCLean.FT.ConstantOverhead.SingleShot.BlocksLogical` defines the logical space
`bker β HX ⧸ bstabIn β HX S` of `B` blocks of a CSS code (indexed by `β`) and the logical action
`blinLogical HX S M` of a block-linear gate `blin M`. This file identifies both concretely:

* The code space of the blocks is the product of the code spaces of the single blocks
  (`bkerEquiv`, `v ↦ fun i => blk v i`), since the check matrix `bdiag HX` is block diagonal.
* Under this identification the stabilizer space `bstabIn β HX S` is the product of the
  stabilizer spaces `stabIn HX S` of the single blocks (`map_bstabIn_bkerEquiv`).
* Hence the logical space of the blocks is the product of `B` copies of the logical space of one
  block (`bLogicalEquiv`), and it has dimension `B * k` if one block encodes `k` logical qubits
  (`finrank_bLogical`).
* Under this identification the logical action of `blin M` is the matrix `M` acting on
  `β`-indexed tuples of logical classes, i.e. `M ⊗ id` (`bLogicalEquiv_blinLogical`). So a
  circuit of transversal CNOTs between blocks implements the same CNOT circuit on the encoded
  qubits, independently in each of the `k` logical positions of a block.

## Main statements

* `SingleShotBlocks.bkerEquiv`: the code space of the blocks is a product.
* `SingleShotBlocks.map_bstabIn_bkerEquiv`: the stabilizer space of the blocks is a product.
* `SingleShotBlocks.bLogicalEquiv`: the logical space of the blocks is a product.
* `SingleShotBlocks.bLogicalEquiv_blinLogical`, `SingleShotBlocks.bLogicalEquiv_comp_blinLogical`:
  the logical action of `blin M` is `M ⊗ id`.
* `SingleShotBlocks.finrank_bLogical`: the logical dimension of the blocks.

## Sources

* D. Gottesman, *Fault-tolerant quantum computation with constant overhead*, arXiv:1310.2984,
  Section 5 (transversal CNOT between blocks of a CSS code).
-/

open Finset Matrix

namespace SingleShotBlocks

variable {β κ Q : Type*} [Fintype β] [DecidableEq β] [Fintype Q]

/-! ### The code space and the stabilizer space of one block -/

/-- The stabilizer space of one block as a subspace of its code space `ker HX`. -/
def stabIn (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) :
    Submodule F2 (LinearMap.ker HX.mulVecLin) :=
  S.comap (LinearMap.ker HX.mulVecLin).subtype

omit [Fintype β] [DecidableEq β] in
/-- Membership in `stabIn HX S`. -/
theorem mem_stabIn {HX : Matrix κ Q F2} {S : Submodule F2 (Q → F2)}
    {z : LinearMap.ker HX.mulVecLin} : z ∈ stabIn HX S ↔ (z : Q → F2) ∈ S := Iff.rfl

/-! ### The block decomposition of the code space -/

variable (β) in
/-- **The code space of the blocks is the product of the code spaces of the blocks**: a code
vector `v` of the blocks corresponds to the family of its blocks `blk v i`, each of which has
zero syndrome since the check matrix `bdiag HX` is block diagonal. -/
def bkerEquiv (HX : Matrix κ Q F2) :
    bker β HX ≃ₗ[F2] (β → LinearMap.ker HX.mulVecLin) where
  toFun v i := ⟨blk v i, by
    rw [LinearMap.mem_ker, mulVecLin_apply, ← blk_mulVec_bdiag, mem_bker.1 v.property]
    rfl⟩
  invFun f := ⟨fun a => (f a.1 : Q → F2) a.2, by
    rw [mem_bker]
    funext a
    rw [show a = (a.1, a.2) from rfl, mulVec_bdiag]
    exact congrFun (LinearMap.mem_ker.1 (f a.1).property) a.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The block `i` of `bkerEquiv β HX v` is the block `blk v i`. -/
@[simp]
theorem coe_bkerEquiv_apply (HX : Matrix κ Q F2) (v : bker β HX) (i : β) :
    (bkerEquiv β HX v i : Q → F2) = blk v i := rfl

/-- The inverse of `bkerEquiv` reassembles the blocks. -/
@[simp]
theorem coe_bkerEquiv_symm_apply (HX : Matrix κ Q F2) (f : β → LinearMap.ker HX.mulVecLin)
    (a : β × Q) : ((bkerEquiv β HX).symm f : β × Q → F2) a = (f a.1 : Q → F2) a.2 := rfl

/-- **The stabilizer space of the blocks is the product of the stabilizer spaces of the blocks**:
under the block decomposition `bkerEquiv`, `bstabIn β HX S` is `stabIn HX S` in every block. -/
theorem map_bstabIn_bkerEquiv (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) :
    (bstabIn β HX S).map (bkerEquiv β HX).toLinearMap =
      Submodule.pi Set.univ fun _ => stabIn HX S := by
  ext f
  rw [Submodule.mem_map_equiv, Submodule.mem_pi, mem_bstabIn, mem_bstab]
  exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩

/-! ### The block decomposition of the logical space -/

variable (β) in
/-- **The logical space of the blocks is the product of the logical spaces of the blocks**:
`bker β HX ⧸ bstab S ≃ β → (ker HX ⧸ S)`. -/
def bLogicalEquiv (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) :
    (bker β HX ⧸ bstabIn β HX S) ≃ₗ[F2] (β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) :=
  (Submodule.Quotient.equiv _ _ (bkerEquiv β HX) (map_bstabIn_bkerEquiv HX S)).trans
    (Submodule.quotientPi fun _ => stabIn HX S)

/-- The block decomposition of the logical class of a code vector `v` is the family of the
logical classes of its blocks. -/
@[simp]
theorem bLogicalEquiv_mk (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) (v : bker β HX) :
    bLogicalEquiv β HX S (Submodule.Quotient.mk v) =
      fun i => Submodule.Quotient.mk (bkerEquiv β HX v i) := rfl

/-! ### The logical action of block-linear gates -/

variable (κ Q) in
/-- The matrix `M` acting on `β`-indexed tuples of logical classes of one block,
`f ↦ fun i => ∑ j, M i j • f j`, i.e. the logical operator `M ⊗ id`. -/
def matLogical (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) (M : Matrix β β F2) :
    (β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) →ₗ[F2]
      (β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) where
  toFun f i := ∑ j, M i j • f j
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, smul_sum, RingHom.id_apply]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

omit [DecidableEq β] in
/-- The defining formula of `matLogical`. -/
theorem matLogical_apply (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) (M : Matrix β β F2)
    (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) (i : β) :
    matLogical κ Q HX S M f i = ∑ j, M i j • f j := rfl

/-- **The logical action of a block-linear gate is `M ⊗ id`**: under the block decomposition
of the logical space, the logical action `blinLogical HX S M` of `blin M` sends a tuple `f` of
logical classes of the blocks to `fun i => ∑ j, M i j • f j`. -/
theorem bLogicalEquiv_blinLogical (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    (M : Matrix β β F2) (x : bker β HX ⧸ bstabIn β HX S) (i : β) :
    bLogicalEquiv β HX S (blinLogical HX S M x) i = ∑ j, M i j • bLogicalEquiv β HX S x j := by
  induction x using Submodule.Quotient.induction_on with | _ u
  change (stabIn HX S).mkQ (bkerEquiv β HX (blinCode HX M u) i) =
    ∑ j, M i j • (stabIn HX S).mkQ (bkerEquiv β HX u j)
  simp_rw [← LinearMap.map_smul, ← map_sum]
  congr 1
  apply Subtype.ext
  simp only [coe_bkerEquiv_apply, coe_blinCode_apply, blk_blin, Submodule.coe_sum,
    Submodule.coe_smul]

/-- **The logical action of a block-linear gate as a commuting square**:
`bLogicalEquiv ∘ blinLogical HX S M = matLogical M ∘ bLogicalEquiv`. -/
theorem bLogicalEquiv_comp_blinLogical (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    (M : Matrix β β F2) :
    (bLogicalEquiv β HX S : _ →ₗ[F2] _) ∘ₗ blinLogical HX S M =
      matLogical κ Q HX S M ∘ₗ (bLogicalEquiv β HX S : _ →ₗ[F2] _) := by
  refine LinearMap.ext fun x => funext fun i => ?_
  exact bLogicalEquiv_blinLogical HX S M x i

/-- The logical action of a block-linear gate is conjugate to `matLogical M`:
`blinLogical HX S M = bLogicalEquiv⁻¹ ∘ matLogical M ∘ bLogicalEquiv`. -/
theorem blinLogical_eq_conj (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    (M : Matrix β β F2) :
    blinLogical HX S M = (bLogicalEquiv β HX S).symm.toLinearMap ∘ₗ
      matLogical κ Q HX S M ∘ₗ (bLogicalEquiv β HX S).toLinearMap := by
  rw [← bLogicalEquiv_comp_blinLogical, ← LinearMap.comp_assoc,
    LinearEquiv.symm_comp, LinearMap.id_comp]

/-! ### The logical dimension -/

/-- **The logical dimension of the blocks**: if one block encodes `k` logical qubits, then `B`
blocks encode `B * k` logical qubits. -/
theorem finrank_bLogical (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) {k : ℕ}
    (hk : Module.finrank F2 (LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) = k) :
    Module.finrank F2 (bker β HX ⧸ bstabIn β HX S) = Fintype.card β * k := by
  rw [(bLogicalEquiv β HX S).finrank_eq, Module.finrank_pi_fintype, hk, sum_const, card_univ,
    smul_eq_mul]

end SingleShotBlocks

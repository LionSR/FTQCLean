/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.BlocksLogicalDecomp
import FTQCLean.FT.ConstantOverhead.HGP.Teleportation.Teleport

/-!
# The logical action of CNOT layers, resets and teleportation moves

`FTQCLean.FT.ConstantOverhead.HGP.Teleportation.Teleport` writes the elementary steps of gate
teleportation in Gottesman's block architecture as block-linear gates: layers of transversal CNOTs
`cnotLayerMat P` and resets `resetSetMat I`.
`FTQCLean.FT.ConstantOverhead.SingleShot.BlocksLogicalDecomp` identifies the logical space of `B`
blocks with the product `β → (ker HX ⧸ stabIn HX S)` of the logical spaces of the single blocks,
under which the logical action `blinLogical HX S M` of a block-linear gate becomes the matrix `M`
acting on tuples of logical classes (`matLogical`). This file computes these actions for the
teleportation steps:

* A CNOT layer acts on the logical `X` classes as the logical CNOT on each of its pairs: the
  class of each control is added to its target, the other blocks are unchanged
  (`matLogical_cnotLayerMat_target`, `matLogical_cnotLayerMat_ne`).
* On the `Z` classes (the same statements applied to the `Z` checks and the `Z` stabilizers) the
  layer acts by its transpose, the layer with controls and targets swapped: the `Z` class of each
  target is added to its control (`matLogical_cnotLayerMat_transpose_ctrl`). The pair
  (`M` on `X`, `Mᵀ` on `Z`) preserves the symplectic pairing (`dotProduct_blin_cnotLayerMat`).
* A reset block holds the trivial logical class, i.e. a fresh `|0…0⟩_L` in the `X` picture
  (`matLogical_resetSetMat`).
* **Teleportation move**: a CNOT `x → y` into a fresh block `y` (trivial logical class),
  followed by the reset of `x`, moves the logical `X` data of `x` into `y` and leaves `x` fresh
  (`matLogical_teleport`, `bLogicalEquiv_blinLogical_teleMat`). A layer of such moves out of the
  controls of a CNOT layer into fresh targets moves the data of every control into its target
  (`matLogical_teleportLayer_target`).

## Main statements

* `SingleShotBlocks.matLogical_mul`, `SingleShotBlocks.bLogicalEquiv_blinLogical_eq`.
* `SingleShotBlocks.matLogical_cnotLayerMat_target`, `SingleShotBlocks.matLogical_cnotLayerMat_ne`,
  `SingleShotBlocks.matLogical_cnotMat_target`, `SingleShotBlocks.matLogical_cnotMat_ne`.
* `SingleShotBlocks.matLogical_cnotLayerMat_transpose_ctrl`,
  `SingleShotBlocks.matLogical_cnotLayerMat_transpose_ne`,
  `SingleShotBlocks.dotProduct_blin_cnotLayerMat`.
* `SingleShotBlocks.matLogical_resetSetMat`.
* `SingleShotBlocks.matLogical_teleport`, `SingleShotBlocks.matLogical_teleMat`,
  `SingleShotBlocks.bLogicalEquiv_blinLogical_teleport`,
  `SingleShotBlocks.bLogicalEquiv_blinLogical_teleMat`.
* `SingleShotBlocks.matLogical_teleportLayer_target`,
  `SingleShotBlocks.matLogical_teleportLayer_ctrl`, `SingleShotBlocks.matLogical_teleportLayer_ne`,
  `SingleShotBlocks.bLogicalEquiv_blinLogical_teleportLayer_target`.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5–6;
* D. Gottesman, I. L. Chuang, *Demonstrating the viability of universal quantum computation
  using teleportation and single-qubit operations*, Nature 402, 390–393 (1999),
  arXiv:quant-ph/9908010 (gate teleportation).
-/

open Finset Matrix

namespace SingleShotBlocks

variable {β κ Q : Type*} [Fintype β] [DecidableEq β] [Fintype Q]

/-! ### Generalities on `matLogical` -/

omit [DecidableEq β] in
/-- `matLogical` is multiplicative: the circuit `M * N` acts on tuples of logical classes by
first `N`, then `M`. -/
theorem matLogical_mul (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) (M N : Matrix β β F2) :
    matLogical κ Q HX S (M * N) = matLogical κ Q HX S M ∘ₗ matLogical κ Q HX S N := by
  refine LinearMap.ext fun f => funext fun i => ?_
  simp only [LinearMap.comp_apply, matLogical_apply, Matrix.mul_apply, sum_smul, smul_sum,
    smul_smul]
  exact sum_comm

/-- The logical action of `blin M` in the product picture, as an equality of tuples:
`bLogicalEquiv (blinLogical M v) = matLogical M (bLogicalEquiv v)`. -/
theorem bLogicalEquiv_blinLogical_eq (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    (M : Matrix β β F2) (v : bker β HX ⧸ bstabIn β HX S) :
    bLogicalEquiv β HX S (blinLogical HX S M v) = matLogical κ Q HX S M (bLogicalEquiv β HX S v) :=
  funext (bLogicalEquiv_blinLogical HX S M v)

/-! ### CNOT layers on the logical `X` classes -/

/-- **A CNOT layer is the logical CNOT on each pair**: for a pair `(c, t)` of the layer, the
logical class of the target becomes `f t + f c`. -/
theorem matLogical_cnotLayerMat_target (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    {P : Finset (β × β)} (hP : IsCnotLayer P) {c t : β} (h : (c, t) ∈ P)
    (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) :
    matLogical κ Q HX S (cnotLayerMat P) f t = f t + f c := by
  have htc : t ≠ c := Ne.symm (hP.1 _ h)
  rw [matLogical_apply, Fintype.sum_eq_add t c htc fun j hj => ?_]
  · simp [cnotLayerMat, htc, h]
  · have hjP : (j, t) ∉ P := fun h' => hj.2 (hP.ctrl_unique h' h)
    simp [cnotLayerMat, Ne.symm hj.1, hjP]

/-- A CNOT layer keeps the logical class of every block that is not a target. -/
theorem matLogical_cnotLayerMat_ne (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    {P : Finset (β × β)} {i : β} (hi : ∀ c, (c, i) ∉ P)
    (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) :
    matLogical κ Q HX S (cnotLayerMat P) f i = f i := by
  rw [matLogical_apply, Fintype.sum_eq_single i fun j hj => ?_]
  · simp [cnotLayerMat]
  · simp [cnotLayerMat, Ne.symm hj, hi]

/-- A transversal CNOT adds the logical class of the control to the target. -/
theorem matLogical_cnotMat_target (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) {c t : β}
    (hct : c ≠ t) (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) :
    matLogical κ Q HX S (cnotMat c t) f t = f t + f c := by
  rw [← cnotLayerMat_singleton]
  exact matLogical_cnotLayerMat_target HX S (isCnotLayer_singleton hct) (mem_singleton_self _) f

/-- A transversal CNOT keeps the logical class of every block other than the target. -/
theorem matLogical_cnotMat_ne (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) {c t i : β}
    (hi : i ≠ t) (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) :
    matLogical κ Q HX S (cnotMat c t) f i = f i := by
  rw [← cnotLayerMat_singleton]
  refine matLogical_cnotLayerMat_ne HX S (fun c' h => hi ?_) f
  exact congrArg Prod.snd (mem_singleton.1 h)

/-- **The logical action of a transversal CNOT layer on the blocks**: the logical `X` class of
each control is copied onto its target. -/
theorem bLogicalEquiv_blinLogical_cnotLayerMat_target (HX : Matrix κ Q F2)
    (S : Submodule F2 (Q → F2)) {P : Finset (β × β)} (hP : IsCnotLayer P) {c t : β}
    (h : (c, t) ∈ P) (v : bker β HX ⧸ bstabIn β HX S) :
    bLogicalEquiv β HX S (blinLogical HX S (cnotLayerMat P) v) t =
      bLogicalEquiv β HX S v t + bLogicalEquiv β HX S v c := by
  rw [bLogicalEquiv_blinLogical_eq]
  exact matLogical_cnotLayerMat_target HX S hP h _

/-- A transversal CNOT layer keeps the logical class of every block that is not a target. -/
theorem bLogicalEquiv_blinLogical_cnotLayerMat_ne (HX : Matrix κ Q F2)
    (S : Submodule F2 (Q → F2)) {P : Finset (β × β)} {i : β} (hi : ∀ c, (c, i) ∉ P)
    (v : bker β HX ⧸ bstabIn β HX S) :
    bLogicalEquiv β HX S (blinLogical HX S (cnotLayerMat P) v) i = bLogicalEquiv β HX S v i := by
  rw [bLogicalEquiv_blinLogical_eq]
  exact matLogical_cnotLayerMat_ne HX S hi _

/-! ### CNOT layers on the logical `Z` classes -/

/-- **The `Z` sector of a CNOT layer**: the `Z` logical classes (take for `HX` and `S` the `Z`
checks and the `Z` stabilizers) are transformed by the transposed layer, which adds the `Z`
class of each target to its control. -/
theorem matLogical_cnotLayerMat_transpose_ctrl (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    {P : Finset (β × β)} (hP : IsCnotLayer P) {c t : β} (h : (c, t) ∈ P)
    (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) :
    matLogical κ Q HX S (cnotLayerMat P)ᵀ f c = f c + f t := by
  rw [cnotLayerMat_transpose]
  exact matLogical_cnotLayerMat_target HX S hP.swap (mem_image_of_mem Prod.swap h) f

/-- The transposed layer keeps the `Z` class of every block that is not a control. -/
theorem matLogical_cnotLayerMat_transpose_ne (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    {P : Finset (β × β)} {i : β} (hi : ∀ t, (i, t) ∉ P)
    (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) :
    matLogical κ Q HX S (cnotLayerMat P)ᵀ f i = f i := by
  rw [cnotLayerMat_transpose]
  refine matLogical_cnotLayerMat_ne HX S (fun t h => ?_) f
  obtain ⟨e, he, he'⟩ := mem_image.1 h
  obtain ⟨a, b⟩ := e
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  exact hi _ he

/-- The `Z` classes under a transversal CNOT layer, on the blocks: the `Z` class of each target
is added to its control. -/
theorem bLogicalEquiv_blinLogical_cnotLayerMat_transpose_ctrl (HX : Matrix κ Q F2)
    (S : Submodule F2 (Q → F2)) {P : Finset (β × β)} (hP : IsCnotLayer P) {c t : β}
    (h : (c, t) ∈ P) (v : bker β HX ⧸ bstabIn β HX S) :
    bLogicalEquiv β HX S (blinLogical HX S (cnotLayerMat P)ᵀ v) c =
      bLogicalEquiv β HX S v c + bLogicalEquiv β HX S v t := by
  rw [bLogicalEquiv_blinLogical_eq]
  exact matLogical_cnotLayerMat_transpose_ctrl HX S hP h _

/-- **A CNOT layer preserves the symplectic pairing** when the `X` parts are mapped by the layer
and the `Z` parts by the layer with controls and targets swapped. -/
theorem dotProduct_blin_cnotLayerMat {P : Finset (β × β)} (hP : IsCnotLayer P)
    (x z : β × Q → F2) :
    blin (cnotLayerMat P) x ⬝ᵥ blin (cnotLayerMat (P.image Prod.swap)) z = x ⬝ᵥ z := by
  rw [← cnotLayerMat_transpose]
  exact dotProduct_blin_transpose (cnotLayerMat_mul_self hP) x z

/-! ### Resets -/

/-- **A reset block holds the trivial logical class**: after `resetSetMat I` the blocks of `I`
carry the logical class `0` (a fresh `|0…0⟩_L` in the `X` picture), the others are unchanged. -/
theorem matLogical_resetSetMat (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) (I : Finset β)
    (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) (i : β) :
    matLogical κ Q HX S (resetSetMat I) f i = if i ∈ I then 0 else f i := by
  rw [matLogical_apply, Fintype.sum_eq_single i fun j hj => ?_]
  · rw [resetSetMat, diagonal_apply_eq]
    split_ifs <;> simp
  · rw [resetSetMat, diagonal_apply_ne _ (Ne.symm hj), zero_smul]

/-- A reset of the blocks `I`, on the logical space of the blocks. -/
theorem bLogicalEquiv_blinLogical_resetSetMat (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    (I : Finset β) (v : bker β HX ⧸ bstabIn β HX S) (i : β) :
    bLogicalEquiv β HX S (blinLogical HX S (resetSetMat I) v) i =
      if i ∈ I then 0 else bLogicalEquiv β HX S v i := by
  rw [bLogicalEquiv_blinLogical_eq]
  exact matLogical_resetSetMat HX S I _ i

/-! ### Teleportation moves -/

/-- **The teleportation move**: a transversal CNOT `x → y` into a fresh block `y` (`f y = 0`),
followed by the reset of `x`, moves the logical `X` class of `x` into `y`, leaves `x` fresh and
keeps the other blocks. -/
theorem matLogical_teleport (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) {x y : β}
    (hxy : x ≠ y) (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) (hy : f y = 0) :
    matLogical κ Q HX S (resetSetMat {x}) (matLogical κ Q HX S (cnotMat x y) f) =
      fun i => if i = x then 0 else if i = y then f x else f i := by
  funext i
  rw [matLogical_resetSetMat]
  simp only [mem_singleton]
  split_ifs with hix hiy
  · rfl
  · subst hiy
    rw [matLogical_cnotMat_target HX S hxy, hy, zero_add]
  · exact matLogical_cnotMat_ne HX S hiy f

/-- The teleportation move as the single matrix `teleMat x y = resetSetMat {x} * cnotMat x y`. -/
theorem matLogical_teleMat (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) {x y : β}
    (hxy : x ≠ y) (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) (hy : f y = 0) :
    matLogical κ Q HX S (teleMat x y) f =
      fun i => if i = x then 0 else if i = y then f x else f i := by
  rw [teleMat, matLogical_mul, LinearMap.comp_apply]
  exact matLogical_teleport HX S hxy f hy

/-- **The teleportation move on the blocks**: the step sequence "CNOT `x → y`, then reset `x`"
sends a logical state whose block `y` is fresh to the state with the logical class of `x` in
block `y`, block `x` fresh, and the other blocks unchanged. -/
theorem bLogicalEquiv_blinLogical_teleport (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    {x y : β} (hxy : x ≠ y) (v : bker β HX ⧸ bstabIn β HX S)
    (hy : bLogicalEquiv β HX S v y = 0) :
    bLogicalEquiv β HX S (blinLogical HX S (resetSetMat {x}) (blinLogical HX S (cnotMat x y) v)) =
      fun i => if i = x then 0 else if i = y then bLogicalEquiv β HX S v x
        else bLogicalEquiv β HX S v i := by
  rw [bLogicalEquiv_blinLogical_eq, bLogicalEquiv_blinLogical_eq]
  exact matLogical_teleport HX S hxy _ hy

/-- The teleportation move on the blocks, through the merged step `teleMat x y`
(`blinLogical_mul`). -/
theorem bLogicalEquiv_blinLogical_teleMat (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    {x y : β} (hxy : x ≠ y) (v : bker β HX ⧸ bstabIn β HX S)
    (hy : bLogicalEquiv β HX S v y = 0) :
    bLogicalEquiv β HX S (blinLogical HX S (teleMat x y) v) =
      fun i => if i = x then 0 else if i = y then bLogicalEquiv β HX S v x
        else bLogicalEquiv β HX S v i := by
  rw [teleMat, blinLogical_mul, LinearMap.comp_apply]
  exact bLogicalEquiv_blinLogical_teleport HX S hxy v hy

/-! ### Layers of teleportation moves -/

omit [Fintype β] in
/-- In a layer, a target is not a control. -/
theorem IsCnotLayer.not_mem_image_fst {P : Finset (β × β)} (hP : IsCnotLayer P) {c t : β}
    (h : (c, t) ∈ P) : t ∉ P.image Prod.fst := by
  intro ht
  obtain ⟨⟨a, b⟩, he, rfl⟩ := mem_image.1 ht
  exact hP.not_mem_of_ctrl he c h

/-- **A layer of teleportation moves**: after a CNOT layer `P` followed by the reset of all its
controls, a fresh target (`f t = 0`) holds the logical class of its control. -/
theorem matLogical_teleportLayer_target (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    {P : Finset (β × β)} (hP : IsCnotLayer P) {c t : β} (h : (c, t) ∈ P)
    (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) (ht : f t = 0) :
    matLogical κ Q HX S (resetSetMat (P.image Prod.fst)) (matLogical κ Q HX S (cnotLayerMat P) f)
      t = f c := by
  rw [matLogical_resetSetMat]
  simp only [hP.not_mem_image_fst h, ↓reduceIte]
  rw [matLogical_cnotLayerMat_target HX S hP h, ht, zero_add]

/-- After a layer of teleportation moves every control is fresh. -/
theorem matLogical_teleportLayer_ctrl (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    {P : Finset (β × β)} {c t : β} (h : (c, t) ∈ P)
    (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) :
    matLogical κ Q HX S (resetSetMat (P.image Prod.fst)) (matLogical κ Q HX S (cnotLayerMat P) f)
      c = 0 := by
  rw [matLogical_resetSetMat]
  simp only [mem_image_of_mem Prod.fst h, ↓reduceIte]

/-- A layer of teleportation moves keeps the logical class of every block outside the layer. -/
theorem matLogical_teleportLayer_ne (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    {P : Finset (β × β)} {i : β} (hi : ∀ e ∈ P, i ≠ e.1 ∧ i ≠ e.2)
    (f : β → LinearMap.ker HX.mulVecLin ⧸ stabIn HX S) :
    matLogical κ Q HX S (resetSetMat (P.image Prod.fst)) (matLogical κ Q HX S (cnotLayerMat P) f)
      i = f i := by
  have hC : i ∉ P.image Prod.fst := fun h' => by
    obtain ⟨e, he, rfl⟩ := mem_image.1 h'
    exact (hi e he).1 rfl
  rw [matLogical_resetSetMat]
  simp only [hC, ↓reduceIte]
  exact matLogical_cnotLayerMat_ne HX S (fun c h' => (hi _ h').2 rfl) f

/-- **A layer of teleportation moves on the blocks**: after the CNOT layer `P` and the reset of
all its controls (the merged gate `resetSetMat (P.image Prod.fst) * cnotLayerMat P`), a target
that was fresh holds the logical class of its control. -/
theorem bLogicalEquiv_blinLogical_teleportLayer_target (HX : Matrix κ Q F2)
    (S : Submodule F2 (Q → F2)) {P : Finset (β × β)} (hP : IsCnotLayer P) {c t : β}
    (h : (c, t) ∈ P) (v : bker β HX ⧸ bstabIn β HX S) (ht : bLogicalEquiv β HX S v t = 0) :
    bLogicalEquiv β HX S
        (blinLogical HX S (resetSetMat (P.image Prod.fst) * cnotLayerMat P) v) t =
      bLogicalEquiv β HX S v c := by
  rw [bLogicalEquiv_blinLogical_eq, matLogical_mul, LinearMap.comp_apply]
  exact matLogical_teleportLayer_target HX S hP h _ ht

/-- After a layer of teleportation moves on the blocks every control is fresh. -/
theorem bLogicalEquiv_blinLogical_teleportLayer_ctrl (HX : Matrix κ Q F2)
    (S : Submodule F2 (Q → F2)) {P : Finset (β × β)} {c t : β} (h : (c, t) ∈ P)
    (v : bker β HX ⧸ bstabIn β HX S) :
    bLogicalEquiv β HX S
        (blinLogical HX S (resetSetMat (P.image Prod.fst) * cnotLayerMat P) v) c = 0 := by
  rw [bLogicalEquiv_blinLogical_eq, matLogical_mul, LinearMap.comp_apply]
  exact matLogical_teleportLayer_ctrl HX S h _

/-- A layer of teleportation moves on the blocks keeps every block outside the layer. -/
theorem bLogicalEquiv_blinLogical_teleportLayer_ne (HX : Matrix κ Q F2)
    (S : Submodule F2 (Q → F2)) {P : Finset (β × β)} {i : β} (hi : ∀ e ∈ P, i ≠ e.1 ∧ i ≠ e.2)
    (v : bker β HX ⧸ bstabIn β HX S) :
    bLogicalEquiv β HX S
        (blinLogical HX S (resetSetMat (P.image Prod.fst) * cnotLayerMat P) v) i =
      bLogicalEquiv β HX S v i := by
  rw [bLogicalEquiv_blinLogical_eq, matLogical_mul, LinearMap.comp_apply]
  exact matLogical_teleportLayer_ne HX S hi _

end SingleShotBlocks

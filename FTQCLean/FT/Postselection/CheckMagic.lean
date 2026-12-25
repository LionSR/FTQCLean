/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckRound
import FTQCLean.FT.Postselection.SlicedRounds

/-!
# The check rounds in a logical eigenbasis of the check

The sectors of `StabilizerSectors` are sliced by the decoded logical string. On the code
sector the check of `CheckRound` acts on that string by the matrix `codeBlock`, which is a
Hermitian idempotent (`CheckFrame.codeBlock_mul_self`). This file changes the logical basis to
an eigenbasis of the code block, given by a unitary `W`.

* `rot W`: the logical basis change on every sector, an isometry when `W` is unitary
  (`norm_rot`). It commutes with every map that is the identity on the logical string
  (`rot_liftT`).
* `csec_zero`: on the code sector the check is `rot (codeBlock)`.
* `blk_zero_eq`: a configuration whose data Pauli acts as a phase on the logical qubits has
  the block `check ∘ (junk map ⊗ 1)` into the code sector.
* `conj_blk_zero`: in the eigenbasis of a rank-one code block, such a block is slice-diagonal:
  it acts on the eigenvalue-one slice and kills the others.
-/

open Finset Matrix GradedCone GradedLeakage SlicedRounds

namespace CheckMagic

open Pauli StabCode StabilizerSectors CheckFrame CheckRound

/-- A unitary matrix preserves the `ℓ²` norm. -/
theorem sum_norm_sq_mulVec_unitary {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}
    (hW : Wᴴ * W = 1) (v : n → ℂ) : ∑ i, ‖(W *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  set x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  set y : EuclideanSpace ℂ n := WithLp.toLp 2 (W *ᵥ v)
  have hyy : (inner ℂ y y : ℂ) = inner ℂ x x := by
    simp only [x, y, EuclideanSpace.inner_toLp_toLp]
    rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, hW, one_mulVec,
      dotProduct_comm]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hyy
  have : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hyy
  rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)

/-! ### The logical basis change -/

/-- **The logical basis change** by the matrix `W` on the sector of weight `w`. -/
noncomputable def rot (W : Matrix (lam → F2) (lam → F2) ℂ) (w : Wt ι) : Fs F w →L[ℂ] Fs F w :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 fun i => ∑ j, W i j • X j
      map_add' := fun X Y => by
        ext i s; simp [smul_add, sum_add_distrib]
      map_smul' := fun c X => by
        ext i s; simp [smul_sum, smul_smul, mul_comm] }

omit [DecidableEq ι] in
theorem rot_apply (W : Matrix (lam → F2) (lam → F2) ℂ) {w : Wt ι} (X : Fs F w)
    (i : lam → F2) : rot F W w X i = ∑ j, W i j • X j := rfl

omit [DecidableEq ι] in
theorem rot_apply_apply (W : Matrix (lam → F2) (lam → F2) ℂ) {w : Wt ι} (X : Fs F w)
    (i : lam → F2) (s : Sec F w) : rot F W w X i s = ∑ j, W i j * X j s := by
  rw [rot_apply]; simp

omit [DecidableEq ι] in
theorem rot_rot (W W' : Matrix (lam → F2) (lam → F2) ℂ) {w : Wt ι} (X : Fs F w) :
    rot F W w (rot F W' w X) = rot F (W * W') w X := by
  ext i s
  simp only [rot_apply_apply, Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [DecidableEq ι] in
theorem rot_one {w : Wt ι} (X : Fs F w) : rot F 1 w X = X := by
  ext i s
  simp [rot_apply_apply, Matrix.one_apply]

omit [DecidableEq ι] in
theorem rot_liftT (W : Matrix (lam → F2) (lam → F2) ℂ) {w' w : Wt ι} (T : V F w →L[ℂ] V F w')
    (X : Fs F w) : rot F W w' (liftT T X) = liftT T (rot F W w X) := by
  ext i s
  simp [rot_apply, liftT_apply, map_sum, map_smul]

omit [DecidableEq ι] in
/-- **A unitary basis change is an isometry.** -/
theorem norm_rot {W : Matrix (lam → F2) (lam → F2) ℂ} (hW : Wᴴ * W = 1) {w : Wt ι}
    (X : Fs F w) : ‖rot F W w X‖ = ‖X‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simp only [PiLp.norm_sq_eq_of_L2, rot_apply_apply]
  rw [sum_comm, sum_comm (f := fun i s => ‖X i s‖ ^ 2)]
  refine sum_congr rfl fun s _ => ?_
  exact sum_norm_sq_mulVec_unitary hW (fun j => X j s)

omit [DecidableEq ι] in
theorem norm_rot_le {W : Matrix (lam → F2) (lam → F2) ℂ} (hW : Wᴴ * W = 1) (w : Wt ι) :
    ‖rot F W w‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => by rw [norm_rot F hW, one_mul]

/-! ### The code sector -/

omit [DecidableEq ι] [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
theorem sec_zero_eq (s : Sec F 0) : s = ⟨0, jw_zero F⟩ :=
  Subtype.ext (eq_zero_of_jw F (by simpa using s.property))

variable {F} (z : F.toLogicalFrame.ZeroState) {U : Matrix (ι → F2) (ι → F2) ℂ}

/-- **On the code sector the check is the code block** acting on the logical string. -/
theorem csec_zero : csec F z U 0 0 = rot F (codeBlock F z U) 0 := by
  ext X x' s'
  rw [rot_apply_apply]
  simp only [csec, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single ⟨0, jw_zero F⟩ fun s hs => (hs (sec_zero_eq F s)).elim,
    sec_zero_eq F s']
  rfl

/-! ### The blocks into the code sector -/

variable (P : Params ι κ)

/-- The junk map of a configuration, with its syndrome factor and logical phase. -/
noncomputable def gmap (σ : Cfg ι κ) (w' w : Wt ι) : V F w →L[ℂ] V F w' :=
  qmap F (fun s' => chi P σ s' * lph F (epauli σ) s' 0) (epauli σ) w' w

/-- **A block into the code sector** whose data Pauli acts on the logical qubits as a phase is
the check composed with a junk map tensor the identity. -/
theorem blk_zero_eq (σ : Cfg ι κ) (w : Wt ι)
    (hg : ∀ s' : Sec F 0, jw F (s'.val + F.syndrome (epauli σ)) = w.val →
      (la F (epauli σ) s'.val).toSymp = 0) :
    blk F z U P σ 0 w = (rot F (codeBlock F z U) 0).comp (liftT (gmap (F := F) P σ 0 w)) := by
  rw [blk, pmap_eq_liftT F _ _ 0 w hg, csec_zero]
  ext X x' s'
  obtain rfl := sec_zero_eq F s'
  simp only [ContinuousLinearMap.comp_apply, xsec, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, rot_apply_apply, liftT_apply, gmap, qmap]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- **In an eigenbasis of a rank-one code block** such a block acts on the eigenvalue-one slice
only. -/
theorem conj_blk_zero {W : Matrix (lam → F2) (lam → F2) ℂ} (hW : Wᴴ * W = 1) {i₀ : lam → F2}
    (hP : codeBlock F z U = W * diagonal (fun i => if i = i₀ then 1 else 0) * Wᴴ)
    (σ : Cfg ι κ) (w : Wt ι)
    (hg : ∀ s' : Sec F 0, jw F (s'.val + F.syndrome (epauli σ)) = w.val →
      (la F (epauli σ) s'.val).toSymp = 0) :
    (rot F Wᴴ 0).comp ((blk F z U P σ 0 w).comp (rot F W w)) =
      sliceOp fun i => if i = i₀ then gmap (F := F) P σ 0 w else 0 := by
  have hD : Wᴴ * (codeBlock F z U * W) = diagonal (fun i => if i = i₀ then 1 else 0) := by
    rw [hP, Matrix.mul_assoc, Matrix.mul_assoc, hW, Matrix.mul_one, ← Matrix.mul_assoc, hW,
      Matrix.one_mul]
  ext X i s
  simp only [ContinuousLinearMap.comp_apply, blk_zero_eq z P σ w hg, rot_liftT, rot_rot, hD,
    sliceOp_apply, liftT_apply]
  have hr : rot F (diagonal fun i => if i = i₀ then 1 else 0) w X i =
      if i = i₀ then X i else 0 := by
    ext t
    rw [rot_apply_apply]
    split_ifs with hi <;> simp [diagonal_apply, hi]
  rw [hr]
  split_ifs <;> simp

end CheckMagic

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeLocations

/-!
# Pauli faults inside a live extraction circuit

For each data input column the ancilla word is a partial syndrome of the
current data plus a discrepancy. An ancilla Z fault produces a data phase
on the ports already visited. A later data X fault changes the discrepancy
on these same ports. The sign tracked below is independent of the input.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

structure Hit (P C : Type) where
  dx : P → F2
  dz : P → F2
  ax : C → F2
  az : C → F2

structure Frame (P C : Type) where
  x : P → F2
  z : P → F2
  flip : C → F2
  phase : F2

instance {P C : Type} : Zero (Frame P C) := ⟨⟨0, 0, 0, 0⟩⟩
instance {P C : Type} : Zero (Hit P C) := ⟨⟨0, 0, 0, 0⟩⟩

variable {P C : Type} [Fintype P] [Fintype C]

noncomputable def Scan.hit (S : Scan P C) (f : Draw P C) (a : Pulse) : Hit P C where
  dx q := (S.mark f a (.inr q)).1
  dz q := (S.mark f a (.inr q)).2
  ax c := (S.mark f a (.inl c)).1
  az c := (S.mark f a (.inl c)).2

theorem Scan.hit_zero (S : Scan P C) (a : Pulse) : S.hit 0 a = 0 := by
  simp [Scan.hit, S.mark_none]
  rfl

namespace Frame

variable (F : Frame P C) (A : Matrix C P F2) (d : Hit P C)

noncomputable def update : Frame P C where
  x := F.x + d.dx
  z := F.z + d.dz + Aᵀ *ᵥ d.az
  flip := F.flip + d.ax + A *ᵥ d.dx
  phase := F.phase + F.z ⬝ᵥ d.dx + d.az ⬝ᵥ (F.flip + d.ax + A *ᵥ d.dx)

theorem update_zero : F.update A 0 = F := by
  change (⟨F.x + 0, F.z + 0 + Aᵀ *ᵥ 0, F.flip + 0 + A *ᵥ 0,
    F.phase + F.z ⬝ᵥ 0 + (0 : C → F2) ⬝ᵥ (F.flip + 0 + A *ᵥ 0)⟩ : Frame P C) = F
  simp

noncomputable def pos (b : P → F2) : C ⊕ P → F2 :=
  Sum.elim (A *ᵥ (b + F.x) + F.flip) (b + F.x)

noncomputable def exponent (b : P → F2) : F2 := F.phase + F.z ⬝ᵥ (b + F.x)

theorem pos_update (b : P → F2) :
    (F.update A d).pos A b = F.pos A b + Sum.elim d.ax d.dx := by
  have hc : A *ᵥ (b + (F.x + d.dx)) + (F.flip + d.ax + A *ᵥ d.dx) =
      A *ᵥ (b + F.x) + F.flip + d.ax := by
    rw [← add_assoc b, Matrix.mulVec_add, add_add_add_comm, F2.vec_add_self, add_zero,
      ← add_assoc]
  funext w
  cases w with
  | inl c => exact congrFun hc c
  | inr q => exact congrFun (add_assoc b F.x d.dx).symm q

theorem exponent_update (b : P → F2) :
    (F.update A d).exponent b =
      (Sum.elim d.az d.dz) ⬝ᵥ (F.update A d).pos A b + F.exponent b := by
  let y := b + (F.update A d).x
  have e : b + F.x = y + d.dx := by
    dsimp [y, update]
    rw [← add_assoc b, add_assoc, F2.vec_add_self, add_zero]
  have pair :
      Sum.elim d.az d.dz ⬝ᵥ (F.update A d).pos A b =
        d.az ⬝ᵥ (A *ᵥ y + (F.update A d).flip) + d.dz ⬝ᵥ y := by
    rw [dotProduct, Fintype.sum_sum_type]
    rfl
  rw [pair, exponent, exponent, e, dotProduct_add d.az, Matrix.dotProduct_mulVec,
    dotProduct_add F.z]
  change F.phase + F.z ⬝ᵥ d.dx + d.az ⬝ᵥ (F.update A d).flip +
    (F.z + d.dz + Aᵀ *ᵥ d.az) ⬝ᵥ y = _
  rw [Matrix.mulVec_transpose, add_dotProduct, add_dotProduct]
  have rearrange (i j k l m n : F2) : i + j + k + (l + m + n) =
      n + k + m + (i + (l + j)) := by ac_rfl
  exact rearrange _ _ _ _ _ _

variable [DecidableEq P] [DecidableEq C]

def Sound (M : Matrix (C ⊕ P → F2) (P → F2) ℂ) : Prop :=
  ∀ w b, M w b = if w = F.pos A b then bitSign (F.exponent b) else 0

noncomputable def noise (d : Hit P C) : Matrix (C ⊕ P → F2) (C ⊕ P → F2) ℂ :=
  zph (Sum.elim d.az d.dz) * shift (Sum.elim d.ax d.dx)

theorem shift_entry {ι : Type} [Fintype ι] [DecidableEq ι] (a v u : ι → F2) :
    shift a v u = if v = u + a then 1 else 0 := by
  simp [shift, Pauli.toMatrix_apply]

variable {F A} {M : Matrix (C ⊕ P → F2) (P → F2) ℂ}

theorem Sound.fault (h : F.Sound A M) : (F.update A d).Sound A (noise d * M) := by
  intro w b
  rw [Matrix.mul_apply]
  unfold Sound at h
  simp only [h, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [noise, zph_eq,
    Matrix.diagonal_mul, shift_entry]
  by_cases hw : w = (F.update A d).pos A b
  · rw [ite_eq_left hw, hw, ite_eq_left (F.pos_update A d b), mul_one, exponent_update, sign_add]
  · rw [ite_eq_right hw, ← pos_update, ite_eq_right hw, mul_zero, zero_mul]

theorem sound_start (S : Scan P C) : (0 : Frame P C).Sound 0 S.start := by
  intro w b
  rw [S.start_apply]
  change _ = if w = Sum.elim ((0 : Matrix C P F2) *ᵥ (b + 0) + 0) (b + 0)
    then bitSign (0 + (0 : P → F2) ⬝ᵥ (b + 0)) else 0
  simp [bitSign]

theorem Sound.cnot (h : F.Sound A M) (S : Scan P C) (t : Color) :
    F.Sound (S.mask t + A) (S.couple t * M) := by
  intro w b
  rw [Matrix.mul_apply]
  have e : S.action t (F.pos A b) = F.pos (S.mask t + A) b := by
    have hc : A *ᵥ (b + F.x) + F.flip + S.mask t *ᵥ (b + F.x) =
        (S.mask t + A) *ᵥ (b + F.x) + F.flip := by rw [Matrix.add_mulVec]; ac_rfl
    funext v
    cases v with
    | inl c => exact congrFun hc c
    | inr _ => rfl
  unfold Sound at h
  simp only [h, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [S.couple_apply, e,
    ite_mul, one_mul, zero_mul]

end Frame

end LatticeSurgery.Seam.Parallel.Memory.Extraction

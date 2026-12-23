/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Network

/-!
# Grouping lower-level wires into their parent blocks

The physical register is flat. Contraction at a cut uses products
of block operators. These regrouping identities connect the two
bases and account for the routing used by the actual expansion.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports}

def splitGrid (A B S : Ports) :
    grid (side A B) S ≃ side (grid A S) (grid B S) where
  toFun := fun
    | (.inl a, i) => .inl (a, i)
    | (.inr b, i) => .inr (b, i)
  invFun := fun
    | .inl (a, i) => (.inl a, i)
    | .inr (b, i) => (.inr b, i)
  left_inv x := by rcases x with ⟨a | b, i⟩ <;> rfl
  right_inv x := by cases x <;> rfl

def gridMove (S : Ports) (e : D ≃ B) : grid D S ≃ grid B S :=
  e.prodCongr (Equiv.refl S)

def blocks (M : Act Q (grid B S) (grid A S)) : Act (words S Q) B A :=
  M.submatrix (collect B S Q).symm (collect A S Q).symm

def grouping (U : Space Q (grid B S) (grid A S)) : Space (words S Q) B A :=
  layout (collect B S Q).symm (collect A S Q).symm U

theorem blocks_mem {U : Space Q (grid B S) (grid A S)} {M : Act Q (grid B S) (grid A S)}
    (hm : M ∈ U) : blocks M ∈ grouping U := layout_mem _ _ hm

theorem blocks_mul (M : Act Q (grid C S) (grid B S)) (N : Act Q (grid B S) (grid A S)) :
    blocks (M * N) = blocks M * blocks N :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem blocks_beside (M : Act Q (grid B S) (grid A S))
    (N : Act Q (grid D S) (grid C S)) :
    blocks (rename (splitGrid B D S) (splitGrid A C S) (beside M N)) =
      beside (blocks M) (blocks N) := rfl

theorem blocks_route (e : D ≃ B) (d : C ≃ A) (M : Act Q (grid B S) (grid A S)) :
    blocks (rename (gridMove S e) (gridMove S d) M) = rename e d (blocks M) := rfl

variable {U : Space Q (grid B S) (grid A S)}

theorem grouping_serial (V : Space Q (grid C S) (grid B S)) :
    grouping (serial V U) ≤ serial (grouping V) (grouping U) := by
  rintro _ ⟨M, hm, rfl⟩
  let T := serial (grouping V) (grouping U)
  refine Submodule.span_induction (p := fun m _ => blocks m ∈ T) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [blocks_mul]
    exact serial_mem (blocks_mem ha) (blocks_mem hb)
  · exact T.zero_mem
  · intro a b _ _ ha hb
    exact T.add_mem ha hb
  · intro c a _ ha
    exact T.smul_mem c ha

theorem grouping_parallel (V : Space Q (grid D S) (grid C S)) :
    grouping (route (splitGrid B D S) (splitGrid A C S) (parallel U V)) ≤
      parallel (grouping U) (grouping V) := by
  rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
  let T := parallel (grouping U) (grouping V)
  let lift := fun m => blocks (rename (splitGrid B D S) (splitGrid A C S)
    (Q := Q) (X := Q) m)
  refine Submodule.span_induction (p := fun m _ => lift m ∈ T) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact parallel_mem (blocks_mem ha) (blocks_mem hb)
  · exact T.zero_mem
  · intro a b _ _ ha hb
    exact T.add_mem ha hb
  · intro c a _ ha
    exact T.smul_mem c ha

theorem grouping_route (e : D ≃ B) (d : C ≃ A) :
    grouping (route (gridMove S e) (gridMove S d) U) ≤ route e d (grouping U) := by
  rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
  exact route_mem e d (blocks_mem hm)

def Fits.restrict {b : Boundary Q X} {P : Space Q B A} {R T : Space X B A}
    (u : Fits b P T) (h : R ≤ T) : Fits b P R where
  input := u.input
  output := u.output
  before := u.before
  after := u.after
  inside := h.trans u.inside

end

end FTQCLean.AharonovBenOr.LevelReduction

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Logical

/-!
# Consecutive surface-check reports and their boundary state

The abstract time band is instantiated with the actual detector
matrix. The carried value has a particularly simple form. It is
the last committed report flip, coordinate by coordinate. A data
column has no endpoint in the next row.
-/

open Finset Matrix

namespace SurfaceComputation.Window

open FrameDem

variable {P Q O : Type} [Fintype P] [Fintype Q] [Fintype O] [DecidableEq Q]
  {T : ℕ}

def time : Fault P Q T → ℕ
  | .inl (t, _) => t.val
  | .inr (t, _) => t.val

omit [Fintype P] [Fintype Q] in
theorem span (A : Matrix Q P F2) (j : Fin (T + 2) × Q) (v : Fault P Q T)
    (h : detMat A T j v ≠ 0) : time v ≤ j.1.val ∧ j.1.val ≤ time v + 1 := by
  rcases v with ⟨i, p⟩|⟨i, c⟩
  · have e : i = j.1 := by by_contra ne; simp [detMat, ne] at h
    simp [time, e]
  simp only [detMat] at h
  simp only [time]
  split_ifs at h <;> first | omega | simp at h

def frame (A : Matrix Q P F2) (L : Matrix O P F2) (T : ℕ) : Band (problem A L T) where
  time := time
  row j := j.1.val
  span := span A

variable (A : Matrix Q P F2) (L : Matrix O P F2)

theorem frame_carry (a : Fault P Q T → F2) (i : Fin (T + 2)) (c : Q) :
    (frame A L T).carry i.val a ⟨(i, c), rfl⟩ = flipP a i c := by
  let f := (frame A L T).past i.val a
  have z : data f i = 0 := by ext; simp [data, f, Band.past, frame, time]
  have cur : flipE f i = 0 := by
    funext q
    rw [flipE]
    split <;> simp [FrameDem.flip, f, Band.past, frame, time]
  have prev : flipP f i = flipP a i := by
    funext q
    rw [flipP, flipP]
    split
    · rfl
    rename_i h
    simp [FrameDem.flip, f, Band.past, frame, time, show i.val - 1 < i.val by omega]
  change (detMat A T *ᵥ f) (i, c) = _
  rw [detMat_mulVec]
  simp only [z, cur, prev, Matrix.mulVec_zero, Pi.zero_apply, zero_add]

/-- The first row of the next solve XORs precisely the future endpoint. -/
theorem frame_residual (a : Fault P Q T → F2) (i : Fin (T + 2)) (c : Q)
    (b : ℕ) (r : Fin (T + 2) → Q → F2) :
    (frame A L T).rhs i.val b a (detect T r)
      ⟨(i, c), by change i.val ≤ i.val ∧ i.val < _; omega⟩ =
      detect T r (i, c) + flipP a i c := by
  rw [Band.rhs, Band.residual, dite_eq_left (show (frame A L T).row (i, c) = i.val from rfl)]
  rw [frame_carry]

def accumulate : (Fault P Q T → F2) →+ (P → F2) where
  toFun := final
  map_zero' := by simp [final, data, funext_iff]
  map_add' := final_add

/-- Returned correction. A single pass retains one frame and the cut state. -/
noncomputable def correction (b : ℕ) (r : Fin (T + 2) → Q → F2) :=
  ((frame A L T).sweep accumulate b (detect T r) (T + 2)).2

theorem correction_eq (b : ℕ) (r : Fin (T + 2) → Q → F2) :
    correction A L b r = final ((frame A L T).decode b (detect T r)) := by
  apply Band.output
  rintro (⟨i, _⟩|⟨i, _⟩)
  · exact i.isLt
  exact i.isLt.trans (Nat.lt_succ_self _)

theorem raw_causal (b i : ℕ) {r s : Fin (T + 2) → Q → F2}
    (seen : ∀ t : Fin (T + 2), t.val < i + b → r t = s t) :
    (frame A L T).sweep accumulate b (detect T r) i =
      (frame A L T).sweep accumulate b (detect T s) i := by
  apply Band.causal
  intro j hj
  change j.1.val < i + b at hj
  rw [detect, detect, seen _ hj]
  split
  · rfl
  rw [seen _ (by simp; omega)]

end SurfaceComputation.Window

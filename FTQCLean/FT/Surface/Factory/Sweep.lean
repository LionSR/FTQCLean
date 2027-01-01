/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.RawThreshold

/-!
# Memory recovery on every register patch

After each executed instruction, run a noisy two-patch memory gadget
on consecutive pairs of patches. When the register including the work
patch has odd size, the last data patch is paired with the work patch.
Every data patch is touched once. Only the work patch can occur twice.

These rounds are explicit in the controller and in the location count.
They do not model continuous-time noise between elementary operations.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Sweep

variable {n m s k : ℕ} {Y : Type}

def width (n : ℕ) : ℕ := n / 2 + 1

def left (i : Fin (width n)) : Fin (n + 1) :=
  ⟨2 * i.val, by have := i.isLt; unfold width at this; omega⟩

def right (i : Fin (width n)) : Fin (n + 1) :=
  if h : 2 * i.val + 1 < n + 1 then ⟨2 * i.val + 1, h⟩ else 0

theorem distinct (hn : 0 < n) (i : Fin (width n)) : left i ≠ right i := by
  intro eq
  have h := congrArg Fin.val eq
  unfold left right at h
  split at h <;> simp only [Fin.val_zero] at h <;> omega

theorem covers (q : Fin (n + 1)) : ∃ i : Fin (width n), left i = q ∨ right i = q := by
  let i : Fin (width n) := ⟨q.val / 2, by unfold width; omega⟩
  refine ⟨i, ?_⟩
  by_cases h : 2 * (q.val / 2) = q.val
  · exact Or.inl (Fin.ext h)
  right
  have h' : 2 * i.val + 1 = q.val := by dsimp [i]; omega
  rw [right, dite_eq_left (by omega)]
  exact Fin.ext h'

theorem unique_data {i j : Fin (width n)} (q : Fin n)
    (hi : left i = q.succ ∨ right i = q.succ)
    (hj : left j = q.succ ∨ right j = q.succ) : i = j := by
  have idx (k : Fin (width n)) (h : left k = q.succ ∨ right k = q.succ) :
      k.val = q.succ.val / 2 := by
    rcases h with h | h
    · rw [← h, left]
      simp
    · unfold right at h
      split at h
      · have e := congrArg Fin.val h
        simp only [Fin.val_succ] at e ⊢
        omega
      · exact (Fin.succ_ne_zero _ h.symm).elim
  exact Fin.ext ((idx i hi).trans (idx j hj).symm)

def idle (hn : 0 < n) (i : Fin (width n)) : Act (n + 1) :=
  .gate .idle (left i) (right i) (distinct hn i)

def rounds (hn : 0 < n) : (w : ℕ) → (Fin w → Fin (width n)) → Gadget (n + 1) w
  | 0, _ => .halt
  | w + 1, f => .step (idle hn (f 0)) (fun _ => rounds hn w (fun i => f i.succ))

theorem rounds_lands (hn : 0 < n) (w : ℕ) (f : Fin w → Fin (width n))
    (ψ : SurfReg (n + 1) m → ℂ) : (rounds hn w f).Lands ψ ψ := by
  induction w with
  | zero =>
    rw [rounds, Gadget.Lands]
    exact ⟨1, (one_smul ..).symm⟩
  | succ w ih =>
    rw [rounds, idle]
    apply Gadget.gate
    rw [Memory.Gate.ideal, Memory.Gate.matrix, onPatch_one, Matrix.one_mulVec]
    exact ih _

def insert (hn : 0 < n) (sel : Act (n + 1) → Fin s) :
    {k : ℕ} → Controller (n + 1) s Y k → Controller (n + 1) s Y ((width n + 1) * k)
  | _, .output y => .output y
  | _, .step c a next =>
    .step c a fun b => (rounds hn (width n) id).follow sel (insert hn sel (next b))

theorem ideal_eq [DecidableEq Y] (hn : 0 < n) (sel : Act (n + 1) → Fin s)
    (P : Controller (n + 1) s Y k) (ψ : SurfReg (n + 1) m → ℂ) :
    (insert hn sel P).ideal ψ = P.ideal ψ := by
  induction P generalizing ψ with
  | output z => funext y; rw [insert, Controller.ideal_output, Controller.ideal_output]
  | step c a next ih =>
    funext y
    rw [insert, Controller.ideal_step, Controller.ideal_step]
    refine sum_congr rfl fun r _ => ?_
    dsimp only
    rw [Gadget.follow_eq _ _ (rounds_lands _ _ _ _) rfl, ih]

end Sweep

end LatticeSurgery.Seam.Parallel.Register.Factory

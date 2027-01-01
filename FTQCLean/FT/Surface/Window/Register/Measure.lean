/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Predictable

/-!
# Counting actual candidate tests, including the final flush

The progress measure is the number of patterns in earlier
windows plus the current counter. It advances by exactly one
on a test and is unchanged by a request, commit or wait.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

def completed (i : ℕ) := ∑ j : Fin i, A.tests known b j.val

def spent : A.Machine known b → ℕ
  | .inl _ => 0
  | .inr (.inl ⟨i, u⟩) => A.completed known b i.val + u.2.2.1.val
  | .inr (.inr _) => A.cost known b

def examining : A.Machine known b → ℕ
  | .inr (.inl ⟨i, u⟩) => if u.2.2.1.val < A.tests known b i.val then 1 else 0
  | _ => 0

theorem fresh {i : ℕ} (hi : i ≤ Fintype.card P + 2) (s : A.Store known b i) :
    A.spent known b (A.launch known b i s) = A.completed known b i := by
  rcases hi.eq_or_lt with rfl | lt
  · rw [launch, dite_eq_right (lt_irrefl _), dite_eq_left rfl]
    rfl
  rw [launch, dite_eq_left lt, spent]
  rfl

theorem measure (s : A.Machine known b) (w : Q → F2) :
    A.spent known b (A.pulse known b s w) = A.spent known b s + A.examining known b s := by
  rcases s with ⟨k, a⟩ | (⟨i, u⟩ | z)
  · by_cases h : k.val < b + 1
    · rw [pulse, dite_eq_left h]
      rfl
    rw [pulse, dite_eq_right h, fresh _ _ _ (Nat.zero_le _)]
    simp [completed, spent, examining]
  · by_cases h : u.2.2.1.val < A.tests known b i.val
    · rw [pulse, ite_eq_left h, spent, spent, examining, ite_eq_left h]
      unfold tests at h
      simp only [testNext, Search.tick, dite_eq_left h, Nat.add_assoc]
    have eq : u.2.2.1.val = A.tests known b i.val :=
      le_antisymm (Nat.le_of_lt_succ u.2.2.1.isLt) (le_of_not_gt h)
    rw [pulse, ite_eq_right h, fresh _ _ _ (Nat.succ_le_of_lt i.isLt), spent,
      examining, ite_eq_right h, eq, add_zero]
    simp only [completed, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  rfl

theorem waiting_free {s : A.Machine known b} {i : Fin (Fintype.card P + 1)}
    (h : A.request known b s = some i) : A.examining known b s = 0 := by
  rcases s with _ | (⟨j, u⟩ | z)
  · rfl
  · by_cases ht : u.2.2.1.val < A.tests known b j.val
    · simp [request, wants, ht] at h
    exact ite_eq_right ht
  rfl

theorem measure_coast (s : A.Machine known b) :
    A.spent known b (A.coast known b s) = A.spent known b s + A.examining known b s := by
  cases h : A.request known b s with
  | none => rw [coast, h]; exact A.measure known b s 0
  | some i => rw [coast, h, waiting_free _ _ _ h, add_zero]

end Checks

end LatticeSurgery.Seam.Parallel.Initialization

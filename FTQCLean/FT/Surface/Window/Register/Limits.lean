/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Counter

/-!
# State and total number of candidate tests per check family

The live register includes the outer state as well as the current
search registers. The count sums over the actual slice index.
Every solve visits a number of candidates fixed before any reports.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (band)

variable [DecidableEq P]

/-- The actual restricted solve iterates a finite transition. These
bounds count states between candidate tests and tests per window. -/
structure Trial (i : ℕ) : Prop where
  program :
    let D := band A.H known (Fintype.card P)
    ∀ c y, D.fit i b c y =
      (Search.run (D.mat i b) (Fintype.equivFin _) (D.residual i b c y)
        (2 ^ Fintype.card (D.Sites i b))).2.2
  capacity :
    let D := band A.H known (Fintype.card P)
    Fintype.card (Search.State (D.Rows i b) (D.Sites i b)) ≤ 2 ^ (15 * (b + 1) * b ^ 2 + 1)
  steps :
    let D := band A.H known (Fintype.card P)
    2 ^ Fintype.card (D.Sites i b) ≤ (2 : ℕ) ^ (6 * (b + 1) * b ^ 2)

theorem trial (size : Fintype.card P + 1 ≤ 3 * b ^ 2) (i : ℕ) : A.Trial known b i := by
  have checks := A.rows_size known b i
  have sites := A.sites_size known b i
  have area := Nat.mul_le_mul_left (b + 1) size
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · exact Search.capacity.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem active_room :
    Fintype.card (A.Active known b) ≤
      (Fintype.card P + 2) * 2 ^ ((6 * b + 11) * Fintype.card P + 1) := by
  have each (i : Fin (Fintype.card P + 2)) :
      Fintype.card (A.Work known b i.val) ≤ 2 ^ ((6 * b + 11) * Fintype.card P + 1) := by
    have h := Nat.mul_le_mul (A.stored known b i.val)
      (Search.capacity (J := (band A.H known (Fintype.card P)).Rows i.val b)
        (V := (band A.H known (Fintype.card P)).Sites i.val b))
    rw [← pow_add] at h
    refine (Fintype.card_prod _ _).trans_le (h.trans (Nat.pow_le_pow_right (by decide) ?_))
    nlinarith [A.rows_size known b i.val, A.sites_size known b i.val]
  unfold Active
  rw [Fintype.card_sigma]
  refine (sum_le_sum fun i _ => each i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem area_peak :
    Fintype.card (A.Active known b) ≤ 2 ^ ((6 * b + 12) * Fintype.card P + 2) := by
  have l : Fintype.card P + 2 ≤ 2 ^ (Fintype.card P + 1) := Nat.lt_two_pow_self
  refine (A.active_room known b).trans ((Nat.mul_le_mul_right _ l).trans ?_)
  rw [← pow_add]
  exact le_of_eq (congrArg (fun i : ℕ => (2 : ℕ) ^ i) (by ring))

theorem peak (size : Fintype.card P + 1 ≤ 3 * b ^ 2) :
    Fintype.card (A.Active known b) ≤ 2 ^ ((18 * b + 36) * b ^ 2 + 1) := by
  exact (A.area_peak known b).trans (Nat.pow_le_pow_right (by decide)
    (by nlinarith [Nat.mul_le_mul_left (6 * b + 12) size]))

def cost := ∑ i : Fin (Fintype.card P + 2), A.tests known b i.val

omit [DecidableEq P] in
theorem total_trials (size : Fintype.card P + 1 ≤ 3 * b ^ 2) :
    A.cost known b ≤ (3 * b ^ 2 + 1) * 2 ^ (6 * (b + 1) * b ^ 2) := by
  classical
  refine (sum_le_sum fun i _ => (A.trial known b size i.val).steps).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end Checks

end LatticeSurgery.Seam.Parallel.Initialization

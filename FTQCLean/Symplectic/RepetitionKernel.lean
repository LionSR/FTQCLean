/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Repetition
import FTQCLean.Symplectic.LowWeight

/-!
# Weight-two tests for the kernel of block parity

A symplectic vector commuting with the weight-one and weight-two
vectors of parity zero is constant on every block and trivial on
the extra sites. In particular it is a lifted vector.
-/

namespace Symp.Repetition

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {τ : Type*} [Fintype τ] [DecidableEq τ]

omit [Fintype ι] in
@[simp] theorem parity_single_aux (t : τ) (a b : F2) :
    parity (single (ι := Site ι τ) (.inl t) a b) = 0 := by
  apply ext_xz <;> funext i <;> simp [parity, single]

omit [Fintype ι] in
@[simp] theorem parity_single_data (i : ι) (j : Option (τ × Bool)) (a b : F2) :
    parity (single (.inr (i, j)) a b) = single i a b := by
  apply ext_xz <;> funext k <;> by_cases h : k = i <;>
    simp [parity, single, Pi.single_apply, h, -Fintype.sum_option]

omit [DecidableEq ι] [DecidableEq τ] in
/-- It suffices to test two-site kernel elements to force a lift. -/
theorem exists_lift_of_kernel {v : Symp (Site ι τ) F2}
    (h : ∀ u, parity u = 0 → weight u ≤ 2 → form u v = 0) :
    ∃ w, lift τ w = v := by
  classical
  have hn (t : τ) (a b : F2) := h (single (.inl t) a b) (parity_single_aux _ _ _)
    ((weight_single_le _ _ _).trans (by decide))
  have he (i : ι) (j : Option (τ × Bool)) (a b : F2) :
      form (single (.inr (i, none)) a b) v = form (single (.inr (i, j)) a b) v := by
    let p : Symp (Site ι τ) F2 := single (.inr (i, none)) a b
    let q : Symp (Site ι τ) F2 := single (.inr (i, j)) a b
    have hh : form (p + q) v = 0 := by
      apply h
      · simp only [p, q, map_add, parity_single_data, F2.vec_add_self]
      · exact (weight_add_le _ _).trans (Nat.add_le_add
          (weight_single_le _ _ _) (weight_single_le _ _ _))
    rw [map_add, LinearMap.add_apply] at hh
    exact add_right_cancel (hh.trans (F2.add_self _).symm)
  refine ⟨mk (fun i => x v (.inr (i, none))) (fun i => z v (.inr (i, none))), ?_⟩
  apply ext_xz <;> funext j <;> rcases j with t | ⟨i, j⟩
  · simpa [lift, form_single] using (hn t 0 1).symm
  · simpa [lift, form_single] using he i j 0 1
  · simpa [lift, form_single] using (hn t 1 0).symm
  · simpa [lift, form_single] using he i j 1 0

end Symp.Repetition

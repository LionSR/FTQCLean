/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Recursion

/-!
# A uniform bit bound on intermediate files over every ternary duration
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

variable {D : Type}

/-- Zero duration denotes an empty buffer internal to the printer. The
circuit is used only at positive durations. -/
def unfoldPlan (initial : D) (f : ℕ → D → D) (t : ℕ) : D :=
  if _h : t = 0 then initial else f t (unfoldPlan initial f (prior t))
termination_by t
decreasing_by unfold prior; omega

theorem prior_depth (ht : 0 < t) : (prior t).size < t.size := by
  apply Nat.lt_size.mpr
  have hh : 2 ^ (prior t).size ≤ 2 * prior t + 1 := pow_two_size _
  unfold prior at *
  omega

variable {a : D → Bits} {z : D} {f : ℕ → D → D}

def frameFactor (a : D → Bits) (z : D) (k : ℕ) := (a z).length + 2 * k + 1

theorem frame_size (h : ∀ t y, (a (f t y)).length ≤ k * (a y).length + k)
    (z : D) (t : ℕ) :
    (a (unfoldPlan z f t)).length ≤ frameFactor a z k ^ (t.size + 1) := by
  let c := frameFactor a z k
  have hc : 0 < c := Nat.succ_pos _
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [unfoldPlan]
    split
    · exact le_trans (Nat.le_add_right _ _ |>.trans (Nat.le_succ _))
        (Nat.le_self_pow (by omega) c)
    rename_i ht
    have hi := ih (prior t) (by unfold prior; omega)
    have hh := Nat.pow_le_pow_right hc (prior_depth (Nat.pos_of_ne_zero ht))
    rw [pow_succ']
    apply (h t _).trans
    have he : k ≤ k * c ^ t.size := Nat.le_mul_of_pos_right _ (by positivity)
    have hk : k + k ≤ c := by unfold c frameFactor; omega
    apply (Nat.add_le_add (Nat.mul_le_mul_left k (hi.trans hh)) he).trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hk

theorem unfold_fast (z : D) (hf : Fast₂ unary a a f)
    (h : ∀ t y, (a (f t y)).length ≤ k * (a y).length + k) :
    Fast unary a (unfoldPlan z f) := by
  let c := frameFactor a z k
  have hc : 0 < c := Nat.succ_pos _
  have hb := (fixed_exp c (exp_size_bound (Fast.identity unary))).mul (Bound.const _ c)
  apply by_prior (f := fun t y => if decide (t = 0) then z else f t y)
    ((Fast.isZero.comp Fast.fst).cond (Fast.const z) hf) _ hb
  · intro t j hj
    rw [← pow_succ]
    exact (frame_size h z j).trans (Nat.pow_le_pow_right hc
      (Nat.succ_le_succ (Nat.size_le_size hj)))
  intro t
  rw [show unfoldPlan z f t = _ from unfoldPlan.eq_1 z f t]
  simp only [decide_eq_true_eq, dite_eq_ite]

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

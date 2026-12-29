/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.MarginalFlags

/-!
# Linear accounting for intact wires

Take logarithms of the deterministic network recursion applied to
exponentials of lengths. No probabilistic exponential moment is
needed. An outstanding weight of one represents zero length.
-/

open Finset Real AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params} {κ : JointLaw A}

open scoped Classical in
/-- Work in the remaining network plus the unfinished incoming wires. -/
noncomputable def liveWork (params : Params) (w : A → Point → ℝ) (c : Conf A)
    (σ : List (Op A)) (R : List (MaskedLayer A)) : ℝ :=
  (∑ i, if intactFuture R i then w i (nextContact params c σ i) - 1 else 0) +
    work (wireNetwork params c σ R)

private theorem exp_work (E : List Link) :
    exp (work E) = (E.map fun e => exp (length e)).prod := by
  induction E with
  | nil => simp [work]
  | cons e E ih =>
    change exp (((length e + work E : ℕ) : ℝ)) =
      exp (length e) * (E.map fun e => exp (length e)).prod
    rw [Nat.cast_add, exp_add, ih]

private theorem exp_liveWork (params : Params) (w : A → Point → ℝ) (c : Conf A)
    (σ : List (Op A)) (R : List (MaskedLayer A)) :
    exp (liveWork params w c σ R) =
      liveProduct params (fun e => exp (length e)) (fun i p => exp (w i p - 1)) c σ R := by
  rw [liveWork, exp_add, exp_sum, exp_work, liveProduct]
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  split <;> simp

/-- The increment is the length of the physical contacts plus the
length of the incoming wires closed at this step. -/
theorem JointLaw.Records.liveWork_cons (K : κ.Records params) (w : A → Point → ℝ)
    (c : Conf A) (o : Op A) (j : A → F2) (r : List (Op A)) (R : List (MaskedLayer A)) :
    liveWork params w c (o :: r) (K.layer c o j :: R) =
      (work (contacts c.pos o) : ℝ) + (∑ i ∈ coupled o, (w i (c.pos i) - 1)) +
        liveWork params (advanceWeight (fun e => 1 + (length e : ℝ)) c o j w)
          ((Machine params A).next c o) r R := by
  apply exp_injective
  rw [exp_liveWork, K.liveProduct_cons _ (by simp [length]), exp_add, exp_add, exp_work,
    exp_sum]
  erw [exp_liveWork params _ _ r R]
  congr 2
  funext i p
  by_cases hj : j i = 0 <;> by_cases hi : i ∈ coupled o <;>
    simp [advanceWeight, hj, hi]

theorem liveWork_start (params : Params) (c : Conf A)
    (σ : List (Op A)) (R : List (MaskedLayer A)) :
    liveWork params (fun _ _ => 1) c σ R = work (wireNetwork params c σ R) := by
  simp [liveWork]

theorem liveWork_stop (params : Params) (w : A → Point → ℝ) (c : Conf A) :
    liveWork params w c [] [] = ∑ i, (w i (c.pos i) - 1) := by
  simp [liveWork, intactFuture, nextContact, wireNetwork, work]

theorem contacts_work {c : Conf A} {o : Op A}
    (hv : (Machine params A).valid c o = true) :
    work (contacts c.pos o) ≤ contactLength params * czCount o := by
  have he : (contacts c.pos o).length = czCount o := by
    cases o <;> simp [contacts, czCount, pulseLinks]
  refine (List.sum_le_sum (g := fun _ => contactLength params)
    (fun e h => contacts_length hv h)).trans_eq ?_
  simp [he, mul_comm]

end AtomArray.Transport.PhaseNoise

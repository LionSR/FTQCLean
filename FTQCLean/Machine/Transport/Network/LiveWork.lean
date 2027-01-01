/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MarginalFlags

/-!
# Linear accounting for intact wires

Apply the deterministic network recursion to exponentials of an
arbitrary additive price. No probabilistic exponential moment is
needed. An outstanding weight of one represents zero cost.
-/

open Finset Real AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params} {κ : JointLaw A}

open scoped Classical in
/-- Work in the remaining network plus the unfinished incoming wires. -/
noncomputable def liveWork (params : Params) (g : Link → ℝ) (w : A → Point → ℝ) (c : Conf A)
    (σ : List (Op A)) (R : List (MaskedLayer A)) : ℝ :=
  (∑ i, if intactFuture R i then w i (nextContact params c σ i) - 1 else 0) +
    ((wireNetwork params c σ R).map g).sum

private theorem exp_work (g : Link → ℝ) (E : List Link) :
    exp (E.map g).sum = (E.map fun e => exp (g e)).prod := by
  induction E with
  | nil => simp
  | cons e E ih => simp only [List.map_cons, List.sum_cons, exp_add, ih, List.prod_cons]

private theorem exp_liveWork (params : Params) (g : Link → ℝ) (w : A → Point → ℝ) (c : Conf A)
    (σ : List (Op A)) (R : List (MaskedLayer A)) :
    exp (liveWork params g w c σ R) =
      liveProduct params (fun e => exp (g e)) (fun i p => exp (w i p - 1)) c σ R := by
  rw [liveWork, exp_add, exp_sum, exp_work, liveProduct]
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  split <;> simp

/-- The increment is the charge for physical contacts and the
incoming wires closed at this step. -/
theorem JointLaw.Records.liveWork_cons (K : κ.Records params) {g : Link → ℝ}
    (hg : ∀ p, g (p, p) = 0) (w : A → Point → ℝ) (c : Conf A) (o : Op A)
    (j : A → F2) (r : List (Op A)) (R : List (MaskedLayer A)) :
    liveWork params g w c (o :: r) (K.layer c o j :: R) =
      ((contacts c.pos o).map g).sum + (∑ i ∈ coupled o, (w i (c.pos i) - 1)) +
        liveWork params g (advanceWeight (fun e => 1 + g e) c o j w)
          ((Machine params A).next c o) r R := by
  apply exp_injective
  rw [exp_liveWork, K.liveProduct_cons _ (by simp [hg]), exp_add, exp_add, exp_work, exp_sum]
  erw [exp_liveWork params g _ _ r R]
  congr 2
  funext i p
  by_cases hj : j i = 0 <;> by_cases hi : i ∈ coupled o <;>
    simp [advanceWeight, hj, hi]

theorem liveWork_start (params : Params) (g : Link → ℝ) (c : Conf A)
    (σ : List (Op A)) (R : List (MaskedLayer A)) :
    liveWork params g (fun _ _ => 1) c σ R = ((wireNetwork params c σ R).map g).sum := by
  simp [liveWork]

theorem liveWork_stop (params : Params) (g : Link → ℝ) (w : A → Point → ℝ) (c : Conf A) :
    liveWork params g w c [] [] = ∑ i, (w i (c.pos i) - 1) := by
  simp [liveWork, intactFuture, nextContact, wireNetwork]

theorem contacts_work {c : Conf A} {o : Op A} {g : Link → ℝ} {a : ℝ}
    (hv : (Machine params A).valid c o = true)
    (he : ∀ e, length e ≤ contactLength params → g e ≤ a) :
    ((contacts c.pos o).map g).sum ≤ a * czCount o := by
  have hc : (contacts c.pos o).length = czCount o := by
    cases o <;> simp [contacts, czCount, pulseLinks]
  refine (List.sum_le_sum (g := fun _ => a) (fun e h => he e (contacts_length hv h))).trans_eq ?_
  simp [hc, mul_comm]

end AtomArray.Transport.PhaseNoise

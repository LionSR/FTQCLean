/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Degree bounds by mixed forward differences

A function has degree below `d` if all its `d`-fold differences, taken in
arbitrary directions, vanish. We give elementary closure rules and a
weighted cancellation identity for an affine grid. Unlike a bound on
the ordinary polynomial degree, this condition is preserved by arbitrary
additive postcomposition, including Frobenius and trace.
-/

open Finset fwdDiff

namespace fwdDiff

variable {V W U : Type*} [AddCommMonoid V] [AddCommGroup W] [AddCommGroup U]
  {m n : ℕ} {f g : V → W}

/-- Vanishing of all mixed differences of the specified order. -/
def DegreeLT : ℕ → (V → W) → Prop
  | 0, f => f = 0
  | n + 1, f => ∀ h, DegreeLT n (Δ_[h] f)

namespace DegreeLT

theorem zero (n : ℕ) : DegreeLT n (0 : V → W) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DegreeLT]
    intro h
    simpa only [show Δ_[h] (0 : V → W) = 0 by ext; simp [fwdDiff]] using ih

theorem const (n : ℕ) (c : W) : DegreeLT (n + 1) (fun _ : V => c) := by
  rw [DegreeLT]
  intro h
  rw [fwdDiff_const]
  exact zero n

theorem mono (hf : DegreeLT m f) (hle : m ≤ n) : DegreeLT n f := by
  induction m generalizing n f with
  | zero =>
    rw [DegreeLT] at hf
    exact hf.symm ▸ zero n
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [DegreeLT] at hf ⊢
      exact fun h => ih (hf h) (by omega)

theorem add (hf : DegreeLT n f) (hg : DegreeLT n g) : DegreeLT n (f + g) := by
  induction n generalizing f g with
  | zero =>
    rw [DegreeLT] at hf hg ⊢
    rw [hf,hg,add_zero]
  | succ n ih =>
    rw [DegreeLT] at hf hg ⊢
    intro h
    rw [fwdDiff_add]
    exact ih (hf h) (hg h)

theorem shift (hf : DegreeLT n f) (y : V) : DegreeLT n (fun x => f (x + y)) := by
  induction n generalizing f with
  | zero =>
    rw [DegreeLT] at hf ⊢
    rw [hf]
    rfl
  | succ n ih =>
    rw [DegreeLT] at hf ⊢
    intro h
    have he : Δ_[h] (fun x => f (x + y)) = fun x => Δ_[h] f (x + y) := by
      ext x
      simp only [fwdDiff,add_right_comm x h y]
    rw [he]
    exact ih (hf h)

theorem map (hf : DegreeLT n f) (a : W →+ U) : DegreeLT n (fun x => a (f x)) := by
  induction n generalizing f with
  | zero =>
    rw [DegreeLT] at hf ⊢
    ext x
    simp [hf]
  | succ n ih =>
    rw [DegreeLT] at hf ⊢
    intro h
    change DegreeLT n (fun x => a (f (x + h)) - a (f x))
    simpa only [fwdDiff,map_sub] using ih (hf h)

theorem pi {I : Type*} {u : V → I → W} (hu : ∀ i, DegreeLT n (fun x => u x i)) :
    DegreeLT n u := by
  induction n generalizing u with
  | zero =>
    rw [DegreeLT]
    ext x i
    exact congrFun (show (fun x => u x i) = 0 from hu i) x
  | succ n ih =>
    rw [DegreeLT]
    intro h
    exact ih fun i => (show ∀ h, DegreeLT n (Δ_[h] (fun x => u x i)) from hu i) h

variable {R : Type*} [CommRing R]

theorem mul {m n : ℕ} {a b : V → R} (ha : DegreeLT (m + 1) a) (hb : DegreeLT (n + 1) b) :
    DegreeLT (m + n + 1) (fun x => a x * b x) := by
  rw [DegreeLT]
  intro h
  have he : Δ_[h] (fun x => a x * b x) =
      (fun x => Δ_[h] a x * b (x + h)) + (fun x => a x * Δ_[h] b x) := by
    ext x
    simp only [fwdDiff,Pi.add_apply]
    ring
  rw [he]
  apply add
  · have hd : DegreeLT m (Δ_[h] a) := ha h
    cases m with
    | zero =>
      rw [DegreeLT] at hd
      simp only [hd,Pi.zero_apply,zero_mul]
      exact zero _
    | succ m =>
      rw [Nat.succ_add]
      exact mul hd (hb.shift h)
  · have hd : DegreeLT n (Δ_[h] b) := hb h
    cases n with
    | zero =>
      rw [DegreeLT] at hd
      simp only [hd,Pi.zero_apply,mul_zero]
      exact zero _
    | succ n => exact mul ha hd
termination_by m + n

theorem identity : DegreeLT 2 (fun x : R => x) := by
  rw [DegreeLT]
  intro h
  change DegreeLT 1 (fun x => x + h - x)
  simp only [add_sub_cancel_left]
  exact const 0 h

theorem pow (j : ℕ) : DegreeLT (j + 1) (fun x : R => x ^ j) := by
  induction j with
  | zero => simpa only [pow_zero] using (const (V := R) 0 (1 : R))
  | succ j ih =>
    simp only [pow_succ]
    exact ih.mul identity

/-- A weighted affine grid annihilates functions of degree below
its dimension. The directions may be dependent, and the one-coordinate
increments need not be linear. Only the zero sum of the weights matters. -/
theorem sum_grid {B : Type*} [Fintype B] (w : B → R) (hw : ∑ b, w b = 0)
    {a : V → R} (ha : DegreeLT n a) (y : V) (u : Fin n → B → V) :
    ∑ x : Fin n → B, (∏ i, w (x i)) * a (y + ∑ i, u i (x i)) = 0 := by
  induction n generalizing a with
  | zero =>
    rw [DegreeLT] at ha
    simp [ha]
  | succ n ih =>
    let z := fun x : Fin n → B => y + ∑ i, u i.succ (x i)
    let W := fun x : Fin n → B => ∏ i, w (x i)
    have he (b : B) :
        ∑ x, W x * a (z x + u 0 b) = ∑ x, W x * a (z x) := by
      have h := ih (a := Δ_[u 0 b] a) (ha (u 0 b)) (fun i => u i.succ)
      simpa only [W,z,fwdDiff,mul_sub,sum_sub_distrib,sub_eq_zero] using h
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => B)).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.sum_univ_succ,
      Fin.cons_zero,Fin.cons_succ]
    calc
      _ = ∑ b, w b * ∑ x, W x * a (z x + u 0 b) := by
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        dsimp only [W,z]
        rw [mul_assoc,add_comm (u 0 b),add_assoc]
      _ = 0 := by simp only [he,← sum_mul,hw,zero_mul]

end DegreeLT

end fwdDiff

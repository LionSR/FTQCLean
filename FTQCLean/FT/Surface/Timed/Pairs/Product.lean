/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Detector

/-!
# Simultaneous tensor factors and all spectator tapes

An arbitrary real-valued test sees the same output bit and Kraus
matrix. The proof expands the private tape without any assumption
on the input or the noise.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (MemTape MergeTape RegOp Sheet side)
open Relay (Packet)
variable {n w m K u : ℕ}

noncomputable def reduce {A : Type} (P : Run n m A) (f : A → RegOp n m → ℝ) :=
  ∑ r, f (P.value r) (P.op r)

theorem reduce_seq {A B : Type} (P : Run n m A) (Q : Run n m B)
    (f : B → RegOp n m → ℝ) :
    reduce (P.thenDo Q) f =
      reduce P (fun _ U => reduce Q (fun b V => f b (V * U))) := by
  simp only [reduce, Process.thenDo, Process.bind]
  exact Fintype.sum_sigma _

theorem reduce_done {A : Type} (a : A) (f : A → RegOp n m → ℝ) :
    reduce (Process.ret _ a) f = f a 1 := by
  change (∑ _ : Unit, f a 1) = _
  simp

namespace Pairs

variable (e : Pairs n w) (s : Fin (w + 1) → Line m)

noncomputable def factor (i : Fin (w + 1)) (t : MemTape m m) : RegOp n m :=
  e.placed i ((s i).hold t)

noncomputable def product (p : Fin u → Fin (w + 1)) (t : Fin u → MemTape m m) : RegOp n m :=
  ((List.finRange u).reverse.map fun i => e.factor s (p i) (t i)).prod

theorem prod_next (p : Fin (u + 1) → Fin (w + 1)) (t : Fin (u + 1) → MemTape m m) :
    e.product s p t =
      e.product s (fun i => p i.succ) (fun i => t i.succ) * e.factor s (p 0) (t 0) := by
  simp [product, List.finRange_succ, List.map_reverse, Function.comp_def]

theorem reduce_one (i : Fin (w + 1)) (f : Unit → RegOp n m → ℝ) :
    reduce (memory (s i) (e.apart i)) f = ∑ t, f () (e.factor s i t) := rfl

theorem reduce_all (p : Fin u → Fin (w + 1)) (l : List (Fin (w + 1)))
    (f : Unit → RegOp n m → ℝ) :
    reduce (protect e s ((List.finRange u).map p ++ l)) f =
      ∑ t : Fin u → MemTape m m,
        reduce (protect e s l) (fun _ U => f () (U * e.product s p t)) := by
  induction u generalizing f with
  | zero =>
    rw [List.finRange_zero, List.map_nil, List.nil_append, Fintype.sum_unique]
    simp only [product, List.finRange_zero, List.reverse_nil, List.map_nil, List.prod_nil,
      Matrix.mul_one]
  | succ u ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.cons_append, protect,
      reduce_seq, e.reduce_one]
    conv_rhs =>
      rw [← (Fin.consEquiv fun _ : Fin (u + 1) => MemTape m m).sum_comp,
        Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [ih]
    simp only [prod_next, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      Matrix.mul_assoc]
    rfl

end Pairs

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

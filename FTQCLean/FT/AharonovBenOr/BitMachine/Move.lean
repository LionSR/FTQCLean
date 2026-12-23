/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Scan

/-!
# Moving a bit string to a second stack in linear time
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

theorem Runs.write_main (x h u v : Bits) (b : Bool) :
    Runs (Block.push main b) (store x h u v) (store (b :: x) h u v) 1 := by
  simpa only [store_main, set_main] using Runs.push (store x h u v) main b

theorem Runs.write_keep (x h u v : Bits) (b : Bool) :
    Runs (Block.push keep b) (store x h u v) (store x (b :: h) u v) 1 := by
  simpa only [store_keep, set_keep] using Runs.push (store x h u v) keep b

theorem Runs.write_tmp (x h u v : Bits) (b : Bool) :
    Runs (Block.push tmp b) (store x h u v) (store x h (b :: u) v) 1 := by
  simpa only [store_tmp, set_tmp] using Runs.push (store x h u v) tmp b

theorem Runs.write_aux (x h u v : Bits) (b : Bool) :
    Runs (Block.push aux b) (store x h u v) (store x h u (b :: v)) 1 := by
  simpa only [store_aux, set_aux] using Runs.push (store x h u v) aux b

theorem Runs.drop_main (x h u v : Bits) (b : Bool) :
    Runs (Block.pop main) (store (b :: x) h u v) (store x h u v) 1 := by
  simpa only [store_main, set_main, List.tail_cons]
    using Runs.pop (store (b :: x) h u v) main

theorem Runs.drop_keep (x h u v : Bits) (b : Bool) :
    Runs (Block.pop keep) (store x (b :: h) u v) (store x h u v) 1 := by
  simpa only [store_keep, set_keep, List.tail_cons]
    using Runs.pop (store x (b :: h) u v) keep

def Block.move (i j : Lane) := scan i (Block.push j)

theorem Runs.transfer {i j : Lane} (hne : i ≠ j) (s : Store) :
    Runs (Block.move i j) s
      (Function.update (Function.update s i []) j ((s i).reverse ++ s j))
      (4 * (s i).length + 1) := by
  generalize he : s i = x
  induction x generalizing s with
  | nil =>
    have hs : Function.update s i [] = s := by rw [← he, Function.update_eq_self]
    rw [List.reverse_nil, List.nil_append, hs, Function.update_eq_self]
    exact Runs.scan_nil he
  | cons b x ih =>
    let r := Function.update s i x
    let t := Function.update r j (b :: r j)
    have ht : t i = x := by simp [t, r, hne]
    have hp : Runs (Block.push j b) (Function.update s i (s i).tail) t 1 := by
      rw [he, List.tail_cons]
      exact Runs.push r j b
    have h := Runs.scan_cons (i := i) (f := Block.push j) (s := s)
      (b := b) (by rw [he]; rfl) hp (ih t ht)
    have hr : Function.update t i [] =
        Function.update (Function.update s i []) j (b :: r j) := by
      unfold t r
      rw [Function.update_comm hne.symm, Function.update_idem]
    apply Runs.mono _ (by
      simp only [List.length_cons]
      omega : 1 + (1 + (1 + 1) + (4 * x.length + 1)) ≤ 4 * (b :: x).length + 1)
    simpa only [Block.move, hr, Function.update_idem, show t j = b :: s j by simp [t, r, hne.symm],
      List.reverse_cons, List.append_assoc, List.singleton_append] using h

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

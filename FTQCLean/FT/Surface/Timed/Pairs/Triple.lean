/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Product
import FTQCLean.FT.Surface.Timed.Pairs.Joint

/-!
# Padding the factory on a perfect matching

A halted subroutine still protects all six live patches. Its three
parallel pair operations fit the same elapsed scan and feedback
schedule as a non-padding instruction.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (MemTape MergeTape RegOp)
open Relay (Packet)
variable {m : ℕ} (s : Ports m)

def triples : Pairs 6 2 := Pairs.regular rfl

theorem pad_pair (i : Fin 3) (f : Unit → RegOp 6 m → ℝ) :
    reduce (pair s 6 i) f =
      ∑ t, f () (triples.placed i ((s i.succ).hold t)) := by
  have h : 2 * i.val + 1 < 6 := by omega
  rw [pair, dite_eq_left h]
  have a : Cycle.left 6 i h = triples (i, false) := by
    apply Fin.ext
    change 2 * i.val = i.val * 2 + 0
    omega
  have b : Cycle.right 6 i h = triples (i, true) := by
    apply Fin.ext
    change 2 * i.val + 1 = i.val * 2 + 1
    omega
  unfold reduce
  refine sum_congr rfl fun t _ => ?_
  change f () ((s i.succ).recover (Cycle.left 6 i h) (Cycle.right 6 i h) t) = _
  rw [a, b]
  rfl

noncomputable def three (a b c : MemTape m m) : Fin 3 → LocalOp m :=
  ![(s 1).hold a, (s 2).hold b, (s 3).hold c]

theorem pad_parallel (l : List (Fin 3)) (h : l.Perm (List.finRange 3))
    (f : Unit → RegOp 6 m → ℝ) :
    reduce (sweep s 6) f =
      ∑ a, ∑ b, ∑ c, f () (triples.joint (three s a b c) l) := by
  rw [sweep, reduce_seq, pad_pair]
  simp only [reduce_seq, pad_pair]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  have h' : l.Perm [2, 1, 0] := h.trans (List.reverse_perm (List.finRange 3)).symm
  rw [triples.order _ h']
  simp only [Pairs.joint, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Matrix.mul_one, Matrix.mul_assoc]
  rfl

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

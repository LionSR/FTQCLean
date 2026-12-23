/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Move

/-!
# Tagged fields and parsing a delimited sequence
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

def tag (x : Bits) : Bits := x.flatMap (fun b => [true, b])

def pair (x y : Bits) : Bits := tag x ++ false :: y

def both (a : α → Bits) (b : β → Bits) (p : α × β) := pair (a p.1) (b p.2)

@[simp] theorem pair_empty (y : Bits) : pair [] y = false :: y := rfl

@[simp] theorem pair_cons (b : Bool) (x y : Bits) :
    pair (b :: x) y = true :: b :: pair x y := rfl

@[simp] theorem pair_length (x y : Bits) :
    (pair x y).length = 2 * x.length + 1 + y.length := by
  induction x with
  | nil => simp [Nat.add_comm]
  | cons b x ih => simp only [pair_cons, List.length_cons, ih]; omega

theorem tag_rev_cons (b : Bool) (x h : Bits) :
    tag (b :: x).reverse ++ h = tag x.reverse ++ true :: b :: h := by
  simp [tag, List.flatMap_append]

def Block.each (i : Lane) (f : Bool → Block) :=
  loop i top ((pop i).seq (takeBit i f))

def Block.decode (i : Lane) (f : Bool → Block) := (each i f).seq (pop i)

variable {s r t : Store} {i : Lane} {b : Bool} {f : Bool → Block}

theorem Runs.decode_nil (he : s i = false :: h) :
    Runs (decode i f) s (Function.update s i h) (1 + 1) := by
  refine Runs.seq (u := s) (Runs.stop (by rw [he]; rfl)) ?_
  simpa only [he, List.tail_cons] using Runs.pop s i

theorem Runs.each_cons (he : s i = true :: b :: h)
    (hf : Runs (f b) (Function.update s i h) r n) (hh : Runs (each i f) r t m) :
    Runs (each i f) s t (4 + n + m) := by
  have hr : Runs (takeBit i f) (Function.update s i (s i).tail) r (1 + (1 + n)) := by
    apply Runs.read (b := b)
    · rw [Function.update_self, he]
      rfl
    · simpa only [Function.update_self, Function.update_idem, he, List.tail_cons] using hf
  rw [show 4 + n + m = 1 + (1 + (1 + (1 + n)) + m) by omega]
  exact Runs.more (by rw [he]; rfl) ((Runs.pop _ _).seq hr) hh

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

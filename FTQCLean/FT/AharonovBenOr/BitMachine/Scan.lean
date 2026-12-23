/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Fast

/-!
# Reading a single bit and scanning a stack
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

@[simp] theorem store_main (x h u v : Bits) : store x h u v main = x := rfl

@[simp] theorem set_main (x h u v y : Bits) :
    Function.update (store x h u v) main y = store y h u v := by
  funext i
  cases i <;> rfl

@[simp] theorem store_keep (x h u v : Bits) : store x h u v keep = h := rfl

@[simp] theorem set_keep (x h u v y : Bits) :
    Function.update (store x h u v) keep y = store x y u v := by
  funext i
  cases i <;> rfl

@[simp] theorem store_tmp (x h u v : Bits) : store x h u v tmp = u := rfl

@[simp] theorem set_tmp (x h u v y : Bits) :
    Function.update (store x h u v) tmp y = store x h y v := by
  funext i
  cases i <;> rfl

@[simp] theorem store_aux (x h u v : Bits) : store x h u v aux = v := rfl

@[simp] theorem set_aux (x h u v y : Bits) :
    Function.update (store x h u v) aux y = store x h u y := by
  funext i
  cases i <;> rfl

def top (v : Option Bool) := v.getD false

def Block.takeBit (i : Lane) (f : Bool → Block) :=
  branch i top ((pop i).seq (f true)) ((pop i).seq (f false))

def Block.scan (i : Lane) (f : Bool → Block) := loop i Option.isSome (takeBit i f)

variable {s r t : Store} {i : Lane} {b : Bool} {f : Bool → Block}

theorem Runs.read (he : (s i).head? = some b)
    (hf : Runs (f b) (Function.update s i (s i).tail) t n) :
    Runs (takeBit i f) s t (1 + (1 + n)) := by
  cases b
  · exact Runs.right (by rw [he]; rfl) ((Runs.pop _ _).seq hf)
  · exact Runs.left (by rw [he]; rfl) ((Runs.pop _ _).seq hf)

theorem Runs.scan_nil (he : s i = []) : Runs (scan i f) s s 1 :=
  Runs.stop (by rw [he]; rfl)

theorem Runs.scan_cons (he : (s i).head? = some b)
    (hf : Runs (f b) (Function.update s i (s i).tail) r n)
    (hh : Runs (scan i f) r t m) :
    Runs (scan i f) s t (1 + (1 + (1 + n) + m)) :=
  Runs.more (by rw [he]; rfl) (Runs.read he hf) hh

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

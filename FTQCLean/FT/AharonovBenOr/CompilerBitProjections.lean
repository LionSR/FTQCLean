/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitPair

/-!
# Projection, skipping a field and compositional substitution
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

theorem Runs.field (x y h u : Bits) :
    Runs (each main (Block.push tmp)) (store (pair x y) h u [])
      (store (false :: y) h (x.reverse ++ u) []) (5 * x.length + 1) := by
  induction x generalizing u with
  | nil => exact Runs.stop rfl
  | cons b x ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hs : Runs (Block.push tmp b)
        (Function.update (store (pair (b :: x) y) h u []) main (pair x y))
        (store (pair x y) h (b :: u) []) 1 := by
      rw [set_main]
      exact Runs.write_tmp _ _ _ _ _
    apply (Runs.each_cons (i := main) (s := store (pair (b :: x) y) h u [])
      (f := Block.push tmp) (b := b) rfl hs (ih (b :: u))).mono
    rw [List.length_cons]
    omega

def Block.first := ((decode main (push tmp)).seq clear).seq (move tmp main)

theorem Runs.first (x y h : Bits) :
    Runs Block.first (store (pair x y) h [] []) (store x h [] [])
      (10 * (pair x y).length + 5) := by
  have hx := Runs.field x y h []
  rw [List.append_nil] at hx
  have ht := Runs.transfer (by decide : tmp ≠ main) (store [] h x.reverse [])
  simp only [set_tmp, set_main, store_tmp, store_main, List.reverse_reverse,
    List.append_nil, List.length_reverse] at ht
  apply (((hx.seq (Runs.drop_main _ _ _ _ _)).seq (Runs.clear _ _ _ _)).seq ht).mono
  rw [pair_length]
  omega

theorem Runs.skip (x y h u : Bits) :
    Runs (each main (fun _ => Block.nop)) (store (pair x y) h u [])
      (store (false :: y) h u []) (5 * x.length + 1) := by
  induction x with
  | nil => exact Runs.stop rfl
  | cons b x ih =>
    have hs : Runs Block.nop
        (Function.update (store (pair (b :: x) y) h u []) main (pair x y))
        (store (pair x y) h u []) 1 := by
      rw [set_main]
      exact Runs.nop _
    apply (Runs.each_cons (i := main) (s := store (pair (b :: x) y) h u [])
      (f := fun _ => Block.nop) (b := b) rfl hs ih).mono
    rw [List.length_cons]
    omega

theorem Fast.fst {a : α → Bits} {b : β → Bits} : Fast (both a b) a Prod.fst := by
  refine ⟨(Bound.same _).mono ?_, Block.first, _, Bound.affine _ 10 5,
    fun _ _ => Runs.first _ _ _⟩
  intro i
  simp only [length, both, pair_length]
  omega

theorem Fast.snd {a : α → Bits} {b : β → Bits} : Fast (both a b) b Prod.snd := by
  refine ⟨(Bound.same _).mono ?_, decode main (fun _ => Block.nop), _,
    Bound.affine _ 5 2, ?_⟩
  · intro i
    simp only [length, both, pair_length]
    omega
  intro p h
  apply ((Runs.skip (a p.1) (b p.2) h []).seq (Runs.drop_main _ _ _ _ _)).mono
  simp only [length, both, pair_length]
  omega

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

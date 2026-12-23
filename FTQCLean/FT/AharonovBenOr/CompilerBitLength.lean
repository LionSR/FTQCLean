/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitList

/-!
# Computing a unary list length with linear bit cost
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def Block.count := loop main top
  (((pop main).seq (decode main (fun _ => nop))).seq (push tmp true))

def Block.measure := (count.seq (pop main)).seq (move tmp main)

theorem Runs.count (a : α → Bits) (l : List α) (h u : Bits) :
    Runs Block.count (store (lists a l) h u [])
      (store [false] h (unary l.length ++ u) []) (3 * (lists a l).length) := by
  induction l generalizing u with
  | nil => exact (Runs.stop (B := ((Block.pop main).seq (decode main
      (fun _ => Block.nop))).seq (Block.push tmp true)) (i := main) (p := top)
      (s := store [false] h u []) rfl).mono (by rw [lists_nil]; decide)
  | cons x l ih =>
    have hh := ih (true :: u)
    have hu : unary (x :: l).length ++ u = unary l.length ++ true :: u := by
      rw [List.length_cons, unary, List.replicate_succ', List.append_assoc,
        List.singleton_append]
      rfl
    rw [hu]
    have hx : Runs (each main (fun _ => Block.nop))
        (store (pair (a x) (lists a l)) h u [])
        (store (false :: lists a l) h u []) (5 * (a x).length + 1) :=
      Runs.skip _ _ _ _
    apply (Runs.more (p := top) (i := main) rfl
      (((Runs.drop_main _ _ _ _ true).seq
        (hx.seq (Runs.drop_main _ _ _ _ _))).seq (Runs.write_tmp _ _ _ _ _)) hh).mono
    rw [lists_cons]
    omega

theorem Runs.measure (a : α → Bits) (l : List α) (h : Bits) :
    Runs Block.measure (store (lists a l) h [] []) (store (unary l.length) h [] [])
      (7 * (lists a l).length + 2) := by
  have he := Runs.count a l h []
  rw [List.append_nil] at he
  have hm := Runs.transfer (by decide : tmp ≠ main) (store [] h (unary l.length) [])
  simp only [set_tmp, set_main, store_tmp, store_main, unary, List.reverse_replicate,
    List.append_nil, List.length_replicate] at hm
  apply ((he.seq (Runs.drop_main _ _ _ _ _)).seq hm).mono
  have := count_le a l
  omega

theorem Fast.list_length (a : α → Bits) : Fast (lists a) unary List.length := by
  refine ⟨(Bound.same _).mono ?_, Block.measure, _, Bound.affine _ 7 2,
    fun _ _ => Runs.measure _ _ _⟩
  intro l
  rw [unary_length]
  exact count_le a l

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

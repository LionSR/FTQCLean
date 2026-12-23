/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Format

/-!
# Printing concatenations, cell expansions and durations in polynomial time
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

structure Printed (u : ℕ → Script G A B) : Prop where
  ticks : Fast unary unary fun k => (u k).ticks
  code : ∀ a, Fast unary (file a) fun k => encode (u k)

theorem Printed.fixed (u : Script G A B) : Printed (fun _ => u) :=
  ⟨Fast.const _, fun _ => Fast.const _⟩

theorem Printed.thenDo {u : ℕ → Script G A B} {v : ℕ → Script G B C}
    (hu : Printed u) (hv : Printed v) : Printed fun k => (u k).thenDo (v k) := by
  constructor
  · simp only [Net.ticks]
    exact Fast₂.add.comp hu.ticks hv.ticks
  intro a
  simp only [encode]
  exact Fast₂.append.comp (Fast₂.append.comp (hu.code a) (hv.code a)) (Fast.const _)

theorem fixed_expansion {w : ℕ → List (Fin m)} (h : Fast unary (word m) w)
    (a : E → Bits) (f : Fin m → List E) : Fast unary (lists a) fun k => (w k).flatMap f :=
  h.flatMap ((Fast.fixed f (lists a)).comp Fast.snd)

theorem fixed_sum {w : ℕ → List (Fin m)} (h : Fast unary (word m) w) (f : Fin m → ℕ) :
    Fast unary unary fun k => ((w k).map f).sum := by
  have ha := fixed_expansion h flag fun i => List.replicate (f i) true
  apply ((Fast.list_length _).comp ha).of_eq
  intro k
  induction w k with
  | nil => rfl
  | cons i s ih =>
    rw [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.map_cons,
      List.sum_cons]

open Program

variable {L : Layout Q E} [Fintype E] [DecidableEq E]
    {S : Set (Matrix.unitaryGroup E ℂ)} (B : Builder G L S w)

theorem assemble_time (u : List (Fin B.m)) :
    (B.assemble u).time = B.empty.time + (u.map fun i => (B.cell i).time).sum := by
  induction u with
  | nil => simp [Builder.assemble]
  | cons i s ih =>
    rw [Builder.assemble, Program.seq_time, ih, List.map_cons, List.sum_cons]
    omega

theorem assemble_code (u : List (Fin B.m)) :
    encode (B.assemble u).net = encode B.empty.net ++
      u.reverse.flatMap (fun i => encode (B.cell i).net ++ [serial]) := by
  induction u with
  | nil => simp [Builder.assemble]
  | cons i s ih =>
    rw [Builder.assemble]
    change encode ((B.assemble s).net.thenDo (B.cell i).net) = _
    simp only [encode, ih, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]

theorem print_assemble {u : ℕ → List (Fin B.m)} (h : Fast unary (word B.m) u) :
    Printed fun k => (B.assemble (u k)).net := by
  constructor
  · apply (Fast₂.add.comp (Fast.const B.empty.time)
      (fixed_sum h (fun i => (B.cell i).time))).of_eq
    exact fun k => (assemble_time _ _).symm
  intro a
  have hr := (Fast.reverse _).comp h
  have hf := fixed_expansion hr (tokenCode a) (fun i => encode (B.cell i).net ++ [serial])
  apply (Fast₂.append.comp (Fast.const (encode B.empty.net)) hf).of_eq
  exact fun k => (assemble_code _ _).symm

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitRecursion

/-!
# Arithmetic on unary counters for lengths and indices
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

theorem Fast.unary_bound {f : α → ℕ} (hf : Fast a unary f) : Bound (length a) f :=
  hf.size.mono (by simp)

theorem Fast.succ : Fast unary unary Nat.succ :=
  ((Fast.identity unary).prefix [true]).change_output (fun _ => rfl)

theorem Fast.pred : Fast unary unary Nat.pred := by
  refine ⟨(Bound.same _).mono ?_, pop main, _, Bound.const _ 1, ?_⟩
  · intro n
    simp [length]
  intro n h
  cases n with
  | zero =>
    simpa only [store_main, set_main, unary_zero, List.tail_nil, Nat.pred_zero]
      using Runs.pop (store [] h [] []) main
  | succ n => exact Runs.drop_main _ _ _ _ true

theorem Fast.isZero : Fast unary flag (fun n => decide (n = 0)) := by
  obtain ⟨_, A, t, ht, ha⟩ := Fast.const (a := unary) (b := flag) false
  obtain ⟨_, B, s, hs, hb⟩ := Fast.const (a := unary) (b := flag) true
  refine ⟨Bound.const _ 1, branch main top A B, _,
    (Bound.const _ 1).add (ht.add hs), ?_⟩
  intro n h
  cases n with
  | zero => exact Runs.right rfl ((hb 0 h).mono (Nat.le_add_left _ _))
  | succ n =>
    simp only [Nat.succ_ne_zero, decide_false]
    exact Runs.left rfl ((ha _ h).mono (Nat.le_add_right _ _))

theorem Fast₂.sub : Fast₂ unary unary unary Nat.sub := by
  let S (p : ℕ × ℕ) (i : ℕ) := p.1 - i
  have h : Fast (both unary unary) unary Prod.fst := Fast.fst
  have hr := h.unary_bound
  apply Fast₂.mk
  exact Fast.iterate (s := S) Fast.snd h Fast.pred (fun _ _ _ => rfl)
    hr (fun x i _ => by rw [unary_length]; exact Nat.sub_le _ _)

theorem Fast₂.add : Fast₂ unary unary unary Nat.add := by
  let S (p : ℕ × ℕ) (i : ℕ) := p.1 + i
  have h : Fast (both unary unary) unary Prod.fst := Fast.fst
  have hr := h.unary_bound.add Fast.snd.unary_bound
  apply Fast₂.mk
  exact Fast.iterate (s := S) Fast.snd h Fast.succ (fun _ _ _ => rfl) hr
    (fun _ _ hi => by rw [unary_length]; exact Nat.add_le_add_left hi _)

theorem Fast₂.mul : Fast₂ unary unary unary Nat.mul := by
  let S (p : ℕ × ℕ) (i : ℕ) := p.1 * i
  have h : Fast (both unary unary) unary Prod.fst := Fast.fst
  have hr := h.unary_bound.mul Fast.snd.unary_bound
  have hf : Fast₂ (both unary unary) unary unary (fun p z => z + p.1) :=
    Fast₂.add.comp Fast.snd (h.comp Fast.fst)
  apply Fast₂.mk
  apply Fast.iterate_with (s := S) Fast.snd _ hf _ hr
  · intro p i hi
    rw [unary_length]
    exact Nat.mul_le_mul_left _ hi
  · simpa [S] using (Fast.const (a := both unary unary) (b := unary) 0)
  · intro p i _
    exact (Nat.mul_succ _ _).symm

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

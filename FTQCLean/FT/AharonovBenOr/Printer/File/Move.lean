/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Lists
import FTQCLean.FT.AharonovBenOr.Printer.File.Replace

/-!
# Polynomial bit time for changing every route and every gate
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {a : E → Bits} {b : F → Bits}

theorem row_fast (s : ℕ) : Fast unary (lists unary) (digitRow s) := by
  have h : Fast₂ unary unary unary fun i j => i * s + j :=
    Fast₂.add.comp (Fast₂.mul.comp Fast.fst (Fast.const s)) Fast.snd
  exact (Fast.const (List.range s)).map h

theorem stretch_fast (s : ℕ) : Fast (lists unary) (lists unary) (stretch s) :=
  (Fast.identity _).flatMap ((row_fast s).comp Fast.snd)

theorem route_fast (b : F → Bits) (s : ℕ) :
    Fast routeCode (file b) fun p => [.inr (p.1, stretch s p.2.1, stretch s p.2.2)] := by
  have hp := stretch_fast s
  have hr : Fast routeCode routeCode fun p => (p.1, stretch s p.2.1, stretch s p.2.2) :=
    Fast.fst.pair ((hp.comp (Fast.fst.comp Fast.snd)).pair (hp.comp (Fast.snd.comp Fast.snd)))
  exact single_fast ((Fast.inr routeCode).comp hr)

theorem replace_fast {c : E → List (Token F)} (h : Fast a (file b) c) (s : ℕ) :
    Fast (file a) (file b) (replace c s) := by
  have ht : Fast (tokenCode a) (file b) (change c s) := by
    apply (h.sum (route_fast _ s)).of_eq
    rintro (g | ⟨i, p, q⟩) <;> rfl
  exact (Fast.identity (file a)).flatMap (ht.comp Fast.snd)

theorem replace_time {c : E → ℕ → List (Token F)} (h : Fast₂ a unary (file b) c) (s : ℕ) :
    Fast₂ unary (file a) (file b) (fun k => replace (fun g => c g k) s) := by
  have hr : Fast₂ routeCode unary (file b)
      (fun p _ => [.inr (p.1, stretch s p.2.1, stretch s p.2.2)]) :=
    (route_fast b s).comp Fast.fst
  have ht : Fast₂ (tokenCode a) unary (file b)
      (fun t k => change (fun g => c g k) s t) := by
    apply (Fast₂.cases h hr).of_eq
    rintro (g | ⟨i, p, q⟩) k <;> rfl
  apply Fast₂.mk
  exact Fast.snd.flatMap (ht.comp Fast.snd (Fast.fst.comp Fast.fst))

theorem fixed_gate (e : E ≃ Fin n) (b : F → Bits) (c : E → List (Token F)) :
    Fast (symbol e) (file b) c := by
  have h := Fast.fixed (fun i => c (e.symm i)) (file b)
  apply (h.change_input (g := e) (c := symbol e) (fun _ => rfl)).of_eq
  intro i
  rw [Equiv.symm_apply_apply]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

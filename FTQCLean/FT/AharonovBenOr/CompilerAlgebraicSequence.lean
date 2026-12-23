/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitTime

/-!
# Generating all dyadic scales and charging intermediate lists
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open Fast (fst snd)

theorem Fast.values {v : ℕ → α} (hv : Fast unary a v) :
    Fast unary (lists a) fun k => List.ofFn (fun i : Fin k => v i) := by
  let s (_ : ℕ) (k : ℕ) := List.ofFn (fun i : Fin k => v i)
  let f (_ : ℕ) (p : ℕ × List α) := p.2 ++ [v p.1]
  have hf : Fast₂ unary (both unary (lists a)) (lists a) f :=
    Fast₂.append.comp (snd.comp snd)
      (Fast₂.cons.comp (hv.comp (fst.comp snd)) (Fast.const []))
  have h := Fast.identity unary
  obtain ⟨P, hp⟩ := hv.size
  have hr := h.unary_bound.record
    (show Bound (length unary) (fun n => P.eval (length unary n)) from ⟨P, fun _ => le_rfl⟩)
  refine Fast.recurse (s := s) h (Fast.const []) hf ?_ hr ?_
  · intro x i _
    simp only [f, s]
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  intro n i hi
  apply (lists_bound (n := P.eval (length unary n)) ?_).trans
  · simp only [s, List.length_ofFn]
    exact record_mono hi le_rfl
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  apply (hp j).trans
  apply monotone_eval
  simpa [length] using (j.isLt.le.trans hi)

theorem Fast.power_unary {k : α → ℕ} (h : Fast a unary k) (j : ℕ) :
    Fast a unary fun t => k t ^ j := by
  induction j with
  | zero => simpa using (Fast.const (a := a) (b := unary) 1)
  | succ j ih =>
    simp_rw [pow_succ]
    exact Fast₂.mul.comp ih h

theorem cutoff_fast (q : Data (Fin m) d) : Fast unary unary q.cutoff := by
  have h := Fast.identity unary
  have hp := Fast₂.mul.comp (Fast.const q.baseline) (Fast.succ.power_unary (3 * q.fan))
  exact Fast₂.add.comp (Fast₂.add.comp h (Fast.const (3 * q.b)))
    (Fast₂.mul.comp (Fast.const 2) (Fast₂.mul.comp Fast.succ hp))

theorem packet_fast {x : Input (Fin m) d} {y : ℕ → Grid d}
    (hx : Fast unary (array m (grid d)) x) (hy : Fast unary (grid d) y)
    (q : Data (Fin m) d) :
    Fast unary (tape m d) fun k => packet x y k (q.cutoff k) := by
  have h := Fast.succ.comp (cutoff_fast q)
  exact (Fast.identity _).pair ((hx.values.comp h).pair (hy.values.comp h))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

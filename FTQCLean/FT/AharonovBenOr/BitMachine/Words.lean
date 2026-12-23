/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Encoding

/-!
# Finite Cartesian products of gate-address lists
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open Fast (fst snd)

theorem cross_fast {f : Word (Fin m) → Word (Fin m) → Word (Fin m)}
    (hf : Fast₂ (word m) (word m) (word m) f) :
    Fast₂ (table m) (table m) (table m) (cross f) := by
  apply Fast₂.mk
  have h : Fast₂ (both (table m) (table m)) (word m) (table m)
      (fun p u => p.2.map (f u)) := by
    apply Fast₂.mk
    apply Fast.map (snd.comp fst)
    apply Fast₂.mk
    exact hf.comp (snd.comp fst) snd
  exact Fast.flatMap fst h

theorem chain_fast : Fast₂ (table m) (table m) (table m) (@chain (Fin m)) :=
  cross_fast Fast₂.append

theorem powers_fast (n : ℕ) : Fast (table m) (table m) (fun t => powers t n) := by
  induction n with
  | zero => exact Fast.const _
  | succ _ ih => exact chain_fast.comp (Fast.identity _) ih

theorem invert_fast (rev : Fin m → Fin m) : Fast (word m) (word m) (invert rev) :=
  (Fast.reverse _).addresses

theorem loop_fast (rev : Fin m → Fin m) :
    Fast₂ (word m) (word m) (word m) (loopWord rev) := by
  apply Fast₂.mk
  exact Fast₂.append.comp (Fast₂.append.comp (Fast₂.append.comp fst snd)
    ((invert_fast rev).comp fst)) ((invert_fast rev).comp snd)

theorem loops_fast (rev : Fin m → Fin m) (u : ℕ) :
    Fast (table m) (table m) (loops rev u) :=
  (powers_fast u).comp ((cross_fast (loop_fast rev)).comp (Fast.identity _) (Fast.identity _))

theorem lookup_fast : Fast₂ (history m) unary (table m) (@lookup (Fin m)) :=
  Fast₂.getD.comp ((Fast₂.get _).comp fst snd) (Fast.const [])

theorem cascade_fast {s : α → List (Table (Fin m))} {j : α → ℕ}
    (hs : Fast a (history m) s) (hj : Fast a unary j) (n : ℕ) :
    Fast a (table m) fun x => cascade (lookup (s x)) (j x) n := by
  induction n with
  | zero => exact Fast.const _
  | succ n ih =>
    exact chain_fast.comp (lookup_fast.comp hs (Fast₂.add.comp hj (Fast.const n))) ih

theorem trials_fast (q : Data (Fin m) d) :
    Fast₂ unary (history m) (table m) q.trials :=
  (loops_fast q.rev (d - 1)).comp (cascade_fast snd
    (Fast.half.comp fst) (3 * q.b))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

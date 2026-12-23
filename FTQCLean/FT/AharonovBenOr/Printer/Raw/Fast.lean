/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Recursion
import FTQCLean.FT.AharonovBenOr.Printer.File.Program

/-!
# Polynomial bit cost of the addressed pass and the growing panel widths
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap Entrance

variable (g : Adapter Q (words Y T)) {W : Alphabet T}
    (Z : Implementation (alphabet (g.gates G)) W n)
    (a : Adapter T (words X Q)) (L : Reader G S m)
    (P : Book G S m) (R : Reader G S m)

variable [Nonempty X] [Nonempty S] (e : G.Symbol ≃ Fin r)
    (b : (alphabet (g.gates G)).Symbol → Bits)
    {c : E → Bits} {j : E → ℕ} {u : E → Buffer G.Symbol} {l : E → ℕ}

theorem later_fast :
    Fast (file (symbol e)) (file b) (laterFile g G) :=
  (replace_fast (fixed_gate e b (ordinaryGate (g.gates G))) 1).comp (digits_fast g G e)

theorem power_fast (s : ℕ) (hs : 0 < s) (hj : Fast c unary j)
    (hp : Bound (FinitePrecision.BitTime.length c) fun x => 2 ^ j x) :
    Fast c unary fun x => s ^ j x := by
  refine Fast.iterate (s := fun _ i => s ^ i) hj (Fast.const 1)
    (Fast₂.mul.comp (Fast.identity _) (Fast.const s))
    (fun _ _ _ => (pow_succ _ _).symm) (fixed_exp s hp) ?_
  intro x i hi
  rw [unary_length]
  exact Nat.pow_le_pow_right hs hi

theorem raw_pass_fast (hu : Fast c (memory (symbol e)) u)
    (hl : Fast c unary l) (hj : Fast c unary j)
    (hp : Bound (FinitePrecision.BitTime.length c) fun x => 2 ^ j x) :
    Fast c (file b) fun x => rawPass g a L P R (l x) (Fintype.card S ^ j x) (u x) := by
  have hw := (register_fast b (firstFile g a L)).comp hl
    (power_fast (Fintype.card S) Fintype.card_pos hj hp)
  have hc := (grow_fast P e).comp (Fast.fst.comp (Fast.snd.comp hu))
  have hd := (end_fast P R e).comp (Fast.snd.comp (Fast.fst.comp hu))
    (Fast.snd.comp (Fast.snd.comp hu))
  exact (serial_fast b).comp
    ((serial_fast b).comp hw ((later_fast g e b).comp hc)) ((later_fast g e b).comp hd)

theorem raw_fast {d : E → ℕ} {f : E → List (Token G.Symbol)}
    (hf : Fast c (file (symbol e)) f) (hl : Fast c unary l) (hd : Fast c unary d)
    (hj : Fast c unary j) (hp : Bound (FinitePrecision.BitTime.length c) fun x => 2 ^ j x) :
    Fast c (file b) fun x => rawProtected g a L P R (j x) (l x) (d x) (f x) := by
  have i := Fast₂.mul.comp hl (Fast.const (Fintype.card X))
  have o := Fast₂.mul.comp hd (Fast.const (Fintype.card X))
  have hu := levels_fast P L R e ((i.pair o).pair (hf.pair (Fast.const []))) hj hp
  exact raw_pass_fast g a L P R e b hu hl hj hp

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

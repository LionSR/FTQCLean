/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Recursion
import FTQCLean.FT.AharonovBenOr.Printer.File.Move

/-!
# The full level transition is implemented by a fixed finite program
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def memory (a : E → Bits) := both (both unary unary) (both (file a) (file a))

theorem buffer_inj {a : E → Bits} (h : Function.Injective a) :
    Function.Injective (memory a) :=
  both_inj (both_inj unary_inj unary_inj) (both_inj (file_inj h) (file_inj h))

theorem complete_fast (a : E → Bits) : Fast (memory a) (file a) completeBuffer :=
  ((empty_fast _).comp (Fast.snd.comp Fast.snd)).cond
    (Fast.fst.comp Fast.snd)
    ((serial_fast a).comp (Fast.fst.comp Fast.snd) (Fast.snd.comp Fast.snd))

variable (P : Book G S m) (F R : Reader G S m) (e : G.Symbol ≃ Fin n)

theorem panel_fast (R : Reader G S m) (a : G.Symbol → Bits) :
    Fast unary (file a) (panelFile R) :=
  repeat_fast _ _

theorem grow_fast :
    Fast (file (symbol e)) (file (symbol e)) (growFile P) :=
  replace_fast (fixed_gate e _ (recipe P)) _

theorem end_fast :
    Fast₂ unary (file (symbol e)) (file (symbol e)) (endFile P R) := by
  have h := panel_fast R (symbol e)
  exact ((empty_fast _).comp Fast.snd).cond (h.comp Fast.fst)
    ((serial_fast _).comp ((grow_fast P e).comp Fast.snd) (h.comp Fast.fst))

theorem pass_fast : Fast (memory (symbol e)) (memory (symbol e)) (pass P F R) := by
  let a := symbol e
  have hl : Fast (memory a) unary (fun b => b.1.1) := Fast.fst.comp Fast.fst
  have hr : Fast (memory a) unary (fun b => b.1.2) := Fast.snd.comp Fast.fst
  have ht : Fast (memory a) unary (fun _ => Fintype.card S) := Fast.const _
  have hp := ((Fast₂.mul.comp hl ht).pair (Fast₂.mul.comp hr ht))
  have hu := (serial_fast a).comp ((panel_fast F a).comp hl)
    ((grow_fast P e).comp (Fast.fst.comp Fast.snd))
  have hv := (end_fast P R e).comp hr (Fast.snd.comp Fast.snd)
  exact hp.pair (hu.pair hv)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Protection
import FTQCLean.FT.AharonovBenOr.Computation.Press.Body
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Fast

/-!
# Time bounds for staged copying, digit selection and measured output
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Selector Press Seam

variable (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V : Alphabet T}

variable [Nonempty S] (P : Book G S m) (R : Reader G S m)

theorem body_fast {D : Type} {q : D → Bits} {j s n' b' : D → ℕ}
    (e : G.Symbol ≃ Fin n) (b : (InputMap.alphabet (g.gates (menu G x))).Symbol → Bits)
    {l k : D → List (Token G.Symbol)} (hj : Fast q unary j)
    (hb : Bound (length q) (fun d => 2 ^ j d))
    (hs : Fast q unary s) (hn : Fast q unary n') (hv : Fast q unary b')
    (hl : Fast q (file (symbol e)) l) (hk : Fast q (file (symbol e)) k) :
    Fast q (file b) (fun d => body x g a P R (j d) (s d) (n' d) (b' d) (l d) (k d)) := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  let _ := menu_finite G x
  let _ := Fintype.ofFinite (menu G x).Symbol
  let f := Fintype.equivFin (menu G x).Symbol
  have hh := power_fast (Fintype.card S) Fintype.card_pos hj hb
  have hc := array_fast G x g a b hs hn hh
  have hu := later_fast g f b
  have he := hu.comp ((candidates G x).fast e (symbol f))
  have hp := Fast₂.append.comp (Fast₂.append.comp hc (he.comp (internal_fast P e hl hj hb)))
    (Fast.const (b := file b) [adjacent])
  have hw := Fast₂.mul.comp hn (Fast₂.mul.comp (Fast.const (Fintype.card X)) hh)
  have hz := hu.comp ((switch_fast G x (symbol f)).comp hw hh)
  have ha := (serial_fast b).comp hp hz
  have ht := tail_fast P R e hj hb (Fast₂.mul.comp hv (Fast.const (Fintype.card X)))
  exact (serial_fast b).comp ((serial_fast b).comp ha (he.comp (internal_fast P e hk hj hb)))
    (he.comp ht)

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

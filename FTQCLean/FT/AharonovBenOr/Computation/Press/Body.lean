/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Pins
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Fast

/-!
# A polynomial program for the full selected circuit before deployment
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

variable (P : Book G S m) (R : Reader G S m) (x : Q)

def body (r t n b : ℕ) (l k : List (Token G.Symbol)) :=
  connectFile (G := G) x t (n * Fintype.card S ^ r) (Fintype.card S ^ r)
    ((growFile P)^[r] l) ((growFile P)^[r] k) (tailTape P R r b)

variable {D : Type} {a : D → Bits} {j s n' b' : D → ℕ}

theorem body_fast [Nonempty S] (e : G.Symbol ≃ Fin n)
    (b : (Selector.menu G x).Symbol → Bits)
    {l k : D → List (Token G.Symbol)} (hj : Fast a unary j)
    (hb : Bound (length a) (fun d => 2 ^ j d))
    (hs : Fast a unary s) (hn : Fast a unary n') (hv : Fast a unary b')
    (hl : Fast a (file (symbol e)) l) (hk : Fast a (file (symbol e)) k) :
    Fast a (file b) (fun d => body P R x (j d) (s d) (n' d) (b' d) (l d) (k d)) := by
  have hh := power_fast (Fintype.card S) Fintype.card_pos hj hb
  have hp := stage_fast G x e b hs (Fast₂.mul.comp hn hh) hh (internal_fast P e hl hj hb)
  have he := (candidates G x).fast e b
  exact (serial_fast b).comp
    ((serial_fast b).comp hp (he.comp (internal_fast P e hk hj hb)))
    (he.comp (tail_fast P R e hj hb hv))

theorem copies_fast_at [Nonempty S] (hj : Fast a unary j)
    (hb : Bound (length a) (fun d => 2 ^ j d)) (hs : Fast a unary s) :
    Fast a unary (fun d => copiesPer S (j d) (s d)) :=
  Fast₂.mul.comp (copies_fast.comp hs) (power_fast _ Fintype.card_pos hj hb)

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

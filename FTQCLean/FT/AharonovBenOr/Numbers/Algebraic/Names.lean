/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Complex
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Sequence

/-!
# Polynomial-time generation of the canonical finite descriptions
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

def Algebraic {E F : Type} (U : Matrix E F ℂ) := ∀ i j, IsAlgebraic ℤ (U i j)

theorem digit_fast {z : ℂ} (h : IsAlgebraic ℤ z) (hz : ‖z‖ ≤ 1) :
    Fast unary digitCode fun k => digit ((2 : ℂ) ^ k * z) := by
  have hr := round_fast (re_algebraic h) ((Complex.abs_re_le_norm _).trans hz)
  have hi := round_fast (im_algebraic h) ((Complex.abs_im_le_norm _).trans hz)
  apply (hr.pair hi).of_eq
  intro k
  rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow]
  simp only [digit, Complex.re_ofReal_mul, Complex.im_ofReal_mul]

variable {U : Matrix.specialUnitaryGroup (Fin d) ℂ}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
    {q : Data (Fin m) d}

theorem name_fast (h : Algebraic U.val) : Fast unary (grid d) (name U.val) :=
  Fast.make_grid fun i j => digit_fast (h i j) (entry_bound U i j)

theorem describe_fast (q : Data (Fin m) d)
    (hg : ∀ i, Algebraic (g i).val) (h : Algebraic U.val) :
    Fast unary (tape m d) (describe q g U) :=
  packet_fast (x := input g) (Fast.array fun i => name_fast (hg i)) (name_fast h) q

theorem addresses_fast (hq : Ready q g)
    (hg : ∀ i, Algebraic (g i).val) (h : Algebraic U.val) (on : Fin m → Bool) :
    Fast unary (word m) fun k => emit q on (describe q g U k) :=
  (emit_fast hq.offset.pos on).comp (describe_fast q hg h)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

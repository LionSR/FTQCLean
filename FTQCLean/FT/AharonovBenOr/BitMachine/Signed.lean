/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Encoding

/-!
# Signed pairs and complex integer arithmetic on binary digits
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open Fast (fst snd)

theorem signed_add : Fast₂ signed signed signed ((· + ·) : Signed → Signed → Signed) := by
  apply Fast₂.mk
  exact (Fast₂.binary_add.comp (fst.comp fst) (fst.comp snd)).pair
    (Fast₂.binary_add.comp (snd.comp fst) (snd.comp snd))

theorem signed_times : Fast₂ signed signed signed Signed.times := by
  apply Fast₂.mk
  exact (Fast₂.binary_add.comp (Fast₂.binary_mul.comp (fst.comp fst) (fst.comp snd))
    (Fast₂.binary_mul.comp (snd.comp fst) (snd.comp snd))).pair
    (Fast₂.binary_add.comp (Fast₂.binary_mul.comp (fst.comp fst) (snd.comp snd))
      (Fast₂.binary_mul.comp (snd.comp fst) (fst.comp snd)))

theorem signed_cut {p q : α → ℕ} {x : α → Signed} (hp : Fast a unary p)
    (hq : Fast a unary q)
    (hx : Fast a signed x) : Fast a signed fun y => Signed.cut (2 ^ p y) (2 ^ q y) (x y) :=
  (Fast₂.divPow.comp (Fast₂.mulPow.comp (fst.comp hx) hp) hq).pair
    (Fast₂.divPow.comp (Fast₂.mulPow.comp (snd.comp hx) hp) hq)

theorem signed_close (t : ℕ) : Fast₂ signed signed flag (Signed.close t) := by
  apply Fast₂.mk
  have u : Fast (both signed signed) binary fun p : Signed × Signed => p.1.1 + p.2.2 :=
    Fast₂.binary_add.comp (fst.comp fst) (snd.comp snd)
  have v : Fast (both signed signed) binary fun p : Signed × Signed => p.2.1 + p.1.2 :=
    Fast₂.binary_add.comp (fst.comp snd) (snd.comp fst)
  exact Fast.and
    (Fast₂.binary_le.comp u (Fast₂.binary_add.comp v (Fast.const t)))
    (Fast₂.binary_le.comp v (Fast₂.binary_add.comp u (Fast.const t)))

theorem digit_add : Fast₂ digitCode digitCode digitCode ((· + ·) : Digit → Digit → Digit) := by
  apply Fast₂.mk
  exact (signed_add.comp (fst.comp fst) (fst.comp snd)).pair
    (signed_add.comp (snd.comp fst) (snd.comp snd))

theorem digit_times : Fast₂ digitCode digitCode digitCode Digit.times := by
  apply Fast₂.mk
  have swap : Fast signed signed (@Prod.swap ℕ ℕ) := snd.pair fst
  exact (signed_add.comp (signed_times.comp (fst.comp fst) (fst.comp snd))
    (swap.comp (signed_times.comp (snd.comp fst) (snd.comp snd)))).pair
    (signed_add.comp (signed_times.comp (fst.comp fst) (snd.comp snd))
      (signed_times.comp (snd.comp fst) (fst.comp snd)))

theorem digit_cut {p q : α → ℕ} {x : α → Digit} (hp : Fast a unary p)
    (hq : Fast a unary q)
    (hx : Fast a digitCode x) :
    Fast a digitCode fun y => Digit.cut (2 ^ p y) (2 ^ q y) (x y) :=
  (signed_cut hp hq (fst.comp hx)).pair (signed_cut hp hq (snd.comp hx))

theorem digit_close (t : ℕ) : Fast₂ digitCode digitCode flag (Digit.close t) := by
  apply Fast₂.mk
  exact Fast.and ((signed_close t).comp (fst.comp fst) (fst.comp snd))
    ((signed_close t).comp (snd.comp fst) (snd.comp snd))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

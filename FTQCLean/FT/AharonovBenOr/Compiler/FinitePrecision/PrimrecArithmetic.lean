/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Search
import Mathlib.Computability.PartrecCode

/-!
# Primitive recursive integer arithmetic for dyadic evaluation
-/

open Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.Effective

noncomputable section

variable {d n j k a b c m : ℕ} {Γ α β δ : Type}
  [Primcodable α] [Primcodable β] [Primcodable δ] [Primcodable Γ]

open Primrec (fst snd nat_add nat_mul nat_div)

theorem pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem signed_add : Primrec₂ ((· + ·) : Signed → Signed → Signed) := by
  apply Primrec₂.mk
  exact (nat_add.comp (fst.comp fst) (fst.comp snd)).pair
    (nat_add.comp (snd.comp fst) (snd.comp snd))

theorem signed_times : Primrec₂ Signed.times := by
  apply Primrec₂.mk
  exact (nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
    (nat_mul.comp (snd.comp fst) (snd.comp snd))).pair
    (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
      (nat_mul.comp (snd.comp fst) (fst.comp snd)))

theorem signed_cut {p q : α → ℕ} {x : α → Signed} (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec x) : Primrec fun a => Signed.cut (p a) (q a) (x a) :=
  (nat_div.comp (nat_mul.comp (fst.comp hx) hp) hq).pair
    (nat_div.comp (nat_mul.comp (snd.comp hx) hp) hq)

theorem signed_close (t : ℕ) : Primrec₂ (Signed.close t) := by
  apply Primrec₂.mk
  have u : Primrec fun p : Signed × Signed => p.1.1 + p.2.2 :=
    nat_add.comp (fst.comp fst) (snd.comp snd)
  have v : Primrec fun p : Signed × Signed => p.2.1 + p.1.2 :=
    nat_add.comp (fst.comp snd) (snd.comp fst)
  exact Primrec.and.comp (Primrec.nat_le.comp u (nat_add.comp v (Primrec.const t))).decide
    (Primrec.nat_le.comp v (nat_add.comp u (Primrec.const t))).decide

theorem digit_add : Primrec₂ ((· + ·) : Digit → Digit → Digit) := by
  apply Primrec₂.mk
  exact (signed_add.comp (fst.comp fst) (fst.comp snd)).pair
    (signed_add.comp (snd.comp fst) (snd.comp snd))

theorem digit_times : Primrec₂ Digit.times := by
  apply Primrec₂.mk
  have swap : Primrec (@Prod.swap ℕ ℕ) := snd.pair fst
  exact (signed_add.comp (signed_times.comp (fst.comp fst) (fst.comp snd))
    (swap.comp (signed_times.comp (snd.comp fst) (snd.comp snd)))).pair
    (signed_add.comp (signed_times.comp (fst.comp fst) (snd.comp snd))
      (signed_times.comp (snd.comp fst) (fst.comp snd)))

theorem digit_cut {p q : α → ℕ} {x : α → Digit} (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec x) : Primrec fun a => Digit.cut (p a) (q a) (x a) :=
  (signed_cut hp hq (fst.comp hx)).pair (signed_cut hp hq (snd.comp hx))

theorem digit_close (t : ℕ) : Primrec₂ (Digit.close t) := by
  apply Primrec₂.mk
  exact Primrec.and.comp ((signed_close t).comp (fst.comp fst) (fst.comp snd))
    ((signed_close t).comp (snd.comp fst) (snd.comp snd))

end

end FTQCLean.AharonovBenOr.FinitePrecision.Effective

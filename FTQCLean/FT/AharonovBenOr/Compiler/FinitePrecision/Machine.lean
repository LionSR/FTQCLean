/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Tape
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Primrec

/-!
# Primitive recursive synthesis on finite data

The totality statement holds for every finite tape. Accuracy
is a separate property of a well formed input.
-/

open Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.Effective

noncomputable section

variable {d n j k a b c m : ℕ} {Γ α β δ : Type}
  [Primcodable α] [Primcodable β] [Primcodable δ] [Primcodable Γ]

open Primrec (fst snd nat_add nat_mul nat_div)

theorem tape_encoded : Encoded (@Tape.x m d) :=
  Primrec.fin_app.comp (Primrec.option_getD.comp (Primrec.list_getElem?.comp
    (fst.comp (snd.comp fst)) (fst.comp snd)) (Primrec.const 0)) (snd.comp snd)

theorem tape_target : Primrec₂ (@Tape.y m d) := by
  apply Primrec₂.mk
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp
    (snd.comp (snd.comp fst)) snd) (Primrec.const 0)

theorem machine_primrec (q : Data (Fin m) d) : Primrec (machine q) :=
  compile_rec q tape_encoded tape_target fst

theorem machine_computable (q : Data (Fin m) d) : Computable (machine q) :=
  (machine_primrec q).to_comp

end

end FTQCLean.AharonovBenOr.FinitePrecision.Effective

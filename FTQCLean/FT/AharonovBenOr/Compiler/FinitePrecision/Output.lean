/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Tape

/-!
# Output in physical gate addresses

The fixed bit mask suppresses entries representing an identity.
Every retained index addresses one of the original generators.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision

variable {d n j k a b c m : ℕ} {Γ : Type}

def clean (on : Fin m → Bool) (w : Word (Fin m)) : Word (Fin m) :=
  w.flatMap fun i => if on i then [i] else []

def emit (q : Data (Fin m) d) (on : Fin m → Bool) (p : Tape m d) :=
  clean on (machine q p)

theorem clean_length (on : Fin m → Bool) (w : Word (Fin m)) :
    (clean on w).length ≤ w.length := by
  induction w with
  | nil => simp [clean]
  | cons a w ih =>
    unfold clean at *
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    split <;> simp only [List.length_singleton, List.length_nil] <;> omega

end FTQCLean.AharonovBenOr.FinitePrecision

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Compiler

/-!
# A polynomial-time Turing machine for the finite tape interface

The map is total on all typed tapes. Precision contracts enter
only the separate proof of the approximation guarantee.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

theorem machine_fast {q : Data (Fin m) d} (hb : 1 ≤ q.b) :
    Fast (tape m d) (word m) (machine q) :=
  compile_fast hb gate_access target_access Fast.fst

theorem clean_fast (on : Fin m → Bool) : Fast (word m) (word m) (clean on) := by
  unfold clean
  refine Fast.flatMap (Fast.identity _) ?_
  apply Fast₂.mk
  exact (Fast.fixed (fun i => if on i then [i] else []) _).comp Fast.snd

theorem emit_fast {q : Data (Fin m) d} (hb : 1 ≤ q.b) (on : Fin m → Bool) :
    Fast (tape m d) (word m) (emit q on) :=
  (clean_fast on).comp (machine_fast hb)

theorem compiler_polytime {q : Data (Fin m) d} (hb : 1 ≤ q.b) (on : Fin m → Bool) :
    Nonempty (TM2ComputableInPolyTime (tape m d) (word m) (emit q on)) :=
  (emit_fast hb on).machine

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

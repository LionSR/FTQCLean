/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Theorem
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Synthesis

/-!
# Classical time and physical resources for the same timed compiler

This applies to the builders used by the field library and by
universal target synthesis. It charges the Turing machine for
producing the finite list of hardware instructions.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Program

noncomputable section

open PolynomialDensity FinitePrecision

variable {Q : Ports} {G : Alphabet Q} {X : Type} [Fintype X] [DecidableEq X]
  {L : Layout Q X} {S : Set (Matrix.unitaryGroup X ℂ)} {w k d : ℕ} {ε : ℝ}

local notation "Mat" => Matrix X X ℂ
local notation "Un" => Matrix.unitaryGroup X ℂ

open Turing FinitePrecision.BitTime

namespace Builder

variable (B : Builder G L S w)

theorem polytime :
    Nonempty (TM2ComputableInPolyTime (tape B.m B.d) (word B.m) (emit B.q B.on)) :=
  compiler_polytime B.ready.offset.pos _

theorem timed_polytime [Nonempty X] :
    ∃ (M : BitTime.Block) (p : Polynomial ℕ),
      ∀ (V : Un) (ε : ℝ), 0 < ε →
        (∃ t : Tape B.m B.d, t.1 = request ε ∧ ValidFor B.q B.e B.g V t) ∧
        ∀ t : Tape B.m B.d, t.1 = request ε → ValidFor B.q B.e B.g V t →
          Nonempty (TM2OutputsInTime M.bundle (tape B.m B.d t)
            (some (word B.m (emit B.q B.on t))) (p.eval (request ε))) ∧
          (B.assemble (emit B.q B.on t)).Within w (budget (w * B.charge) B.degree ε) ∧
          Diamond ((B.assemble (emit B.q B.on t)).channel.map -
            (KrausFamily.single V.val).map) ε := by
  obtain ⟨M, p, hp⟩ := run_budget B.ready.offset.pos B.on
  refine ⟨M, p, fun V ε hε => ⟨B.valid V ε, fun t ht hv => ⟨?_, B.correct hε ht hv⟩⟩⟩
  obtain ⟨U, μ, _, _, hh⟩ := hv
  rw [← ht]
  exact hp t (packet_size hh)

end Builder

end

end FTQCLean.AharonovBenOr.LevelReduction.Program

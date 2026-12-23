/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Theorem
import FTQCLean.FT.AharonovBenOr.BitMachine.Timed

/-!
# A finite instruction selector for the timed physical compiler

The machine reads just the gate number and precision. The same
output addresses control the channel, workspace, duration and size.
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

def Effective :=
  ∀ {l : ℕ} (V : Fin l → Un), (∀ i, Algebraic (V i).val) →
    ∃ (u : Fin l → ℕ → List (Fin B.m)) (M : BitTime.Block) (p : Polynomial ℕ),
      Fast₂ (index l) unary (word B.m) u ∧
      ∀ i k, Nonempty (TM2OutputsInTime M.bundle (requestCode l (i, k))
          (some (word B.m (u i k))) (p.eval k)) ∧
        (u i k).length ≤ B.q.baseline * (k + 1) ^ B.degree ∧
        (∀ ε : ℝ, 0 < ε → k = request ε →
          (B.assemble (u i k)).Within w (budget (w * B.charge) B.degree ε) ∧
          Diamond ((B.assemble (u i k)).channel.map - (KrausFamily.single (V i).val).map) ε)

theorem timed_algebraic [Nonempty X] (hs : AlgebraicSet S) : B.Effective := by
  intro l V hv
  obtain ⟨t, M, p, _, hf, h⟩ := B.book.run (V := V) B.ready hs hv
  refine ⟨fun i k => emit B.q B.on (t i k), M, p, hf, fun i k => ?_⟩
  obtain ⟨hk, hv, hp⟩ := h i k
  refine ⟨hp, ?_, fun _ hε he => B.correct hε (hk.trans he) hv⟩
  have hl := (clean_length B.on (machine B.q (t i k))).trans (B.ready.machine_length _)
  rw [hk] at hl
  exact hl

end Builder

end

end FTQCLean.AharonovBenOr.LevelReduction.Program

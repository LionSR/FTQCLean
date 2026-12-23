/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TargetChannel
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerPrecision

/-!
# Compiling a bounded mixed source onto arbitrary universal hardware

This gives the approximation and overhead conclusions of Theorem 7
at fixed local dimension. The proof constructs circuits of bounded
length and does not assert a search runtime for arbitrary complex data.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Target

variable {T : SetUp Q}

theorem approximation (h : T.Valid) (b : ℕ) :
    ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet Q, K.Bounded b →
      ∀ (J : Type) (A B : Ports) (u : Net K J A B),
        u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net (alphabet T) I A B),
        Entrance.Translation u v w d (min ε 1) ∧
        ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (g : Wire B Q → O),
          statDist (Entrance.expected v x g) (Entrance.expected u x g) ≤ ε / 2 := by
  obtain ⟨w, d, hw, hall⟩ := (complete T h).libraries b
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B u ht ε hε
  have hp := lt_min hε zero_lt_one
  obtain ⟨I, v, hv⟩ := Entrance.translate (hall K hk) u ht hp
  refine ⟨I, v, hv, ?_⟩
  intro x O _ _ g
  exact (Entrance.source_error u v hv.close hp.le x g).trans (by linarith [min_le_left ε 1])

end Target

/-- A fixed physical substitution is chosen once, independently of the
computation and its error budget. -/
structure Backend (G H : Alphabet Q) (q : ℝ) where
  slots : ℕ
  ticks : ℕ
  width : ℕ
  compiler : Implementation G H slots
  schedule : compiler.Fits ticks width
  close : compiler.Approximates (min (q / 2) 1)

namespace Backend

theorem exists_of_complete (h : Script.Complete H) (hk : G.Bounded b) (hq : 0 < q) :
    Nonempty (Backend G H q) := by
  obtain ⟨w, d, _, hl⟩ := h.library hk
  obtain ⟨L, hc, ha⟩ := hl (min (q / 2) 1) (by positivity) (min_le_right _ _)
  exact ⟨⟨_, _, _, L, hc, ha⟩⟩

theorem exists_of_valid {T : Target.SetUp Q} (h : T.Valid) (hk : G.Bounded b) (hq : 0 < q) :
    Nonempty (Backend G (Target.alphabet T) q) :=
  exists_of_complete (Target.complete T h) hk hq

end Backend

end

end FTQCLean.AharonovBenOr.LevelReduction

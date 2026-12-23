/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.IssuedInput
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Variation

/-!
# Transport the output experiment through actual circuit translation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

variable {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

namespace LoadedRun

variable {z : LoadedRun W S A B} {C : Budget} {E : Polylog}

theorem Costed.half (h : z.Costed u C E (ε / 2)) (hε : 0 < ε) :
    z.Costed u C.increase E.increase ε :=
  ⟨h.once, h.timed, h.cost.half hε, fun X => (h.registers X).trans
    (mul_le_mul_of_nonneg_left (E.half u.events_pos hε) (by positivity))⟩

theorem Output.canonical (h : z.Output (canonical u) μ ε) : z.Output u μ ε := by
  intro x O _ _ f
  have he := h x O f
  rwa [canonical_expected] at he

theorem Output.transfer [Fintype I] (h : z.Output y μ (ε / 2))
    (he : Translation u y w d (min (ε / 2) 1)) (hε : 0 < ε) :
    z.Output u μ ε := by
  intro x O _ _ f
  obtain ⟨hl, hr⟩ := h x O f
  have hx := source_error u y he.close (by positivity) x f
  have hb : ε / 2 / 2 + min (ε / 2) 1 / 2 ≤ ε / 2 := by
    linarith [min_le_left (ε / 2) (1 : ℝ)]
  refine ⟨?_, hr.transfer hx hb⟩
  intro Ω _ law hp e
  obtain ⟨hd, hs⟩ := hl Ω law hp e
  exact ⟨hd, (statDist_triangle _ (expected y x f) _).trans ((add_le_add hs hx).trans hb)⟩

end LoadedRun

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Canonical

/-!
# Internal preparations have no external encoding cost
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Target Entrance

def close (z : LoadedRun W S start B) : Execution W S B :=
  ⟨z.level, z.names, z.rows, z.vote⟩

theorem Encoded.closed {z : LoadedRun W S start B} {u : Net (alphabet W).clocked J start B}
    {C : Budget} {E : Polylog} {μ ε : ℝ}
    (h : Encoded z c u μ ε) (hc : z.Costed u C E ε) :
    (close z).Simulates u C μ ε := by
  refine ⟨hc.once, hc.timed, hc.cost, fun O _ _ f => ?_⟩
  have he := h 1 Matrix.PosSemidef.one (by rw [closed_identity, Complex.one_re]) O f
  dsimp only at he
  let x : Wire (region S z.level start) Q := fun _ => W.blank
  rw [repeated_closed, ← empty_density x] at he
  exact ⟨he.1, fun _ _ h₁ d hd => he.2 d (hd.mono h₁.le)⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

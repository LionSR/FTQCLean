/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.CompiledAccuracy

/-!
# Exact gate translations and the identity implementation

The synthesis conditions are local. A one-symbol implementation
discharges them at every nonnegative tolerance.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w m k r : ℕ} {μ η ε q : ℝ} {P : Book G S m} {c : Coding Q S}
namespace Implementation

def identical (G : Alphabet Q) : Implementation G G 1 where
  body g := .gate 0 g

theorem identical_fits (G : Alphabet Q) : (identical G).Fits 1 1 where
  once _ := List.nodup_singleton _
  timed _ := trivial
  ticks _ := rfl
  space g := by rw [mul_one]; exact le_rfl

theorem identical_exact (G : Alphabet Q) (hμ : 0 ≤ μ) :
    (identical G).Approximates μ :=
  fun g => (Diamond.refl (G.gate g).map).mono hμ

theorem Approximates.mono {L : Implementation G H s}
    (h : L.Approximates μ) (he : μ ≤ η) : L.Approximates η :=
  fun g => (h g).mono he

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction

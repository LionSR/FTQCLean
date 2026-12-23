/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Reports
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Restriction

/-!
# View the padded slots as physical labels without reusing any mark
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

open SignedClock

def slotsWire (m r : ℕ) (J : Type) (x : J × Address m r) : Option (sites m r J) :=
  some ((address m r J).symm x)

theorem slots_once (m r : ℕ) (J : Type) [Fintype J] [DecidableEq (sites m r J)] :
    ReuseLE (slotsWire m r J) 1 :=
  reuseLE_one _ fun _ _ _ a b => (address m r J).symm.injective
    (Option.some.inj (a.trans b.symm))

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r J)]
    {E F : Finset (sites m r J)}

theorem inside_slots (h : E ⊆ F) (i : sites m r J) :
    enabled (mask (active _) E) i →
      flatten m r (marks (pull (slotsWire m r J) F)) i := by
  rw [flatten_marks, decide_eq_true_eq, mem_pull]
  intro hi
  have he : i ∈ E := by
    by_contra hn
    simp [enabled, mask, hn] at hi
  exact ⟨i, h he, congrArg some ((address m r J).symm_apply_apply i)⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

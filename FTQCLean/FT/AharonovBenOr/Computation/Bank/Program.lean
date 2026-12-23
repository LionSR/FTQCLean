/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.State

/-!
# Move the source computation into the extended gate set
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

def includeNet (x : Q) : {A B : Ports} → Net G J A B → Net (symbols G x) J A B
  | _, _, .gate j g => Net.gate (G := symbols G x) j (Sum.inl g)
  | _, _, .thenDo u v => .thenDo (includeNet x u) (includeNet x v)
  | _, _, .both u v => .both (includeNet x u) (includeNet x v)
  | _, _, .wires u i o => .wires (includeNet x u) i o

theorem includeNet_clock (x : Q) (u : Net G J A B) : SameClock u (includeNet x u) := by
  induction u with
  | gate => exact ⟨rfl, rfl, rfl, id⟩
  | thenDo _ _ hu hv | both _ _ hu hv =>
    constructor <;> simp only [includeNet, Net.events, Net.ticks, Net.space, Net.Timed,
      hu.events, hv.events, hu.ticks, hv.ticks, hu.space, hv.space]
    have := hu.timed
    have := hv.timed
    tauto
  | wires _ _ _ hu => exact ⟨hu.events, hu.ticks, hu.space, hu.timed⟩

theorem includeNet_ideal (x : Q) (u : Net G J A B) : (includeNet x u).ideal = u.ideal := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv =>
    change (includeNet x v).ideal.comp (includeNet x u).ideal = v.ideal.comp u.ideal
    rw [hu, hv]
  | both u v hu hv =>
    change tensorDevice (includeNet x u).ideal (includeNet x v).ideal =
      tensorDevice u.ideal v.ideal
    rw [hu, hv]
  | wires u i o hu =>
    change (includeNet x u).ideal.reindex (move Q i) (move Q o) =
      u.ideal.reindex (move Q i) (move Q o)
    rw [hu]

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

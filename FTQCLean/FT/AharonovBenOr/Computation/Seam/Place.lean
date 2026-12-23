/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Padding

/-!
# The same signal controls the full span on a placed clocked path
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

def Legal (c : Code Q S) (ℓ : ℕ) (Y : Space Q B A) (z : Net G (Fin m) (grid A S) (grid B S))
    (a : Fin m → Bool) (s : Signal B) : Prop :=
  s.cost ≤ tally a ∧ (s.cost < 2 →
    grouping (z.path a) ≤ lanes c (s.demand ℓ) (s.radius ℓ) Y)

theorem State.place {u : Script G (grid A S) (grid B S)} {Y : Space Q B A}
    (h : State c ℓ u Y) (hm : u.events.length ≤ m) (a : Fin m → Bool) :
    ∃ s : Signal B, Legal c ℓ Y (Script.place u hm) a s := by
  let z := Script.place u hm
  obtain ⟨s, hs, he⟩ := h (Script.slot u hm) a
  refine ⟨s, hs.trans ?_, ?_⟩
  · exact z.fired_le a (Script.place_once u hm)
  intro h₂
  rintro _ ⟨M, hM, rfl⟩
  rw [Net.path_eq_span_histories _ _ (Script.place_once _ _)] at hM
  let V := lanes c (s.demand ℓ) (s.radius ℓ) Y
  refine Submodule.span_induction (p := fun m _ => blocks m ∈ V) ?_ V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun t _ _ => V.smul_mem t) hM
  rintro _ ⟨d, i, rfl⟩
  exact he h₂ d i

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

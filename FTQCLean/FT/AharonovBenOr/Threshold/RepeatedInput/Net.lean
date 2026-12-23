/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Gate
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Boundary

/-!
# An input conversion with no additional occurrence numbers

In a serial composition only the leading circuit sees the external
symbols. Each simultaneous branch gets its own part of the plan.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Net

open InputMap

def primeInputs : {A B : Ports} → Net G J A B → Plan Q A → Net (alphabet G) J A B
  | _, _, .gate j g, p => Net.gate (G := alphabet G) j ⟨g,p⟩
  | _, _, .thenDo u v, p => .thenDo (primeInputs u p) (primeInputs v none)
  | _, _, .both u v, p =>
    .both (primeInputs u (along p Sum.inl)) (primeInputs v (along p Sum.inr))
  | _, _, .wires u i o, p => .wires (primeInputs u (along p i.symm)) i o

theorem prime_events (u : Net G J A B) (p : Plan Q A) :
    (u.primeInputs p).events = u.events := by
  induction u <;> simp_all only [primeInputs, events]

theorem prime_ticks (u : Net G J A B) (p : Plan Q A) :
    (u.primeInputs p).ticks = u.ticks := by
  induction u <;> simp_all only [primeInputs, ticks]

theorem prime_timed (u : Net G J A B) (p : Plan Q A) :
    (u.primeInputs p).Timed ↔ u.Timed := by
  induction u <;> simp_all only [primeInputs, Timed, prime_ticks]

theorem prime_space (u : Net G J A B) (p : Plan Q A) :
    (u.primeInputs p).space = u.space := by
  induction u with
  | gate _ _ => rfl
  | thenDo u v hu hv | both u v hu hv => rw [primeInputs, space, space, hu, hv]
  | wires u _ _ hu => rw [primeInputs, space, space, hu]

theorem prime_none (u : Net G J A B) (h : J → Bool) :
    (u.primeInputs none).full ((alphabet G).intact _) h = u.full (G.intact _) h := by
  induction u with
  | gate _ _ => rfl
  | thenDo u v hu hv | both u v hu hv =>
    simp only [primeInputs, full, along, Option.map_none, hu, hv]
  | wires u _ _ hu => simp only [primeInputs, full, along, Option.map_none, hu]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction

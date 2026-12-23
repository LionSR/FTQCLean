/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Perturbation
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Deployment

/-!
# Calibrate to a smaller rate without changing the address width
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance

variable {E D : Ports} {ε : ℝ} {U : Alphabet X} {V : Alphabet T} {I : Type}
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {u : Net U J A B} {z : Net G I C D}

theorem charged_bill (j : InputMap.Plan T (grid C F))
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V k)
    (P : Y.compiler.Schedule ((g.expand z).primeInputs j) true)
    (hn : z.events.Nodup) (ht : z.Timed)
    (h : Resources (a.expand u) z w d s m t p ε) :
    P.rows.net.events.Nodup ∧ P.rows.net.Timed ∧
      Estimate u P.rows.net w d s m t p
        (Fintype.card E * Fintype.card F) Y.slots Y.ticks
        (Fintype.card E * (Fintype.card F * Y.width)) ε := by
  obtain ⟨hn', ht', he, hs, hv⟩ := Y.costs P (by rw [Net.prime_events, g.events]; exact hn)
    ((Net.prime_timed _ _).mpr ((g.timed z).mpr ht))
  refine ⟨hn', ht', change_bill h (grid_card _ _) (grid_card _ _)
    (congrArg List.length (a.events u)) (a.ticks u) (a.space u)
    (grid_card _ _).le (grid_card _ _).le ?_ ?_ ?_⟩
  · rw [Net.prime_events, g.events] at hv
    exact hv
  · rw [Net.prime_ticks, g.ticks] at he
    exact he.le
  rw [Net.prime_space, g.space, Nat.mul_assoc] at hs
  exact hs

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

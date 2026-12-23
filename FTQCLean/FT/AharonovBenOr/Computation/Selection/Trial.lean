/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Compiler
import FTQCLean.FT.AharonovBenOr.Computation.Run.TimedLaw

/-!
# Two physical tests with a shared mark record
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

variable [DecidableEq J] [DecidableEq O]

/-- Two possible comparisons on the same record. The first removes
the measured terminal. The second removes the protected computation.
The only operators accepted are channels in the marked replacement
spaces of the two consecutive segments. -/
structure Trial (u : Net G J C B) (a : Net G J B B) (D : Device Q B F) (y : Wire C Q)
    (f : Wire F Q → O) (g : Wire B Q → O) (ideal : O → ℝ)
    (first last : Finset J → Prop) : Prop where
  compare : ∀ E, first E → ∀ X, u.Supports (G.intact J) (fun j => decide (j ∈ E)) X →
    born f (D.map (X.map (Entrance.density y))) = ideal
  read : ∀ E, last E → ∀ X Y,
    u.Supports (G.intact J) (fun j => decide (j ∈ E)) X →
    a.Supports (G.intact J) (fun j => decide (j ∈ E)) Y →
    born g (Y.map (X.map (Entrance.density y))) =
      born f (D.map (X.map (Entrance.density y)))

omit [DecidableEq J] [DecidableEq O] in
theorem terminal_body [Nonempty S] [Nonempty B] (P : Book G S m) (R : Reader G S m)
    (T : Terminal G J B) (hr : 0 < r) :
    ∃ a, (T.compile P R r).body = some a := by
  induction r generalizing J B with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact ⟨_, rfl⟩
    | succ r => exact ih (T.expand P R) (Nat.succ_pos _)

variable [Fintype J] [DecidableEq (sites m r J)]

omit [DecidableEq O] in
theorem slot_record (E : Finset (sites m r J)) :
    flatten m r (marks (pull (slotsWire m r J) E)) = fun j => decide (j ∈ E) := by
  funext i
  rw [flatten_marks, decide_eq_decide, mem_pull]
  constructor
  · rintro ⟨j, hj, he⟩
    have e : i = j := ((address m r J).symm_apply_apply i).symm.trans (Option.some.inj he)
    rwa [e]
  exact fun hi => ⟨i, hi, congrArg some ((address m r J).symm_apply_apply i)⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.LedgerMap

/-!
# Numbered physical locations and one fixed noise budget
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

variable (z : Relay x t) [DecidableEq J] [Fintype J] [Nonempty S]
    (u : Net G J C (grid Q S)) (hg : G.Bounded w) (hu : u.events.Nodup)
    {F : Finset (Names z S J)} {h : Names z S J → Bool}

open PhysicalClock SignedClock

def projection (hg : G.Bounded w) (hu : u.events.Nodup) (v : Net G J (grid Q S) B)
    (a : Net G J B R) (F : Finset (finished z u v a).Live) :=
  project z u hg hu (pull (live (finished z u v a)) F)

theorem rate {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (hz : Charge z.alarm (tolerance Q w η) (256 * tolerance Q w η))
    (v : Net G J (grid Q S) B) (a : Net G J B R) :
    Converts (projection z u hg hu v a) (tolerance Q w η) η := by
  have hp := (tolerance_pos Q w hη).le
  have h2 : tolerance Q w η ≤ 1 := by
    have := tolerance_small Q w η
    linarith [ceiling_le]
  exact (packed_bound _ hp h2).thenMap (ψ := project z u hg hu)
    (fun _ _ _ _ _ hc hw => projected_bound z u hg hu hz hp hη.le h1 le_rfl hc hw)

theorem packed_result (b : Wire S Q) (v : Net G J (grid Q S) B)
    (a : Net G J B R) (F : Finset (finished z u v a).Live)
    {K : Device Q (side (grid z.pins S) C) R}
    (hk : (finished z u v a).packed.Accounts
      ((menu G x).intact _) (fun i => decide (i ∈ F)) K) (y : Wire C Q) :
    ∃ M, ((chosenRun u x b v).thenDo a).Accounts (G.intact J)
      (fun j => decide (j ∈ projection z u hg hu v a F)) M ∧
        M.map (Entrance.density y) =
          K.map (Entrance.density (Sum.elim (z.coding S b) y :
            Wire (side (grid z.pins S) C) Q)) := by
  let r := finished z u v a
  let E := pull (live r) F
  have hh : Hits E (fun j => decide (j ∈ E)) := fun _ h => of_decide_eq_true h
  have he (j) (hj : j ∈ r.events) : decide (r.enumerate j ∈ F) = decide (j ∈ E) :=
    decide_eq_decide.mpr (packed_cut r F j hj)
  exact measured_basis z u hg hu b hh v a (Net.index_accounts r _ _ _ he hk) y

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Transfer
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Masks

/-!
# Evaluating a local submask inside either full test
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

open Selector SignedClock RecordChronology

variable [DecidableEq J] [DecidableEq O] {a : Net G J B B} {D : Device Q B F}
    {y : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    {first last : Finset J → Prop}

variable {u : Net G J C B} {E P : Finset J}

omit [DecidableEq O] in
theorem run_inside (u : Net G J C B) (d : Hardware G J) (h : E ⊆ P) :
    u.Supports (G.intact J) (fun j => decide (j ∈ P))
      (u.run (enabled (mask (active J) E)) d) := by
  refine (u.run_supports _ d).widen ?_ (fun _ _ _ => rfl)
  intro j hj
  have hn : j ∉ E := fun he => of_decide_eq_false hj (h he)
  simp [enabled, mask, hn]

theorem Trial.mask_read (h : Trial u a D y f g ideal first last) (d : Hardware G J)
    (hp : last P) (he : E ⊆ P) :
    (u.thenDo a).reports d (Entrance.density y) g (mask (active J) E) =
      measuredAfter u d (Entrance.density y) D f (mask (active J) E) := by
  rw [Net.reports, Net.run, KrausFamily.map_comp]
  exact h.read _ hp _ _ (run_inside u d he) (run_inside a d he)

theorem Trial.mask_compare (h : Trial u a D y f g ideal first last) (d : Hardware G J)
    (hp : first P) (he : E ⊆ P) :
    measuredAfter u d (Entrance.density y) D f (mask (active J) E) = ideal :=
  h.compare _ hp _ (run_inside u d he)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

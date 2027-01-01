/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Observed

/-!
# The full table of observed factory outcomes

The classification uses the actual flags and state returned by a
candidate. A three-way rejection remains a rejection even though the
controller receives a normalized fallback. Correctness of delivery
only uses the selected accepted state.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

open SurfaceDelivery Distillation

variable {Ω Loc : Type} {path : Ω → Finset Loc} {K r m k s n : ℕ} {N₀ p : ℝ}

open scoped Classical in
noncomputable def classify : Option (Patch m) → Outcome
  | none => .reject
  | some q => if q.Perfect then .good else .bad

theorem classify_reject (a : Option (Patch m)) : classify a = .reject ↔ a = none := by
  cases a with
  | none => simp [classify]
  | some q => rw [classify]; split_ifs <;> simp

theorem classify_good (a : Option (Patch m)) :
    classify a = .good ↔ ∃ q, a = some q ∧ q.Perfect := by
  cases a <;> simp [classify]

namespace Grid

variable [DecidableEq Loc] (D : Grid path N₀ K r k s)

/-- Each entry includes its own sub-tree of private records. -/
noncomputable def reports (ω : Ω) : Draw (Fin k → Fin s → Option (Patch (K + 1))) :=
  Draw.all fun i => Draw.all fun j => (D i j).plant.report ω

noncomputable def fill (R : Fin k → Fin s → Option (Patch m)) (i : Fin k) (j : Fin s) :=
  (R i j).getD (resetZero m)

theorem forget (ω : Ω) : (reports D ω).map fill = supplies D ω := by
  unfold supplies
  simp_rw [← Plant.forget]
  rfl

abbrev Observation := Draw.Observed (reports D)

noncomputable def pathAt (t : Observation D) : Finset Loc := path (Draw.seed (reports D) t)

noncomputable def status (i : Fin k) (j : Fin s) (t : Observation D) : Outcome :=
  classify (Draw.observed (reports D) t i j)

noncomputable def state (i : Fin k) (j : Fin s) (t : Observation D) : Patch (K + 1) :=
  fill (Draw.observed (reports D) t) i j

theorem deliver (i : Fin k) (j : Fin s) (t : Observation D) (h : status D i j t = .good) :
    (state D i j t).Perfect := by
  obtain ⟨q, e, hq⟩ := (classify_good _).mp h
  rw [state, fill, e]
  exact hq

theorem good_of_clear (i : Fin k) (j : Fin s) (t : Observation D)
    (ok : ¬ (D i j).plant.Bad (Draw.seed (reports D) t)) : status D i j t = .good := by
  let ω := Draw.seed (reports D) t
  let P (a : Fin k) (b : Fin s) (s : Option (Patch (K + 1))) :=
    ¬ (D a b).plant.Bad ω → ∃ q, s = some q ∧ q.Perfect
  have h : (reports D ω).Ensures (fun R => ∀ a b, P a b (R a b)) := by
    refine Draw.ensures_all (P := fun a (row : Fin s → Option (Patch (K + 1))) =>
      ∀ b, P a b (row b)) ?_
    intro a
    exact Draw.ensures_all (P := P a) fun b u hu clear =>
      (D a b).plant.accepted clear u hu
  exact (classify_good _).mpr (Draw.observed_good _ t h i j ok)

end Grid

end LatticeSurgery.Seam.Parallel.Register.Factory

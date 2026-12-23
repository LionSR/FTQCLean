/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.PanelCharge

/-!
# Charging every occurrence of every recovery pass
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem stripe_runs (u : Net G (Fin m) S S) (n : ℕ) :
    ParallelRuns u.forget (Panel.stripes u n (fun _ _ => ())).net := by
  induction n with
  | zero => exact single_runs u
  | succ n ih => exact ih.pair (single_runs u)

theorem assemble_runs (u : Net G (Fin m) S S) (A : Ports) [Nonempty A] :
    ParallelRuns u.forget (Panel.assemble u (B := A) (fun _ _ => ())).net := by
  let e := stripeOrder A
  have hs := stripe_runs u (Fintype.card A - 1)
  constructor
  · rw [Fintype.card_congr e]
    exact hs.size
  rintro n _ ⟨M, hm, rfl⟩
  obtain ⟨w, H, hw, hh, he⟩ := hs.split hm
  refine ⟨w ∘ e, H ∘ e, (Equiv.sum_comp e w).trans hw, fun i => hh (e i), ?_⟩
  change rename e e (blocks M) = _
  rw [he]
  exact rename_bank (Q := words S Q) (X := words S Q) e H

theorem parallel_runs (u : Script G S S) (A : Ports) [Nonempty A] :
    ParallelRuns u (parallelRecovery u A) := by
  have h := assemble_runs (Script.place u le_rfl) A
  rw [Script.place_forget] at h
  exact h

theorem parallel_timed {u : Script G S S} (hu : u.Timed) (A : Ports) [Nonempty A] :
    (parallelRecovery u A).Timed :=
  (Panel.assemble (Script.place u le_rfl) (B := A) (fun _ _ => ())).timed
    ((Script.place_timed _ _).mpr hu)

theorem parallel_time (u : Script G S S) (A : Ports) [Nonempty A] :
    (parallelRecovery u A).ticks = u.ticks :=
  (Panel.assemble (Script.place u le_rfl) (B := A) (fun _ _ => ())).time.trans
    (Script.place_ticks _ _)

theorem parallel_space (u : Script G S S) (A : Ports) [Nonempty A] :
    (parallelRecovery u A).space = Fintype.card A * u.space := by
  rw [parallelRecovery, Panel.space, Script.place_space]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

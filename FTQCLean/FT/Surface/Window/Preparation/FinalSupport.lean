/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Isolated
import FTQCLean.FT.Surface.Window.Preparation.Test

/-!
# Charging the comparison frame on the original patch

A comparison has no noisy scan. Its physical final mask bounds
the residual support of the global decoder on that comparison.
Both components of the actual proxy are charged by the original
faults, including when a final representative is nonunique.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open FrameDem Register.Factory
open Memory.Extraction (Stamp Plan Reservation atRound frameOrder finalMark Vertex single)
open Bell (Mask)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

private theorem quiet_series (f : Pulse P X Z)
    (h : ∀ i, atRound f i = atRound (0 : Pulse P X Z) i)
    (i : Fin (Fintype.card P + 1)) (v : Vertex P Z X) :
    (B.R.series _).values f (frameOrder P Z X _ (.inl (i, v))) = 0 := by
  rw [Memory.Extraction.Round.active_round, h, ← Memory.Extraction.Round.active_round]
  let a : Unit → Finset B.Location := fun _ => ∅
  let m : Unit → B.Location → Stamp := fun _ _ => 0
  have e : B.draw a m () = 0 := by
    funext x t
    simp [draw, Plan.draw, Reservation.path, a]
  rw [← e]
  by_contra n
  obtain ⟨_, hit, _⟩ := B.seen a m () _ n
  exact notMem_empty _ hit

theorem end_support (f : Pulse P X Z)
    (h : ∀ i, atRound f i = atRound (0 : Pulse P X Z) i) :
    support (B.residual plus f) ⊆ support (finalFault f) := by
  have quiet := B.quiet_series f h
  unfold support residual
  apply union_subset_union
  · have eq : (finalFault f).1 = data (B.R.xHistory f) (Fin.last _) :=
      (B.R.x_end f).symm
    rw [eq]
    apply B.x.local_end
    rintro (⟨i, p⟩|⟨i, c⟩) ne
    · induction i using Fin.lastCases with
      | last => exact ⟨p, rfl⟩
      | cast j => exact (ne (congrArg Prod.fst (quiet j (.inl p)))).elim
    exact (ne (congrArg Prod.fst (quiet i (.inr (.inl c))))).elim
  have eq : (finalFault f).2 = data (B.R.zHistory f) (Fin.last _) :=
    (B.R.z_end f).symm
  rw [eq]
  apply B.z.local_end
  rintro (⟨i, p⟩|⟨i, c⟩) ne
  · induction i using Fin.lastCases with
    | last => exact ⟨p, rfl⟩
    | cast j => exact (ne (congrArg Prod.snd (quiet j (.inl p)))).elim
  exact (ne (congrArg Prod.snd (quiet i (.inr (.inr c))))).elim

variable {Ω : Type}

theorem comparison_support (x : Ω → Mask P) (ω : Ω) :
    support (B.residual plus (B.comparisonDraw x ω)) ⊆ support (x ω) := by
  have h := B.end_support plus _ (B.quiet x ω)
  rw [B.final_mark] at h
  exact h

theorem comparison_charge (b : ℕ) (path : Ω → Finset B.Location) (M : Ω → B.Location → Stamp)
    {r : ℝ} {ρ : B.Location → ℝ} (pos : ∀ i, 0 ≤ ρ i)
    (bound : ∀ i, ρ i ≤ rate r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    let a := B.test plus b path M
    Charges path ρ univ (fun ω => support (B.residual plus (B.draw a.path a.mark ω))) r :=
  (B.proxy_paid plus b path M pos bound hr hu).mono Subset.rfl
    (B.comparison_support plus (B.proxy plus b path M)) hr le_rfl

end Patch

end LatticeSurgery.Seam.Parallel.Initialization

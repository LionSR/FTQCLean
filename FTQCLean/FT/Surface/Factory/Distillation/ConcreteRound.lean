/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Selection

/-!
# The rounds at an actual reserved register site

For each nonleaf site the same three physical attempts explain every
observed status, every normalized replacement and every rejection.
The reduction from the full private tape preserves the physical seed.
The children, nodes and their address regions are chosen before the
tape. The node bound is therefore valid under the original global
local-stochastic law without conditioning on a measurement.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

open SurfaceDelivery Distillation

variable {Ω Loc : Type} {path : Ω → Finset Loc} {K r k s : ℕ} {N₀ p : ℝ}

namespace Plant

variable (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path N₀ K r)

theorem round_slotBound [DecidableEq Loc] (sep : (step D C).Separated) (hp : 0 ≤ p)
    (small : p < threshold) (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    SlotBound (path ∘ Draw.seed (records D C)) (fun _ => p) (step D C).region
      (stepLabel (rounds D C))
      (factoryBound 15 3 3 (injWeight N₀ p) (21774 * cost p (K + 2)) (r + 1)) := by
  have w := observed_witness (Draw.seed (records D C)) ((step D C).witnessed sep hp small hr)
  have hit (t : Observation D C) (h : stepLabel (rounds D C) t ≠ .good) :
      (step D C).Bad (Draw.seed (records D C) t) := by
    by_contra clear
    rw [step_label, selection_eq] at h
    exact h ((classify_good _).mpr ((step D C).accepted clear t.val.snd t.property))
  exact ⟨w.mono subset_rfl (fun t h => hit t (by simp [h])) le_rfl,
    w.mono subset_rfl hit le_rfl⟩

theorem realize {T : Type} (P : Plant path N₀ K (r + 1)) (seed : T → Ω)
    (tape : ∀ t, (P.report (seed t)).Tape) (pos : ∀ t, 0 < (P.report (seed t)).weight (tape t)) :
    ∃ (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path N₀ K r)
      (q : T → Observation D C), P = step D C ∧
        ∀ t, Draw.seed (records D C) (q t) = seed t ∧
          stepLabel (rounds D C) (q t) = classify ((P.report (seed t)).value (tape t)) ∧
          (if stepLabel (rounds D C) (q t) = .reject then (resetZero (K + 1)).ket
            else stepState (rounds D C) (q t)) =
              (((P.report (seed t)).value (tape t)).getD (resetZero (K + 1))).ket := by
  cases P with
  | step D C =>
    let q : T → Observation D C := fun t => ⟨⟨seed t, tape t⟩, pos t⟩
    refine ⟨D, C, q, rfl, fun t => ⟨rfl, step_label D C (q t), ?_⟩⟩
    exact (replacement D C (q t)).trans
      (congrArg Patch.ket (selected_getD (Draw.observed (records D C) (q t))).symm)

end Plant

namespace Grid

variable [DecidableEq Loc] (G : Grid path N₀ K (r + 1) k s)

theorem round_execution (i : Fin k) (j : Fin s) :
    ∃ (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path N₀ K r)
      (q : Observation G → Plant.Observation D C),
      (G i j).plant = Plant.step D C ∧ (Plant.step D C).Separated ∧
      (∀ c, (Plant.rounds D C c).Law (Plant.nodeFail D C c) (Plant.children D C c)) ∧
      (∀ t, Draw.seed (Plant.records D C) (q t) = Draw.seed (reports G) t ∧
        stepLabel (Plant.rounds D C) (q t) = status G i j t ∧
        (if stepLabel (Plant.rounds D C) (q t) = .reject then (resetZero (K + 1)).ket
          else stepState (Plant.rounds D C) (q t)) = (state G i j t).ket) ∧
      ∀ p : ℝ, 0 ≤ p → p < threshold → ∀ c,
        Witnessed (pathAt G) (fun _ => p) (Node.region (D c))
          (fun t => Plant.nodeFail D C c (q t)) (21774 * cost p (K + 2)) := by
  let P := (G i j).plant
  let tape : ∀ t : Observation G, (P.report (Draw.seed (reports G) t)).Tape :=
    fun t => t.val.snd i j
  have pos (t : Observation G) : 0 < (P.report (Draw.seed (reports G) t)).weight (tape t) := by
    let ω := Draw.seed (reports G) t
    let draws := fun a b => (G a b).plant.report ω
    have row := Draw.all_pos (fun a => Draw.all (draws a)) t.val.snd t.property i
    exact Draw.all_pos (draws i) (t.val.snd i) row j
  obtain ⟨D, C, q, e, h⟩ := Plant.realize P _ tape pos
  have sep := (G i j).separated
  change P.Separated at sep
  rw [e] at sep
  refine ⟨D, C, q, e, sep, Plant.round_law D C, h, ?_⟩
  intro p hp small c
  have w := observed_witness (Draw.seed (reports G)) (Node.witnessed (D c) hp small)
  exact w.mono subset_rfl (fun t b => by unfold Plant.nodeFail at b; rw [(h t).1] at b; exact b)
    le_rfl

end Grid

end LatticeSurgery.Seam.Parallel.Register.Factory

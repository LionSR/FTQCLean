/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.WaitingBound

/-!
# Delivery from the shared physical records

The same label and patch serve every row that refers to one reserved
tree. Readout locations come from the individual row. A failed tree
is still classified as a rejection when the controller substitutes an
encoded zero. The failure witnesses cover the original physical path.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical SurfaceDelivery Distillation

namespace Sweep.Latency.Concurrent

variable {K r n k : ℕ} {p : ℝ} {Ω : Type} [DecidableEq (Locations K r n k)]
    (path : Ω → Finset (Locations K r n k))
    (L : Raw.Marks Ω (Locations K r n k) (K + 1))

noncomputable def status (j : Fin (8 * k)) (t : Observation path L) :=
  classify (Draw.observed (reports path L) t j)

noncomputable def state (j : Fin (8 * k)) (t : Observation path L) :=
  fill (Draw.observed (reports path L) t) j

theorem deliver (j : Fin (8 * k)) (t : Observation path L)
    (h : status path L j t = .good) : (state path L j t).Perfect := by
  obtain ⟨q, e, hq⟩ := (classify_good _).mp h
  rw [state, fill, e]
  exact hq

theorem rejection (j : Fin (8 * k)) (t : Observation path L)
    (h : status path L j t = .reject) :
    state path L j t = resetZero (K + 1) ∧ status path L j t ≠ .good := by
  have e := (classify_reject _).mp h
  simp [state, fill, e, h]

theorem slotBound (j : Fin (8 * k)) (hp : 0 ≤ p) (small : p < cutoff 25) :
    SlotBound (path ∘ Draw.seed (reports path L)) (fun _ => p) (factory path L j).tree.region
      (status path L j) (supplyCost p K r) := by
  obtain ⟨hs, hr, -⟩ := below (by norm_num : (0 : ℝ) ≤ 25) hp small
  have h := observed_witness (Draw.seed (reports path L))
    ((factory path L j).tree.witnessed (factory path L j).separated hp hs hr)
  have hit (t : Observation path L) (he : status path L j t ≠ .good) :
      (factory path L j).tree.Bad (Draw.seed (reports path L) t) := by
    by_contra clear
    exact he ((classify_good _).mpr ((factory path L j).tree.accepted clear (t.val.snd j)
      (component path L t j)))
  exact ⟨h.mono subset_rfl (fun t e => hit t (by simp [e])) le_rfl,
    h.mono subset_rfl hit le_rfl⟩

noncomputable def readOp (i : Fin (steps n (Timing.ticks K r) k))
    {a b : Fin (n + 1)} (ne : a ≠ b) (y : Observation path L → PatchWord (K + 1)) :
    ReadOp (Observation path L) (Locations K r n k) (n + 1) (K + 2)
      (path ∘ Draw.seed (reports path L)) (status path L) where
  i := a
  j := b
  ne := ne
  emb := (register path L i).read
  loc t := (register path L i).flips (Draw.seed (reports path L) t)
  hloc t := (register path L i).fitsRead (Draw.seed (reports path L) t)
  y := y
  φ := Target.ket (K + 1) .t
  hφ := Target.mem _ _
  out t := (state path L (group i) t).ket
  k := group i
  deliver := deliver path L (group i)

/-- The same delivered vector enters the physical register evaluator,
including when all three attempts have failed. -/
theorem read_eq (i : Fin (steps n (Timing.ticks K r) k))
    {a b : Fin (n + 1)} (ne : a ≠ b) (y : Observation path L → PatchWord (K + 1))
    (t : Observation path L) :
    (readOp path L i ne y).out t = (physical path L i 0 t).supply ∧
      mass ((readOp path L i ne y).out t) = 1 :=
  ⟨rfl, (state path L (group i) t).unit⟩

theorem prob_not_good [Fintype Ω] (j : Fin (8 * k)) (hp : 0 ≤ p) (small : p < cutoff 25)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) :
    ∑ t with status path L j t ≠ .good, Draw.weightAt (reports path L) μ t ≤
      supplyCost p K r :=
  Witnessed.prob_le (Draw.weight_nonneg _ hμ) (by rwa [Draw.path_eq])
    (slotBound path L j hp small).2

variable [DecidableEq (Locations K (r + 1) n k)]

omit [DecidableEq (Locations K r n k)] in
/-- The actual nonleaf rounds explaining the status seen by the
concurrent compiler. Only the original physical support is charged. -/
theorem round_execution (path : Ω → Finset (Locations K (r + 1) n k))
    (L : Raw.Marks Ω (Locations K (r + 1) n k) (K + 1)) (j : Fin (8 * k)) :
    ∃ (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path 25 K r)
      (q : Observation path L → Plant.Observation D C),
      (factory path L j).tree = Plant.step D C ∧ (Plant.step D C).Separated ∧
      (∀ c, (Plant.rounds D C c).Law (Plant.nodeFail D C c) (Plant.children D C c)) ∧
      (∀ t, Draw.seed (Plant.records D C) (q t) = Draw.seed (reports path L) t ∧
        stepLabel (Plant.rounds D C) (q t) = status path L j t ∧
        (if stepLabel (Plant.rounds D C) (q t) = .reject then (resetZero (K + 1)).ket
          else stepState (Plant.rounds D C) (q t)) = (state path L j t).ket) ∧
      ∀ p : ℝ, 0 ≤ p → p < LatticeSurgery.Seam.Parallel.threshold → ∀ c,
        Witnessed (path ∘ Draw.seed (reports path L)) (fun _ => p) (Node.region (D c))
          (fun t => Plant.nodeFail D C c (q t)) (21774 * cost p (K + 2)) := by
  let P := (factory path L j).tree
  let tape : ∀ t : Observation path L, (P.report (Draw.seed (reports path L) t)).Tape :=
    fun t => t.val.snd j
  obtain ⟨D, C, q, e, h⟩ := Plant.realize P _ tape (fun t => component path L t j)
  have sep := (factory path L j).separated
  change P.Separated at sep
  rw [e] at sep
  refine ⟨D, C, q, e, sep, Plant.round_law D C, h, ?_⟩
  intro p hp small c
  have w := observed_witness (Draw.seed (reports path L)) (Node.witnessed (D c) hp small)
  exact w.mono subset_rfl (fun t b => by unfold Plant.nodeFail at b; rw [(h t).1] at b; exact b)
    le_rfl

end Sweep.Latency.Concurrent

end LatticeSurgery.Seam.Parallel.Register.Factory

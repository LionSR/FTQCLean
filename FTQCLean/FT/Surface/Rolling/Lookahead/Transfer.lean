/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Online
import FTQCLean.FT.Surface.Initialization.Parallel

/-!
# Charge the inherited X errors and the final flips together

Lift each witness to the disjoint union of physical addresses.
The proof also applies to correlated, pre-outcome paths and
arbitrary compatible marks. It updates no noise bound after
seeing the tape.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint

open SurfaceComputation.Window FrameDem

open SurfaceUniversal ToggleLaw

open Register.Factory.Relay.Ledger (restrict lift)
open Register.Factory.Layout (left right)

variable {m : ℕ} {p r : ℝ} {Ω : Type} (path : Ω → Finset (Scene m))

theorem left_eq :
    restrict (left (Row.Site m) (SurfaceQubit m)) path = fun ω => (path ω).toLeft := by
  funext ω
  ext q
  simp [left]

theorem last_charge (hp : 0 ≤ p) (h : p ≤ r) :
    Charges path (fun _ => p) univ (fun ω => (path ω).toRight) r := by
  have e : restrict (right (Row.Site m) (SurfaceQubit m)) path = fun ω => (path ω).toRight := by
    funext ω
    ext q
    simp [right]
  intro U
  rw [← e]
  exact (lift (right (Row.Site m) (SurfaceQubit m)) (path := path) (ρ := fun _ => p)
    (Charges.direct _ _ (fun _ => hp) (fun _ => h) U)).mono (subset_univ _)
      (fun _ hx => hx) le_rfl

theorem paired (v : Ω → Bell.Mask (SurfaceQubit m)) (e : Ω → PatchWord m)
    (fit : ∀ ω, F2.support (e ω) ⊆ (path ω).toRight)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hu : r ≤ 1) (h : p ≤ Initialization.rate (Charges.sideRate r))
    (base : Charges (fun ω => (path ω).toLeft) (fun _ => p) univ
      (fun ω => support (v ω)) (Charges.sideRate r)) :
    Charges path (fun _ => p) univ (fun ω => F2.support ((v ω).1 + e ω)) r := by
  have a : 0 ≤ Charges.sideRate r := sq_nonneg _
  have u := (Charges.side_le hr hu).trans hu
  have paid : Charges path (fun _ => p) univ (fun ω => support (v ω)) (Charges.sideRate r) := by
    intro U
    rw [← left_eq] at base
    exact (lift (left (Row.Site m) (SurfaceQubit m)) (path := path) (ρ := fun _ => p)
      (base U)).mono (subset_univ _) (fun _ hx => hx) le_rfl
  have g := Charges.either (fun _ => hp) hr hu paid
    (last_charge path hp (h.trans (Initialization.rate_le a u)))
  refine g.mono Subset.rfl ?_ hr le_rfl
  intro ω q hq
  by_contra miss
  have f := not_or.mp (mt mem_union.mpr miss)
  have z : (v ω).1 q = 0 := not_ne_iff.mp (mt F2.mem_support.mpr (mt (mem_union_left _) f.1))
  have t : e ω q = 0 := not_ne_iff.mp (mt F2.mem_support.mpr (mt (fun u => fit ω u) f.2))
  exact F2.mem_support.mp hq (by rw [Pi.add_apply, z, t, zero_add])

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint

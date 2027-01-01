/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Supply
import FTQCLean.FT.Surface.Window.Preparation.Folded

/-!
# The folded Y output and the cost of the last physical layer

The new feedback supplies the plus input. All marks on the final
diagonal and paired operations remain untouched. The comparison
charge includes both outputs of every faulty joint gate.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open SurfaceUniversal PatchRegister
open Memory.Extraction (Stamp)
open Bell (pa Mask)
open Relay.Ledger (restrict)

namespace Fold

variable {m : ℕ} {Ω : Type}

noncomputable def onlineTest (path : Ω → Finset (Event m)) (M : Ω → Event m → Stamp) :=
  ((square m).standIn true (restrict (Layout.left _ _) path)
    (fun ω => M ω ∘ Sum.inl)).beside path M

theorem onlineTest_eq (path : Ω → Finset (Event m)) (M : Ω → Event m → Stamp) (ω : Ω) :
    let a := onlineTest path M
    let d := (square m).standIn true (restrict (Layout.left _ _) path) (fun t => M t ∘ Sum.inl)
    input a.path a.mark ω = (square m).draw d.path d.mark ω ∧
      after a.path a.mark ω = after path M ω := by
  intro a d
  constructor
  · rw [input]
    have e : restrict (Layout.left _ _) a.path = d.path := d.earlier path M
    rw [e]
    rfl
  funext j
  simp only [after, show Sum.inr j ∈ a.path ω ↔ Sum.inr j ∈ path ω from d.present path M ω j]
  rfl

theorem onlineCharge (path : Ω → Finset (Event m)) (M : Ω → Event m → Stamp)
    {ρ : Event m → ℝ} {r : ℝ} (pos : ∀ i, 0 ≤ ρ i)
    (bound : ∀ i, ρ i ≤ physical r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    let a := onlineTest path M
    Charges path ρ univ (fun ω => support (error a.path a.mark ω)) r := by
  intro a
  let d := (square m).standIn true (restrict (Layout.left _ _) path) (fun w => M w ∘ Sum.inl)
  let x (ω : Ω) := (square m).residual true ((square m).draw d.path d.mark ω)
  let s (ω : Ω) := (support (x ω)).disjSum (restrict (Layout.right _ _) path ω)
  have h1 : r ^ 2 / 3 ≤ 1 := (fraction hr hu).trans hu
  have h0 : 0 ≤ r ^ 2 / 3 := by positivity
  have h : Charges path ρ univ s (r ^ 2 / 3) := by
    refine Charges.sum pos ?_ (Charges.direct _ _ (fun i => pos _) fun i =>
      (bound _).trans (rate_le h0 h1))
    exact (square m).standIn_charge true _ (fun w => M w ∘ Sum.inl)
      (fun i => pos _) (fun i => bound _) h0 h1
  have sub (ω : Ω) : support (error a.path a.mark ω) ⊆ (contact m).reached s ω := by
    obtain ⟨left, right⟩ := onlineTest_eq path M ω
    unfold error
    rw [left, right]
    refine locality (a := x) (f := after path M)
      (fun _ _ hp => inl_mem_disjSum.mpr hp) ?_ ω
    intro t i hi
    refine inr_mem_disjSum.mpr ((Relay.Ledger.mem_restrict _ _ _ _).mpr ?_)
    exact of_not_not (fun e => hi (ite_eq_right e))
  intro U
  refine h.transfer pos ((contact m).transfer s (S := univ) (fun _ => h0) hr hu
    (fun _ => le_rfl) sub ?_)
  exact Charges.direct _ _ (fun _ => hr) (fun _ => le_rfl) U

noncomputable def onlineSupply : Trellis.Supply (model m) where
  run f M ω := ((square m).onlineDraw true (input f M ω)).map (finish (after f M ω))
  comparison := onlineTest
  sound := by
    intro Ω f M ω a
    have ha := (square m).standIn_sound true (restrict (Layout.left _ _) f)
      (fun t => M t ∘ Sum.inl) ω
    refine ha.map ?_
    intro u hu
    change Scanned.Phase (finish (after f M ω) u).ket
      (pa (error a.path a.mark ω) *ᵥ Target.ket m .y)
    obtain ⟨e, h⟩ := onlineTest_eq f M ω
    unfold Fold.error
    rw [e, h]
    exact delivered _ _ _ (chain hu (displace _ (plus_phase m)))
  paid := onlineCharge

end Fold

namespace Kind

noncomputable def onlineSupply (m : ℕ) : (a : Kind) → Trellis.Supply (a.model m)
  | .basis false => ((square m).onlineSupply false).restate (zero_phase m)
  | .basis true => ((square m).onlineSupply true).restate (plus_phase m)
  | .y => Fold.onlineSupply

end Kind

end LatticeSurgery.Seam.Parallel.Initialization

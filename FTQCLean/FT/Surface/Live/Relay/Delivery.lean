/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Source

/-!
# The final growth release is a register frame origin

The terminal on the last square is indexed by the leaf address.
Its right side is exactly the outgoing packet mask at full width.
A raw patch with no growth steps has no release. These identities
supply the handoff without measuring a stabilizer or clearing a frame.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Sweep.Latency.Concurrent.Live (q rate)
open SurfaceDelivery (injWeight)

namespace Ledger

variable {Ω A B : Type} {K : ℕ} [DecidableEq A] [DecidableEq B]
    (path : Ω → Finset (Space K A B)) (L : Labels Ω K A B)

noncomputable def seedPath (j : B) := restrict (seedPort j) path

def seedMarks (j : B) (ω : Ω) := L.mark ω ∘ seedPort j

noncomputable def factoryLeaf (ω : Ω) (j : B) :=
  Growth.leaf (seedPath path j) (seedMarks L j) ω

omit [DecidableEq A] [DecidableEq B] in
theorem leaf_bound {ρ : Space K A B → ℝ} (hρ : ∀ l, 0 ≤ ρ l) (hp : ∀ l, ρ l ≤ rate) (j : B) :
    Witnessed path ρ (univ.map (seedPort j)) (fun ω => (factoryLeaf path L ω j).Bad)
      (injWeight 25 q) :=
  lift (seedPort j) (Growth.bound _ _ (fun _ => hρ _) (fun _ => hp _))

theorem stroke_eq (ω : Ω) (j : B) (i : Fin K) :
    Growth.stroke (seedPath path j) (seedMarks L j) ω i =
      stampAt (path ω) (fun t => L.mark ω (.inr t)) (.inr (j, i)) := by
  funext u t
  simp only [Growth.stroke, stampAt, seedPath, mem_restrict]
  rfl

theorem last_square (u : SurfaceQubit (K + 2)) :
    Growth.second (Fin.last K) u = Sum.inr u := by cases u <;> rfl

theorem leaf_frame (ω : Ω) (j : B) :
    Allowed (ends path L ω) (Stages.outputFrame (factoryLeaf path L ω j).path) := by
  cases K with
  | zero => exact allowed_zero _
  | succ k =>
    let i := Fin.last k
    refine ⟨some (.inr (j, i), true, false), ?_⟩
    let f := stampAt (path ω) (fun t => L.mark ω (.inr t)) (.inr (j, i))
    change side (packet f).release true =
      (packet (Growth.stroke (seedPath path j) (seedMarks L j) ω i ∘ Growth.second i)).release
    have a : (Growth.second i : SurfaceQubit (k + 2) → Patches (k + 2)) = Sum.inr :=
      funext last_square
    rw [stroke_eq, a]
    rfl

theorem leaf_good (ω : Ω) (j : B) (ok : ¬ (factoryLeaf path L ω j).Bad) :
    (factoryLeaf path L ω j).draw.Ensures (Packet.Good (ends path L ω)) :=
  Leaf.good _ ok (leaf_frame path L ω j)

end Ledger

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay

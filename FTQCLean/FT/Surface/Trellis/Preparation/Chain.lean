/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Band
import FTQCLean.FT.Surface.Initialization.Detector

/-!
# The old sparsity test on a single time column

A run of b consecutive effective flips at one check is a connected
witness for the rolling proof's overflow predicate. This statement
makes no claim about failure of the actual output.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Detector

open FrameDem Window

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q] {T b : ℕ}

theorem chain {V : Type} (G : SimpleGraph V) (v : Fin (b + 1) ↪ V)
    (step : ∀ i : Fin b, G.Adj (v i.castSucc) (v i.succ)) :
    G.IsConnectedFinset (univ.map v) := by
  let w : Fin (b + 1) → (univ.map v : Set V) := fun i => ⟨v i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
  let H := G.induce (univ.map v : Set V)
  have h (i : Fin (b + 1)) : H.Reachable (w 0) (w i) := by
    induction i using Fin.induction with
    | zero => exact .refl _
    | succ j ih => exact ih.trans (SimpleGraph.Adj.reachable (show H.Adj _ _ from step j))
  have a (x : (univ.map v : Set V)) : H.Reachable (w 0) x := by
    obtain ⟨j, _, hj⟩ := mem_map.mp x.property
    rw [show x = w j from Subtype.ext hj.symm]
    exact h j
  let : Nonempty (univ.map v : Set V) := ⟨w 0⟩
  exact ⟨fun x y => (a x).symm.trans (a y)⟩

def column (P : Type) (c : Q) (hw : b ≤ T + 1) : Fin b ↪ Fault P Q T where
  toFun i := Sum.inr (i.castLE hw, c)
  inj' := fun _ _ h => Fin.ext
    (congrArg (fun i : Fin (T + 1) => i.val) (Prod.mk.inj (Sum.inr.inj h)).1)

omit [Fintype P] [Fintype Q] [DecidableEq Q] in
theorem index (c : Q) (hw : b ≤ T + 1) (i : Fin b) :
    column P c hw i = Sum.inr (i.castLE hw, c) := rfl

theorem adjacent (H : Matrix Q P F2) (known : Bool) (c : Q) (hw : b + 1 ≤ T + 1)
    (i : Fin b) :
    (dem H known T).adjGraph.Adj (column P c hw i.castSucc) (column P c hw i.succ) := by
  refine ⟨fun e => (show i.castSucc ≠ i.succ by simp [Fin.ext_iff]) ((column P c hw).injective e),
    (⟨i.val + 1, by omega⟩, c), ?_, ?_⟩ <;>
    simp [index, dem, use, detMat, show i.val + 1 ≤ T by omega]

theorem dense [DecidableEq P] (H : Matrix Q P F2) (known : Bool) (c : Q)
    (hw : b + 1 ≤ T + 1) (f : Fault P Q T → F2)
    (yes : ∀ i : Fin (b + 1), flip f (i.castLE hw) c = 1) :
    Dense (dem H known T) (b + 1) f := by
  have sub : univ.map (column P c hw) ⊆ F2.support f := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact F2.mem_support.mpr ((yes i).trans_ne one_ne_zero)
  refine ⟨_, by simp, chain _ _ (adjacent H known c hw), ?_⟩
  rw [inter_eq_left.mpr sub]
  omega

end LatticeSurgery.Seam.Parallel.Initialization.Detector

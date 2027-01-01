/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Receive
import FTQCLean.FT.Surface.Initialization.Packet

/-!
# Paired input port for an actual preparation

Each sampling cycle provides one pair of X and Z report words.
The state contains both finite controllers. No other word is
available to the transition. One family can wait while the other
finishes its internal steps. Reading out the two held answers
implements the final feedback mask, on arbitrary tapes.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool) (b : ℕ)

abbrev Registers := B.x.Machine (!plus) b × B.z.Machine plus b

def initial : B.Registers plus b := (B.x.idle (!plus) b, B.z.idle plus b)

noncomputable def accept (s : B.Registers plus b) (w : (Z → F2) × (X → F2)) :
    B.Registers plus b :=
  (B.x.receive (!plus) b s.1 w.1, B.z.receive plus b s.2 w.2)

noncomputable def cycleAt (r : Tape P X Z) (s : B.Registers plus b) (i : ℕ) :=
  B.accept plus b s (if h : i < Fintype.card P + 1 then r ⟨i, h⟩ else 0)

noncomputable def runPort (r : Tape P X Z) :=
  (List.range (Fintype.card P + 1)).foldl (B.cycleAt plus b r) (B.initial plus b)

theorem paired (r : Tape P X Z) (l : List ℕ) (s : B.Registers plus b) :
    l.foldl (B.cycleAt plus b r) s =
      (l.foldl (B.x.send (!plus) b (fun i => (r i).1)) s.1,
        l.foldl (B.z.send plus b (fun i => (r i).2)) s.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, ih]
    simp only [cycleAt, accept, Checks.send, Detector.stream]
    split <;> rfl

theorem delivered_words (r : Tape P X Z) :
    B.runPort plus b r =
      (.inr (.inr (B.x.buffered (!plus) b (fun i => (r i).1))),
       .inr (.inr (B.z.buffered plus b (fun i => (r i).2)))) := by
  rw [runPort, paired, initial]
  exact Prod.ext (B.x.consumed _ _ _) (B.z.consumed _ _ _)

end Patch

end LatticeSurgery.Seam.Parallel.Initialization

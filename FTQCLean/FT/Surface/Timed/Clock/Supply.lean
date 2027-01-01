/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Connection

/-!
# Physical preparation times

Only the Y recipe needs a further pulse after the final correction.
An input bit is included in the same correction. The bound covers
the two rectangles used at every growth distance as well as the
target square patches.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open SurfaceGrowth
open Initialization (Block Square)

namespace Calendar

variable {K r n k : ℕ} {A B : Type}

inductive Builds : {P : Type} → [Fintype P] → [DecidableEq P] → ℕ → Draw (Block P) → Prop
  | basic {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
      [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z) (b : Bool)
      (f : Initialization.Pulse P X Z) :
      Builds (scan (Fintype.card P)) (G.sample b f)
  | data {m : ℕ} (f : Basis.Fault m) (b : F2) :
      Builds (scan (Fintype.card (SurfaceQubit m))) (Basis.draw f b)
  | folded {m : ℕ} (f : Basis.Fault m) (g : Fold.Site m → Stamp) :
      Builds (scan (Fintype.card (SurfaceQubit m)) + 1)
        (((square m).sample true f).map (Fold.finish g))

def extraBeat : Kind → ℕ
  | .basis _ => 0
  | .y => 1

def extra : Job K A B → ℕ
  | .inl (_, x) => extraBeat (purpose x)
  | .inr _ => 0

def cost (j : Job K A B) := scan (Fintype.card (Job.Shape j)) + extra j

theorem area (j : Job K A B) : Fintype.card (Job.Shape j) + 1 ≤ 3 * (K + 2) ^ 2 := by
  rcases j with ⟨_, _⟩|⟨_, i, _, _|_⟩
  · exact Job.area le_rfl le_rfl
  · exact Job.area (show i.val + 2 ≤ K + 1 by omega) (show i.val + 1 ≤ K + 1 by omega)
  · exact Job.area (show i.val + 2 ≤ K + 1 by omega) (show i.val + 2 ≤ K + 1 by omega)

theorem cost_bound (j : Job K A B) : cost j ≤ startupTime K := by
  have b : extra j ≤ 1 := by
    rcases j with ⟨a, x⟩|z
    · rw [extra]
      cases purpose x <;> simp [extraBeat]
    exact Nat.zero_le _
  have a := area j
  unfold cost scan startupTime
  omega

theorem ordinary {P X Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z) (b : Bool)
    (p : Ω → Finset (G.circuit b).Event) (f : Ω → (G.circuit b).Event → Stamp) (ω : Ω) :
    Builds (scan (Fintype.card P)) ((G.circuit b).run p f ω) :=
  .basic G b (G.draw p f ω)

theorem kind {Ω : Type} (m : ℕ) (x : Kind)
    (p : Ω → Finset (x.prepare m).Event) (f : Ω → (x.prepare m).Event → Stamp) (ω : Ω) :
    Builds (scan (Fintype.card (SurfaceQubit m)) + extraBeat x) ((x.prepare m).run p f ω) := by
  cases x with
  | basis b => exact ordinary (square m) b p f ω
  | y => exact .folded (Fold.input p f ω) (Fold.after p f ω)

theorem block {Ω : Type} (j : Job K A B)
    (p : Ω → Finset (Job.circuit j).Event)
    (f : Ω → (Job.circuit j).Event → Stamp) (ω : Ω) :
    Builds (cost j) ((Job.circuit j).run p f ω) := by
  rcases j with ⟨a, x⟩|⟨b, i, t, _|_⟩
  · exact kind (K + 1) (purpose x) p f ω
  · rw [cost, extra, add_zero]
    exact ordinary (Job.wide i) t p f ω
  · rw [cost, extra, add_zero]
    exact ordinary (Job.tall i) t p f ω

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

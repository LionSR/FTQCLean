/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.GuardedPoint
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Physical

/-!
# Every sparse path on the selected hardware preserves the joint experiment
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance SupportedChannel

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq J] [Fintype J] [Finite O] [DecidableEq O] {E : Ports}

theorem Corrects.selected_hardware (a : Adapter Q (words E T))
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (x : Wire A Q) (f : Wire B Q → O) (F : Finset (Occurrence P L R r u))
    (hg : coarse (locate P L R r u) k F = ∅)
    {N : Device T (grid (region S r A) E) (grid (region S r B) E)}
    (p : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value p y = a.load (repetition S r x))
    (hn : ((a.expand (physical P L R r u)).primeInputs p).Accounts
      ((InputMap.alphabet (a.gates G)).intact _) (fun j => decide (j ∈ F)) N) :
    born (f ∘ R.ballot r B ∘ a.read) (N.map (density y)) = expected u x f := by
  obtain ⟨M, hm, he⟩ := Net.at_input _ p y hn
  rw [hy] at hm he
  rw [Point.observed, ← expected_front u]
  refine Eq.trans (b := Point.outcome (a.load (repetition S r x))
    (f ∘ R.ballot r B ∘ a.read) M) ?_ ?_
  · funext z
    exact congrArg Complex.re (he _)
  change Point.outcome ((collect (region S r A) E T).symm (a.input (repetition S r x)))
    ((f ∘ R.ballot r B ∘ a.output) ∘ collect (region S r B) E T) M = _
  rw [Point.grouped]
  exact hc.guarded_point a hr hb hp hl hv ha hu (initial J A B) (final J A B) x f
    ((classified _).mp hg) (guard_point P L R a u F
      (Net.unroll_point (L := G.guard a) (u := (physical P L R r u).guard a) hm))

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

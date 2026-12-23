/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Release.Cost
import FTQCLean.FT.AharonovBenOr.Network.Response.JointThreshold

/-!
# Output of the released circuit

A draw fixes all physical fault sites. On that draw every simultaneous
set of affected wires receives one joint permissible operation. The
classical function applied to the measured wires now uses the vote.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Release

variable (P : Book G S m) (R : Reader G S m) [Nonempty S] [Nonempty B]

open scoped ComplexOrder

variable [Fintype J] [DecidableEq J] [DecidableEq O]

abbrev Joint (r : ℕ) (u : Net G J A B) (ht : (executed P R r u).Timed)
    (F : Finset (Occurrence P R r u)) :=
  (fullTimeline P R r u ht).Noise (flags P R u F)

def conditional (r : ℕ) (u : Net G J start B) (ht : (executed P R r u).Timed)
    (f : Wire B Q → O) (F : Finset (Occurrence P R r u)) (d : Joint P R r u ht F) : O → ℝ :=
  SupportedChannel.born (f ∘ R.ballot r B)
    (((fullTimeline P R r u ht).operate (flags P R u F) d).map 1)

theorem conditional_dist [Fintype O] (r : ℕ) (u : Net G J start B)
    (ht : (executed P R r u).Timed) (f : Wire B Q → O)
    (F : Finset (Occurrence P R r u)) (d : Joint P R r u ht F) :
    IsProbDist (conditional P R r u ht f F d) := by
  let M := (fullTimeline P R r u ht).operate (flags P R u F) d
  have hm : M.IsTP := (fullTimeline P R r u ht).operate_tp (flags P R u F) d
  refine SupportedChannel.born_dist _ (M.map_posSemidef Matrix.PosSemidef.one) ?_
  rw [KrausFamily.trace_map hm, region_identity, Complex.one_re]

theorem conditional_eq [Finite O] {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J start B) (hu : Completed D (front u))
    (ht : (executed P R r u).Timed) (f : Wire B Q → O)
    (F : Finset (Occurrence P R r u)) (d : Joint P R r u ht F)
    (hg : coarse (locate P R r u) k F = ∅) :
    conditional P R r u ht f F d = u.expected f := by
  rw [← expected u]
  exact Terminal.sparse_joint l hc hr hp hu (leaf J B) f ((classified _).mp hg) ht d

def mixture {Ω : Type} [Fintype Ω] (r : ℕ) (u : Net G J start B)
    (ht : (executed P R r u).Timed) (f : Wire B Q → O)
    (law : FaultRecordLaw (Occurrence P R r u) Ω)
    (d : ∀ F : Finset (Occurrence P R r u), Ω → Joint P R r u ht F) : O → ℝ :=
  mix law fun x => conditional P R r u ht f x.1 (d x.1 x.2)

def Accuracy [Fintype O] (r : ℕ) (u : Net G J start B)
    (ht : (executed P R r u).Timed) (f : Wire B Q → O) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (Occurrence P R r u) Ω),
    (∀ i, law.rates i ≤ q) →
    ∀ d, IsProbDist (mixture P R r u ht f law d) ∧
      statDist (mixture P R r u ht f law d) (u.expected f) ≤ ε

end Release

end

end FTQCLean.AharonovBenOr.LevelReduction

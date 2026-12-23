/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Address
import FTQCLean.FT.AharonovBenOr.Network.Channel.Preparation

/-!
# Error probability from the actual leaf draw

The device and its hidden records are not sampled again after
a level reduction. The microscopic inclusion law controls all
rectangle labels jointly, including physical addresses used more
than once.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open PhysicalClock

variable {G : Alphabet Q} {S : Ports} {m r k μ : ℕ} {J O L Ω : Type}
  [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
  [Fintype L] [DecidableEq L] [Fintype Ω]

def Book.average (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O) (wire : J × Address m r → Option L)
    (law : FaultRecordLaw L Ω) (d : Finset L × Ω → Hardware G (sites m r J)) : O → ℝ :=
  mix law fun x => P.output c r u f (marks (pull wire x.1)) (d x)

theorem Book.average_dist (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O) (wire : J × Address m r → Option L)
    (law : FaultRecordLaw L Ω) (d : Finset L × Ω → Hardware G (sites m r J)) :
    IsProbDist (P.average c r u f wire law d) :=
  mix_isProbDist law _ fun _ => P.output_dist _ _ _ _ _ _

variable {P : Book G S m} {c : Coding Q S}

theorem Book.LocalRule.accuracy (h : P.LocalRule c.cut k) (u : Net G J start B)
    (hp : u.Simple) (f : Wire B Q → O) (wire : J × Address m r → Option L)
    (hw : ReuseLE wire μ) (law : FaultRecordLaw L Ω)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : ∀ a, law.rates a ≤ q ^ μ)
    (d : Finset L × Ω → Hardware G (sites m r J)) :
    statDist (P.average c r u f wire law d) (u.expected f) ≤
      (Fintype.card J : ℝ) * bound m k q r := by
  refine mix_le law wire k hw hq hq1 hr
    (fun x => P.output c r u f (marks (pull wire x.1)) (d x))
    (fun _ => P.output_dist _ _ _ _ _ _) (u.expected_dist f) ?_
  intro x hx
  exact h.output_eq u hp f _ _ ((classified _).mp hx)

end

end FTQCLean.AharonovBenOr.LevelReduction

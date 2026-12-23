/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Adversary
import FTQCLean.FT.AharonovBenOr.Network.Response.JointSeparation

/-!
# Joint faults in the synchronized recursive library

The two-location countercheck separates the time-slice model
from products of local replacements. The source threshold test
has no restriction on the use of internal traces.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local instance] Thirteen.prime

local notation "Q₁₇" => fieldPorts 17
local notation "G₁" => polynomialAlphabet 17

example : 0 < Thirteen.jointRate := Thirteen.jointRate_pos

example : secured.Aligned (companion 17) := frame.aligned positive radius Thirteen.single

example : secured.LocalRule frame.nativeBoundary 1 :=
  frame.joint_rule positive radius Thirteen.single

example (x y : Q) (h : x ≠ y) :
    ∃ K : Device Q (active (fun _ : side one one => true)) (active (fun _ : side one one => true)),
      K.IsTP ∧ ∀ L R : Device Q one one, R.IsTP →
        (jointLift (fun _ : side one one => true) K).adjoint.map ≠
          (tensorDevice L R).adjoint.map := by
  obtain ⟨K, ht, he⟩ := joint_full (crossedPair Q)
  refine ⟨K, ht (crossed_tp _), fun L R hr => ?_⟩
  rw [he]
  exact crossed_not_product x y h L R hr

example (u : Net G J A B) (ht : u.Timed) :
    u.events.Perm (u.timeline ht).net.events ∧ u.ticks = (u.timeline ht).net.ticks ∧
      (u.timeline ht).net.space ≤ u.space ∧
      u.ideal.adjoint.map = (u.timeline ht).net.ideal.adjoint.map :=
  ⟨(u.timeline_spec ht).events, (u.timeline_spec ht).ticks, (u.timeline_spec ht).space,
    (u.timeline_spec ht).ideal⟩

example (u : Net G J A B) (ht : u.Timed) (a : J → Bool)
    (d : (u.timeline ht).Noise a) :
    (u.adversarial ht a d).IsTP ∧ (u.adversarial ht a d).adjoint.map ∈ u.response a :=
  ⟨u.adversarial_tp ht a d, u.adversarial_mem ht a d⟩

example (v : Net G₁ J start B) : Completed (companion 17) v :=
  polynomial_complete v

variable [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

example (v : Net G₁ J start B) (hn : v.Numbered) (ht : v.Timed) (read : Wire B Q₁₇ → O)
    {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    secured.Overhead frame.machineTime synchronized.capacity 1 ε r v ∧
      Fintype.card (secured.Occurrence r v) = (secured.compile r v).events.length ∧
      secured.JointAccuracy comparison r v (ready.timed_compile r v ht) read Thirteen.jointRate ε :=
  (Thirteen.joint_stochastic v hn ht read hε).2

example (v : Net G₁ J start B) (hn : v.Numbered) (ht : v.Timed) (read : Wire B Q₁₇ → O)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) (hr : η < Thirteen.jointRate) :
    let r := depth 1 v.events.length ε
    let clock := ready.timed_compile r v ht
    ∀ d : ∀ F : Finset (secured.Occurrence r v), secured.Joint r v clock F,
      let out := independent η fun F => secured.conditional comparison r v clock read F (d F)
      IsProbDist out ∧ statDist out (v.expected read) ≤ ε :=
  (Thirteen.independent_stochastic v hn ht read hε).2.2.2 η hη hr

end

end FTQCLean.AharonovBenOr.LevelReduction

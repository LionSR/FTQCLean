/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.JointOutput
import FTQCLean.FT.AharonovBenOr.Network.Response.Adversary
import FTQCLean.FT.AharonovBenOr.Network.Response.Independent

/-!
# Actual fault paths and joint conditional output laws

The clock is determined by the compiled net. A physical fault path
specifies the ports for each joint channel. Probabilities enter only
when complete channel executions are averaged over these paths.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock
open scoped ComplexOrder

namespace Book

variable [DecidableEq J] [DecidableEq O] {Ω : Type}

abbrev Joint (P : Book G S m) (r : ℕ) (u : Net G J A B) (ht : (P.compile r u).Timed)
    (F : Finset (P.Occurrence r u)) :=
  ((P.compile r u).timeline ht).Noise (P.flag u F)

def conditional (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (ht : (P.compile r u).Timed) (f : Wire B Q → O)
    (F : Finset (P.Occurrence r u)) (d : P.Joint r u ht F) : O → ℝ :=
  SupportedChannel.born (f ∘ c.outcome r B)
    (((P.compile r u).adversarial ht (P.flag u F) d).map 1)

theorem conditional_dist [Fintype O] (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (ht : (P.compile r u).Timed) (f : Wire B Q → O)
    (F : Finset (P.Occurrence r u)) (d : P.Joint r u ht F) :
    IsProbDist (P.conditional c r u ht f F d) := by
  let T := (P.compile r u).adversarial ht (P.flag u F) d
  have he : T.IsTP := (P.compile r u).adversarial_tp ht _ d
  refine SupportedChannel.born_dist _ (T.map_posSemidef Matrix.PosSemidef.one) ?_
  rw [KrausFamily.trace_map he, region_identity, Complex.one_re]

theorem LocalRule.conditional_eq [Fintype J] {R : Companion G} (h : P.LocalRule c.cut k)
    (hp : P.Aligned R) (u : Net G J start B) (hu : Completed R u)
    (ht : (P.compile r u).Timed) (f : Wire B Q → O)
    (F : Finset (P.Occurrence r u)) (d : P.Joint r u ht F) (hg : coarse (P.locate r u) k F = ∅) :
    P.conditional c r u ht f F d = u.expected f := by
  refine h.joint_output hp hu ((classified _).mp hg)
    ((P.compile r u).adversarial_tp ht (P.flag u F) d) ?_ f
  rw [← P.flag_eq]
  exact (P.compile r u).adversarial_mem ht _ d

def jointLaw [Fintype Ω] (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J start B)
    (ht : (P.compile r u).Timed) (f : Wire B Q → O)
    (law : FaultRecordLaw (P.Occurrence r u) Ω)
    (d : ∀ F : Finset (P.Occurrence r u), Ω → P.Joint r u ht F) : O → ℝ :=
  mix law fun x => P.conditional c r u ht f x.1 (d x.1 x.2)

def JointAccuracy [Fintype O] (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (ht : (P.compile r u).Timed) (f : Wire B Q → O) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (P.Occurrence r u) Ω),
    (∀ i, law.rates i ≤ q) →
    ∀ d : ∀ F : Finset (P.Occurrence r u), Ω → P.Joint r u ht F,
      IsProbDist (P.jointLaw c r u ht f law d) ∧
        statDist (P.jointLaw c r u ht f law d) (u.expected f) ≤ ε

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction

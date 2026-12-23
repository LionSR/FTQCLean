/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialAssembly
import FTQCLean.FT.AharonovBenOr.Network.Induction.PhaseTest

/-!
# Physical tests for the two-pass stochastic reduction
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open PhysicalClock

variable {G : Alphabet Q} {S : Ports} {m ℓ w p r : ℕ} {J O : Type}
    {P : Book G S m} {c : Coding Q S} {z : Probes c ℓ}

example (u : Net G J A B) (hu : u.events.Nodup) (h : J → Bool) :
    u.path h = Submodule.span ℂ (u.histories h) :=
  u.path_eq_span_histories h hu

example (x : Bool) :
    (KrausFamily.single PhaseTest.signGate).map (Matrix.single x x 1) =
      (KrausFamily.single (1 : Matrix Bool Bool ℂ)).map (Matrix.single x x 1) :=
  PhaseTest.basis_equal x

example : ¬ SameOutside PhaseTest.keep (KrausFamily.single PhaseTest.signGate)
    (KrausFamily.single (1 : Matrix Bool Bool ℂ)) :=
  PhaseTest.reference_detects

example (h : TwoPassCode P z w p) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J))
    (i : (P.decoded c.full r u a d).Index) :
    (P.decoded c.full r u a d).op i ∈ u.path (fun x => Labels.bad 1 (a x)) :=
  h.reduction.decoded_mem r u a d i

example [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (h : TwoPassCode P z w p) (u : Net G J start B)
    (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed) (f : Wire B Q → O)
    {ε : ℝ} (hε : 0 < ε) :
    P.Accurate c (depth 1 u.events.length ε) u f (cap m 1) ε :=
  ((h.threshold (J := J) (B := B) (O := O)).2 _ hε u hu hn ht f).2.2

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open TwoBlockSumBoundary.PolynomialFrame.Thirteen RecoveryFaultSets

attribute [local instance] Thirteen.prime

local notation "Q₁₇" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)

example : Covers (frame.polynomialCoding positive (by rw [Thirteen.single]; decide))
    frame.budget :=
  (frame.polynomialProbes positive (by rw [Thirteen.single]; decide)).covers

example {L : Type} [DecidableEq L] (e : frame.NativeClock (withTurns waits) ↪ L)
    (F : Finset L) (h : (hits e F).card ≤ 1)
    (d : frame.NativeStation (withTurns waits)) (j : Bool)
    (i : (frame.liveRepair positive e F d j).Index) :
    ContainsErrors frame.nativeBoundary ((frame.liveRepair positive e F d j).op i) :=
  frame.repair_confines positive (by rw [Thirteen.single]; decide) e F d j h i

example {H : Alphabet Q₁₇} (u : Stage H m Sites one one) (V : Device Q₁₇ one one)
    (hd : u.events.Nodup)
    (h : (1 : Act (words Sites Q₁₇) one one) ∈ grouping (u.path (fun _ => false))) :
    ¬ PhysicalProcedure (frame.polynomialProbes positive (by rw [Thirteen.single]; decide)) V u :=
  frame.raw_not_procedure positive (by rw [Thirteen.single]; decide) hd h

end

end FTQCLean.AharonovBenOr.LevelReduction

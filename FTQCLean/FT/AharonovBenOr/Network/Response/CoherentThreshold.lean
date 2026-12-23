/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Coherent

/-!
# The general local-noise simulation bound

The signed expansion uses the identity plus the channel difference.
The bound takes the stabilized trace norm as input and gives total
variation for the actual measured distribution.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SignedClock SupportedChannel
open scoped ComplexOrder

namespace Book

variable {w p : ℕ} [DecidableEq J] [DecidableEq O] [Fintype O]

theorem CoherentAccuracy.post {u : Net G J start B} {f : Wire B Q → O} {q ε : ℝ}
    (h : P.CoherentAccuracy c r u f q ε) {η : ℝ} (hη : 0 ≤ η) (hr : η < q)
    (d : PostGate G (P.Occurrence r u)) (hd : d.Within η) :
    IsProbDist (P.executed c r u f d.after) ∧
      statDist (P.executed c r u f d.after) (u.expected f) ≤ ε :=
  h η hη hr d.after (hd.close hη)

theorem LocalRule.coherent_threshold [Fintype J] {R : Companion G}
    (h : P.LocalRule c.cut k) (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p)
    (hm : 1 ≤ m) (hk : 0 < k) (u : Net G J start B) (hu : Completed R u)
    (hn : u.Numbered) (ht : u.Timed) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k u.events.length ε
    P.Overhead w p k (min (ε / 2) (1 / 2)) r u ∧
      (P.physical r u).Numbered ∧ (P.physical r u).Timed ∧
      P.CoherentAccuracy c r u f (limit m) ε := by
  intro r
  have ho := hs.overhead hw hp hm hk (min (ε / 2) (1 / 2)) u hn ht
  refine ⟨ho, P.physical_numbered ho.once, (Net.timed_index _ _).mpr ho.timed, ?_⟩
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ Matrix.PosSemidef.one ?_ _, ?_⟩
  · rw [region_identity, Complex.one_re]
  refine (h.coherent_error hk u hu ho.once f d (hd.mono hη.le)).trans ?_
  rw [← hn.count]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction

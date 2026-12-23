/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Volume
import FTQCLean.FT.AharonovBenOr.Network.Induction.Accuracy

/-!
# Stochastic threshold for a self-simulating circuit alphabet

This is a theorem about a book of circuits satisfying the explicit
one-level operator rule. It does not construct such a book for
every published computation code. The gate counts are derived from
the recursively substituted syntax, and the depth is fixed before
the joint noise law and all physical replacements are quantified.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open PhysicalClock

variable {G : Alphabet Q} {S : Ports} {m r k w p : ℕ} {J O : Type}
    {P : Book G S m} {c : Coding Q S}

def allowance (k v : ℕ) (ε : ℝ) (u b : ℕ) : ℝ :=
  u * ((b : ℝ) ^ 2 * logTarget v ε ^ Real.logb (k + 1 : ℝ) b)

structure Book.Overhead (P : Book G S m) (w p k : ℕ) (ε : ℝ) (r : ℕ)
    (u : Net G J A B) : Prop where
  once : (P.compile r u).events.Nodup
  timed : (P.compile r u).Timed
  volume : ((P.compile r u).events.length : ℝ) ≤
    allowance k u.events.length ε u.events.length m
  time : ((P.compile r u).ticks : ℝ) ≤ allowance k u.events.length ε u.ticks w
  space : ((P.compile r u).space : ℝ) ≤ allowance k u.events.length ε u.space p

theorem Book.Schedule.overhead [Fintype J] (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p)
    (hm : 1 ≤ m) (hk : 0 < k) (ε : ℝ) (u : Net G J A B) (h : u.Numbered) (ht : u.Timed) :
    P.Overhead w p k ε (depth k u.events.length ε) u where
  once := hs.once_compile _ _ h.once
  timed := hs.timed_compile _ _ ht
  volume := by
    refine le_trans (Nat.cast_le.mpr (hs.volume_compile _ _ h.once)) ?_
    rw [← h.count]
    exact resource_at_depth _ hk _ _ _ hm
  time := by
    rw [hs.ticks_compile]
    exact resource_at_depth _ hk _ _ _ hw
  space := le_trans (Nat.cast_le.mpr (hs.space_compile _ _)) (resource_at_depth _ hk _ _ _ hp)

/-- No global fault-path or probability estimate is required as input.
The local rule quantifies only over a single substituted symbol.
Preparation, delays and any quantum operations used for readout are
ordinary vertices. The last step is ideal basis measurement followed
by the stated recursive classical postprocessing. -/
theorem Book.LocalRule.stochastic_threshold [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] (h : P.LocalRule c.cut k) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) (μ : ℕ) :
    let r := depth k u.events.length ε
    0 < cap m k ^ μ ∧ P.Overhead w p k ε r u ∧
    ∀ (L Ω : Type) [Fintype L] [DecidableEq L] [Fintype Ω]
      (wire : J × Address m r → Option L), ReuseLE wire μ →
      ∀ (law : FaultRecordLaw L Ω), (∀ a, law.rates a ≤ cap m k ^ μ) →
      ∀ (d : Finset L × Ω → Hardware G (sites m r J)),
        IsProbDist (P.average c r u f wire law d) ∧
          statDist (P.average c r u f wire law d) (u.expected f) ≤ ε := by
  intro r
  refine ⟨pow_pos (cap_pos _ _) _, hs.overhead hw hp hm hk ε u hn ht, ?_⟩
  intro L Ω _ _ _ wire hw law hr d
  refine ⟨P.average_dist _ _ _ _ _ _ _, ?_⟩
  refine (h.accuracy u hu f wire hw law (cap_pos m k).le (cap_le_one m k) hr d).trans ?_
  rw [← hn.count]
  exact bound_at_depth _ _ hk hε

end

end FTQCLean.AharonovBenOr.LevelReduction

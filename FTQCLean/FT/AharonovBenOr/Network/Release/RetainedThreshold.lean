/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Retained
import FTQCLean.FT.AharonovBenOr.Network.Channel.ExtendBorn
import FTQCLean.FT.AharonovBenOr.Network.Response.PhysicalThreshold

/-!
# A stochastic threshold allowing intermediate trace vertices

Use the comparison circuit only for equality on sparse records.
The location set, timing and space are those of the original net.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

open PhysicalClock

variable {m k r w p : ℕ} {P : Book G S m} {c : Coding Q S}
    [DecidableEq O]

theorem Book.LocalRule.retained_output (h : P.LocalRule c.cut k) (u : Net G J start B)
    (hu : Retainable u) (f : Wire B Q → O) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) (ha : ∀ j, Labels.Sparse k (a j)) :
    P.output c r u f a d = u.expected f := by
  obtain ⟨_, _, hp, e, _⟩ := hu
  exact h.output_of_extension e hp f a d ha

variable [Fintype J] [DecidableEq J] [Fintype O]

theorem Book.LocalRule.retained_accuracy {μ : ℕ} {L Ω : Type}
    [Fintype L] [DecidableEq L] [Fintype Ω] (h : P.LocalRule c.cut k)
    (u : Net G J start B) (hu : Retainable u) (f : Wire B Q → O)
    (wire : J × Address m r → Option L) (hw : ReuseLE wire μ) (law : FaultRecordLaw L Ω)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : ∀ a, law.rates a ≤ q ^ μ)
    (d : Finset L × Ω → Hardware G (sites m r J)) :
    statDist (P.average c r u f wire law d) (u.expected f) ≤
      (Fintype.card J : ℝ) * bound m k q r := by
  refine mix_le law wire k hw hq hq1 hr
    (fun x => P.output c r u f (marks (pull wire x.1)) (d x))
    (fun _ => P.output_dist _ _ _ _ _ _) (u.expected_dist f) ?_
  intro x hx
  exact h.retained_output u hu f _ _ ((classified _).mp hx)

theorem Book.LocalRule.retained_threshold (h : P.LocalRule c.cut k) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : Retainable u) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k u.events.length ε
    P.Overhead w p k ε r u ∧
    Fintype.card (P.Occurrence r u) = (P.compile r u).events.length ∧
    P.Accurate c r u f (cap m k) ε := by
  intro r
  have ho := hs.overhead hw hp hm hk ε u hn ht
  refine ⟨ho, P.occurrence_count ho.once, ?_⟩
  intro Ω _ law hr d
  rw [P.measured_eq]
  refine ⟨P.average_dist _ _ _ _ _ _ _, ?_⟩
  have hs₁ : ∀ a, law.rates a ≤ cap m k ^ 1 := by simpa only [pow_one] using hr
  refine (h.retained_accuracy u hu f _ (P.locate_once r u) law
    (cap_pos _ _).le (cap_le_one _ _) hs₁ d).trans ?_
  rw [← hn.count]
  exact bound_at_depth _ _ hk hε

end

end FTQCLean.AharonovBenOr.LevelReduction

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.JointLaw

/-!
# A stochastic threshold with one joint channel per tick

The conditional statement holds at each entire sparse path, and
the finite bad-path estimate is applied to the occupied addresses.
A specialization gives the independent law of Definitions 7 and 8.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Book

variable [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O] {w p : ℕ}

theorem LocalRule.joint_threshold {R : Companion G} (h : P.LocalRule c.cut k)
    (hp : P.Aligned R) (hs : P.Schedule w p) (hw : 1 ≤ w) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (hk : 0 < k) (u : Net G J start B) (hu : Completed R u) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k u.events.length ε
    P.Overhead w p k ε r u ∧
    Fintype.card (P.Occurrence r u) = (P.compile r u).events.length ∧
    P.JointAccuracy c r u (hs.timed_compile r u ht) f (cap m k) ε := by
  intro r
  have ho := hs.overhead hw hb hm hk ε u hn ht
  refine ⟨ho, P.occurrence_count ho.once, ?_⟩
  intro Ω _ law hr d
  let out := fun x : Finset (P.Occurrence r u) × Ω =>
    P.conditional c r u ho.timed f x.1 (d x.1 x.2)
  have hd (x) : IsProbDist (out x) := P.conditional_dist _ _ _ _ _ _ _
  have he (x : Finset (P.Occurrence r u) × Ω) (hx : coarse (P.locate r u) k x.1 = ∅) :
      out x = u.expected f :=
    h.conditional_eq hp u hu _ _ _ _ hx
  have hh : ∀ i, law.rates i ≤ cap m k ^ 1 := by simpa only [pow_one] using hr
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine (mix_le law _ k (P.locate_once r u) (cap_pos _ _).le (cap_le_one _ _) hh out hd
    (u.expected_dist f) he).trans ?_
  rw [← hn.count]
  exact bound_at_depth _ _ hk hε

omit [Fintype J] in
theorem JointAccuracy.independent {u : Net G J start B} {ht : (P.compile r u).Timed}
    {f : Wire B Q → O} {ε q η : ℝ} (h : P.JointAccuracy c r u ht f q ε)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hq : η ≤ q)
    (d : ∀ F : Finset (P.Occurrence r u), P.Joint r u ht F) :
    let out := LevelReduction.independent η fun F => P.conditional c r u ht f F (d F)
    IsProbDist out ∧ statDist out (u.expected f) ≤ ε := by
  dsimp only
  rw [independent_eq h₀ h₁]
  exact h Unit (coins _ η h₀ h₁) (fun _ => hq) (fun F _ => d F)

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction

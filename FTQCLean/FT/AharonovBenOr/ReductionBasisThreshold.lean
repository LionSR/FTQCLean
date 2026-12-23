/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisLaw

/-!
# The stochastic threshold through both interfaces

The same finite network serves all classical input words. On each
one, the estimate holds for every permitted distribution of faults
and every path-dependent sequence of joint output operations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

variable [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O] {w p : ℕ}

theorem threshold {D : Companion G} (l : P.LocalRule c.cut k) (hc : c.Margin)
    (hl : L.Writes c k) (hr : R.Correct c k) (ha : P.Aligned D) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hb : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J A B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (a : Wire A Q) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k (volume u) ε
    ∃ ho : Cost P L R w p k ε r u,
      Fintype.card (Occurrence P L R r u) = (executed P L R r u).events.length ∧
      Accuracy P L R r u ho.timed a f (cap m k) ε := by
  intro r
  have ho := cost P L R hs hw hb hm hk ε u hn ht
  refine ⟨ho, count P L R ho.once, ?_⟩
  intro Ω _ law hq d
  let out := fun x : Finset (Occurrence P L R r u) × Ω =>
    conditional P L R r u ho.timed a f x.1 (d x.1 x.2)
  have hd (x) : IsProbDist (out x) := conditional_dist P L R _ _ _ _ _ _ _
  have he (x : Finset (Occurrence P L R r u) × Ω) (hx : coarse (locate P L R r u) k x.1 = ∅) :
      out x = expected u a f :=
    conditional_eq P L R l hc hl hr ha u hu _ a _ _ _ hx
  have hh : ∀ i, law.rates i ≤ cap m k ^ 1 := by simpa only [pow_one] using hq
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine (mix_le law _ k (once P L R r u) (cap_pos _ _).le (cap_le_one _ _) hh out hd
    (expected_dist u a f) he).trans ?_
  rw [← volume_eq u hn]
  exact bound_at_depth _ _ hk hε

theorem independent {u : Net G J A B} {ht : (executed P L R r u).Timed}
    {a : Wire A Q} {f : Wire B Q → O} {ε q η : ℝ} (h : Accuracy P L R r u ht a f q ε)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hq : η ≤ q)
    (d : ∀ F : Finset (Occurrence P L R r u), Joint P L R r u ht F) :
    let out := LevelReduction.independent η fun F => conditional P L R r u ht a f F (d F)
    IsProbDist out ∧ statDist out (expected u a f) ≤ ε := by
  dsimp only
  rw [independent_eq h₀ h₁]
  exact h Unit (coins _ η h₀ h₁) (fun _ => hq) (fun F _ => d F)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction

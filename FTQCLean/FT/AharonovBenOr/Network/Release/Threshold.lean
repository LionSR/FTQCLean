/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Release.Law

/-!
# Stochastic threshold with physical output processing

The depth is determined before all stochastic path draws and joint
channels. The only final operation on the measured symbols is the
classical vote followed by the user’s requested report.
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

variable [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O] {w p : ℕ}

theorem threshold {D : Companion G} (l : P.LocalRule c.cut k) (hc : c.Margin)
    (hr : R.Correct c k) (ha : P.Aligned D) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hb : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k (volume u) ε
    ∃ ho : Cost P R w p k ε r u,
      Fintype.card (Occurrence P R r u) = (executed P R r u).events.length ∧
      Accuracy P R r u ho.timed f (cap m k) ε := by
  intro r
  have ho := cost P R hs hw hb hm hk ε u hn ht
  refine ⟨ho, count P R ho.once, ?_⟩
  intro Ω _ law hq d
  let out := fun x : Finset (Occurrence P R r u) × Ω =>
    conditional P R r u ho.timed f x.1 (d x.1 x.2)
  have hd (x) : IsProbDist (out x) := conditional_dist P R _ _ _ _ _ _
  have he (x : Finset (Occurrence P R r u) × Ω) (hx : coarse (locate P R r u) k x.1 = ∅) :
      out x = u.expected f :=
    conditional_eq P R l hc hr ha u hu _ _ _ _ hx
  have hh : ∀ i, law.rates i ≤ cap m k ^ 1 := by simpa only [pow_one] using hq
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine (mix_le law _ k (once P R r u) (cap_pos _ _).le (cap_le_one _ _) hh out hd
    (u.expected_dist f) he).trans ?_
  rw [← volume_eq u hn]
  exact bound_at_depth _ _ hk hε

theorem independent {u : Net G J start B} {ht : (executed P R r u).Timed}
    {f : Wire B Q → O} {ε q η : ℝ} (h : Accuracy P R r u ht f q ε)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hq : η ≤ q)
    (d : ∀ F : Finset (Occurrence P R r u), Joint P R r u ht F) :
    let out := LevelReduction.independent η fun F => conditional P R r u ht f F (d F)
    IsProbDist out ∧ statDist out (u.expected f) ≤ ε := by
  dsimp only
  rw [independent_eq h₀ h₁]
  exact h Unit (coins _ η h₀ h₁) (fun _ => hq) (fun F _ => d F)

end Release

end

end FTQCLean.AharonovBenOr.LevelReduction

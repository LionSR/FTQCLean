/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumJoint
import FTQCLean.FT.AharonovBenOr.Network.Release.Threshold

/-!
# End-to-end stochastic accuracy and cost with the code's own quantum reader
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

open PhysicalClock Release

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m} {D : Companion G}
variable [Nonempty S] [Nonempty Q] [Nonempty B]
    [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O] {p : ℕ}

theorem Corrects.stochastic (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb₁ : ρ + 1 ≤ q) (hp : P.LocalRule (cut c ρ) k) (hv : Consistent R c k ρ)
    (ha : P.Aligned D) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hb : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k (volume u) ε
    ∃ ho : Cost P R w p k ε r u,
      Fintype.card (Occurrence P R r u) = (executed P R r u).events.length ∧
      Accuracy P R r u ho.timed f (cap m k) ε := by
  intro r
  have ho := Release.cost P R hs hw hb hm hk ε u hn ht
  refine ⟨ho, Release.count P R ho.once, ?_⟩
  intro Ω _ law hq d
  let out := fun x : Finset (Occurrence P R r u) × Ω =>
    conditional P R r u ho.timed f x.1 (d x.1 x.2)
  have hd (x) : IsProbDist (out x) := conditional_dist P R _ _ _ _ _ _
  have he (x : Finset (Occurrence P R r u) × Ω) (hx : coarse (locate P R r u) k x.1 = ∅) :
      out x = u.expected f := by
    rw [← Release.expected u]
    exact hc.sparse_joint hr hb₁ hp hv ha hu (leaf J B) f ((classified _).mp hx) ho.timed _
  have hh : ∀ i, law.rates i ≤ cap m k ^ 1 := by simpa only [pow_one] using hq
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine (mix_le law _ k (once P R r u) (cap_pos _ _).le (cap_le_one _ _) hh out hd
    (u.expected_dist f) he).trans ?_
  rw [← volume_eq u hn]
  exact bound_at_depth _ _ hk hε

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Panel
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumRead

/-!
# Lifting the physical observable across the core before its terminal
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

variable [DecidableEq J] [Nonempty Q] [Nonempty B]
    {u : Net G J A B} {s : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}
    {a : Record J m} {z : J → Bool}

theorem observe_step (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hk : ℓ + 1 ≤ q)
    (t : Trace P c ℓ w u (fun _ => Rule.zero))
    (hz : ∀ j ∈ u.events, z j = (t.marks j).run a)
    (hd : ∀ {U : Space Q B A} {Y : Space Q (grid B S) (grid A S)},
      Fit c (level ℓ (fun _ : A => Rule.zero) a) (level ℓ t.out a) U (grouping Y) →
      ∀ {x y : Wire (grid B S) Q},
      Populated ((s.expand P R).emerge a Y) x → Off (a ∘ (s.expand P R).marks) x y →
      ∃ b, Populated (s.emerge z U) b ∧ Off (z ∘ s.marks) b (voted R.vote y))
    (hu : Observes s u z D g) :
    Observes (s.expand P R) (P.grow u) a
      (fun z => (compareBlocks c v B).adjoint.map (D z)) (g ∘ voted R.vote) := by
  obtain ⟨e, he⟩ := t.fits a z hz
  have hh (i : O) : CommutesOn (u.path z) e.output (D i) := by
    rcases hu.ready with ht | h₀
    · exact ht i _ e.after
    rw [show e.output = Clean B from funext (he h₀)]
    exact commutes_clean _ _
  have hb := upper hl.le t.out a
  refine ⟨?_, Or.inl (fun y => stable_test hc hr hk hb e (hh y)), ?_⟩
  · intro _
    rw [← map_sum, hu.resolves, pull_one _ (hr.compare_tp _)]
  intro i x hx y hy
  have hf := filter_fit hc hr (by omega : ℓ ≤ q) hb e (hh i)
  obtain ⟨b, h', ho⟩ := hd hf hx hy
  exact hu.report i b h' _ ho

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

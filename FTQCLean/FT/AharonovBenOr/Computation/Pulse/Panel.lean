/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Vote
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReadPanel

/-!
# A decoder uses the smaller radius until an incoming charge marks its result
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

variable [Nonempty B] {e : B ↪ J} {U : Space Q B A} {a : A → ℕ} {g : B → Rule J m 1}

theorem panel {W : Space Q (grid B S) (grid A S)}
    {h : J × Fin m → Bool} {z : J → Bool}
    (hw : Fit c a (level ℓ g h) U (grouping W)) (hr : Consistent R c 1)
    (he : ∀ i, z (e i) = false → (g i).run h = false ∧ tally (slot h (e i)) ≤ 1)
    {x y : Wire (grid B S) Q}
    (hx : Populated (serial ((R.panel e).net.path h) W) x)
    (hy : Off (h ∘ R.below e) x y) :
    ∃ a, Populated U a ∧ Off (z ∘ e) a (voted R.vote y) := by
  let Z := fun i => R.body.path (h ∘ Prod.mk (e i))
  have hsub := (R.panel e).span h (R.panel_once e)
  have hs : serial (grouping ((R.panel e).net.path h)) (grouping W) ≤
      serial (bankSpan Z) (grouping W) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact serial_mem (hsub hm) hn
  refine contract (Z := Z) hw ?_
    ((populated_group hx).mono ((grouping_serial _).trans hs)) hy
  intro i hi
  obtain ⟨hg, hh⟩ := he i hi
  rw [level, hg, ite_eq_right (by decide)]
  exact hr _ hh

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

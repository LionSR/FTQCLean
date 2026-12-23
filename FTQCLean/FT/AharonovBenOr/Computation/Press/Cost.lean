/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Layout

/-!
# The printed installation has both physical guarantees at the requested precision
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam

variable [Nonempty S] [Nonempty A] [Nonempty B]
    {h : Definition20 (Target.alphabet W) W S q ℓ} {Z : Installation W S H}
    {D : Synthesis W G w d} {z : Seam.Panel H A B} {u : Net G J A B} {j : ℕ}

def bill (Z : Installation W S H) (k w d : ℕ) :=
  prices (factor w d) k (Launch.bill Z k (work w d) d)

theorem Installed.certified (hi : Installed Z D k j u z)
    (hz : Z.Ready h) (hg : G.Bounded k) (ht : u.Timed) (hp : Precision j ε) :
    (bill Z k w d).Holds u z ε ∧ Launch.Physical z u Z.device.threshold ε := by
  have hr := Issued.receipt hi hg (Entrance.canonical_numbered u)
  have he : 0 < accuracy w d k j (Entrance.canonical u).events.length := reserve_pos _ _ _
  obtain ⟨hc, hs⟩ := Launch.Receipt.checked hz hg (Entrance.canonical_numbered u)
    ((Entrance.canonical_timed u).mpr ht) he hr
  obtain ⟨hb, hy⟩ := Launch.unnumber hc hs
  rw [Entrance.canonical_length] at hb hy
  refine ⟨charge_total hp hb, Launch.Simulates.physical ?_⟩
  intro b O _ _ f
  apply (hy b O f).transfer (δ := 0)
  · simp [statDist]
  rw [add_zero]
  exact hp.local _ _

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

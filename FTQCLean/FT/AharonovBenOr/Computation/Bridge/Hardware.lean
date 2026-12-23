/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Family

/-!
# A supplied-code threshold with an arbitrary hardware dimension
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock Target Entrance

variable {W : SetUp Q}

/-- Choose the code implementation first. For every universal target
the threshold is uniform over bounded source alphabets of the target
dimension. No gate for transversal control of the supplied code is
assumed. Each input pin receives an unencoded target letter. -/
theorem Definition20.theorem14_selected_hardware
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet W).clocked, Z.Ready h ∧
    ∀ (T : Ports) (Y : Alphabet T) (hw : Y.UniversalFamily),
      let _ := @Nontrivial.to_nonempty T hw.dimension
      ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q))
        (D : Transit.Backend Z g Y), 0 < D.threshold ∧
      ∀ b : ℕ, ∃ (w d : ℕ) (C : Launch.Cost), ∀ V : Alphabet T, V.Bounded b →
        ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net V J A B),
          u.Timed → ∀ ε : ℝ, 0 < ε →
          (∃ z, Transit.Built D a b w d u ε z) ∧ ∀ z, Transit.Built D a b w d u ε z →
            C.Holds u z ε ∧
            ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
              (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.rows.net.Live Ω),
                (∀ i, p.rates i ≤ D.threshold) → ∀ d : ∀ F, Ω → z.rows.Fault F,
                let out := z.rows.law (x ∘ z.source) (f ∘ z.read) p d
                IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
              (∀ η : ℝ, 0 ≤ η → η < D.threshold →
                ∀ d : PostGate Y z.names, d.Within η →
                let out := z.rows.net.noisy d.after (density (x ∘ z.source)) (f ∘ z.read)
                IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  let _ := h.sites
  obtain ⟨Z, hz⟩ :=
    Launch.installed h hf hq (alphabet W).clocked (clocked_complete h.universal)
  exact ⟨Z, hz, fun _ _ hw => Transit.adapters hz hw⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

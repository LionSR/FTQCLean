/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Threshold

/-!
# Calibration and dimension-changing hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Seam PhysicalClock Entrance Target

-- The old calibration bound alone is too large to imply the new one.
example : strength 1 1 < SignedClock.limit 1 := by
  norm_num [strength, SignedClock.limit]

example : SignedClock.limit (accuracyIndex 1 1) ≤ strength 1 1 :=
  limit_strength 1 1

example (Z : JointBackend G H (accuracyIndex m w)) :
    Z.slots * Z.threshold + jointLimit (accuracyIndex m w) / 4 ≤ strength m w :=
  calibrated Z

-- The trace-preserving comparison changes local dimension.
example {E : Ports} (a : Adapter Q (words E T)) (D : Device Q A B)
    (hd : D.IsTP) :
    (extract a D).IsTP :=
  extract_tp a hd

-- All source arities and error budgets share the same target rate.
example {W : SetUp Q} (h : Definition20 (alphabet W) W S 4 2)
    (hf : W.letters.Finite) (D : Control (alphabet W).clocked)
    (hd : D.Acts h.code W.blank) (V : Alphabet T) (hw : V.UniversalFamily) :
    ∃ (Y : InputCompiler W S 1) (g : Adapter Q (words Q T))
        (a : Adapter T (words T Q)) (μ : ℝ), 0 < μ ∧ ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A T)) Q) (grid (region S r (grid B T)) Q)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        (Fintype.card (grid (region S r (grid B T)) Q) : ℝ) ≤
          Fintype.card B * E.cost u.events.length ε ∧
        ∀ x : Wire A T,
          let v := a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read
          ∀ η : ℝ, 0 ≤ η → η < μ → ∀ d : PostGate V I, d.Within η →
          let out := z.net.noisy d.after (density (Entrance.copies S T Q r x)) v
          IsProbDist out ∧ variation out (expected u x id) ≤ ε := by
  obtain ⟨Y, g, a, μ, hp, hall⟩ := h.theorem14_two_spread hf (by decide) D hd V hw
  refine ⟨Y, g, a, μ, hp, fun b => ?_⟩
  obtain ⟨C, E, hr⟩ := hall b
  refine ⟨C, E, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, _, ho, hz⟩ := hr K hk J A B u ht ε he
  exact ⟨r, I, z, hn, ht', hc, ho, fun x => (hz x _ id).2⟩

#check Seam.parents
#check Seam.digit_distance
#check Definition20.theorem14_two_spread

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

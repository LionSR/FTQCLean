/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Hardware
import FTQCLean.FT.AharonovBenOr.Computation.Supply.HardwareHeadline

/-!
# Two-spread universal threshold on arbitrary universal hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance Target

variable {W : SetUp Q} {E : Ports} {V : Alphabet T}

attribute [local irreducible] SignedClock.limit

/-- The target hardware may use a different local dimension and a
different universal family from the computation code. Hardware receives
literal copies of the input letters. One execution and one ballot are
shared across all inputs, reports and noise experiments. -/
theorem Definition20.theorem14_two_spread
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank)
    (V : Alphabet T) (hw : V.UniversalFamily) :
    ∃ (Y : InputCompiler W S 1)
      (g : Adapter Q (words Q T)) (a : Adapter T (words T Q)) (μ : ℝ), 0 < μ ∧
      ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A T)) Q) (grid (region S r (grid B T)) Q)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        (Fintype.card (grid (region S r (grid A T)) Q) : ℝ) ≤
          Fintype.card A * E.cost u.events.length ε ∧
        (Fintype.card (grid (region S r (grid B T)) Q) : ℝ) ≤
          Fintype.card B * E.cost u.events.length ε ∧
        ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
          let x' := Entrance.copies S T Q r x
          let f' := f ∘ a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read
          (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
            (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.Fault F,
            let out := z.law x' f' p d
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
          (∀ η : ℝ, 0 ≤ η → η < μ →
            ∀ d : PostGate V I, d.Within η →
            let out := z.net.noisy d.after (density x') f'
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  by_cases hu : ℓ = 1
  · subst ℓ
    exact ⟨h.library D hf hq, h.theorem14_hardware hf hq D hd V hw⟩
  have hl : 1 < ℓ := by have := h.positive; omega
  let Y := Seam.library h D hf hl hq
  obtain ⟨k, hv⟩ := Seam.library_valid h D hf hl hq hd
  obtain ⟨g, a, μ, hp, hall⟩ := Seam.hardware Y h hv hl hq V hw.dimension hw.complete
  refine ⟨Y, g, a, μ, hp, fun b => ?_⟩
  obtain ⟨C, E, hr⟩ := hall b
  refine ⟨C, E, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, hi, ho, hz⟩ := hr K hk J A B u ht ε he
  refine ⟨r, I, z, hn, ht', hc, hi, ho, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hl⟩ := hz x O f
  exact ⟨fun _ _ p => hs.recorded p, fun _ => hl.physical⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

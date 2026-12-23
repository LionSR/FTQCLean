/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Radius.External
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Universal

/-!
# Repeated input and target substitution with distinct radii and fault counts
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

-- The hardware and source share an alphabet of letters T. The computation
-- code can use a different local dimension Q, including prime qudits.
example
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : (ℓ + 1) * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank)
    (Z : SetUp T) (hz : Z.Valid) :
    let V := alphabet Z
    let Y := h.radiusLibrary D hf hq
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q)) (μ : ℝ), 0 < μ ∧
      ∃ (C : Budget) (E : Polylog),
      ∀ K : Alphabet T, K.Bounded 2 →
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
          let x' := copies S T Q r x
          let f' := f ∘ a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read
          (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
            (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.Fault F,
            let out := z.law x' f' p d
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
          (∀ η : ℝ, 0 ≤ η → η < μ →
            ∀ d : PostGate V I, d.Within η →
            let out := z.net.noisy d.after (density x') f'
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  obtain ⟨g, a, μ, hμ, all⟩ :=
    h.theorem14_radius hf hq D hd (alphabet Z) (Alphabet.universal_target hz)
  exact ⟨g, a, μ, hμ, all 2⟩

#check Definition20.theorem14_radius

example (h : Definition20 (alphabet W) W S 6 2) (hf : W.letters.Finite)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    let Y := h.radiusLibrary D hf (by decide)
    Loads Y.loader h.code 1 2 ∧ Consistent Y.reader h.code 1 2 := by
  have hc := h.radius_verified D hf (by decide) hd
  exact ⟨hc.loads, hc.readerRule⟩

#check Definition20.theorem12_13_external

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Family

/-!
# Raw repeated inputs for the supplied code without a controlled-label equation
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

/-- Direct compilation with a supplied finite self-recursive code and a
universal physical alphabet of the same dimension. The installation
and tolerance are fixed before the source family. For every timed source
there is an actual installation receipt. Every circuit with that receipt
satisfies the bill and the two physical output estimates. -/
theorem Definition20.theorem14_selected
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (H : Alphabet Q) (hw : H.UniversalFamily) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S H, Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∀ k : ℕ, ∃ w d : ℕ, ∃ C : Launch.Cost, ∀ G : Alphabet Q, G.Bounded k →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net G J A B),
        u.Timed → ∀ ε : ℝ, 0 < ε →
        (∃ z, Launch.Built Z k w d u ε z) ∧ ∀ z, Launch.Built Z k w d u ε z →
          C.Holds u z ε ∧
          ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
            (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.rows.net.Live Ω),
              (∀ i, p.rates i ≤ Z.device.threshold) → ∀ d : ∀ F, Ω → z.rows.Fault F,
              let out := z.rows.law (x ∘ z.source) (f ∘ z.read) p d
              IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
            (∀ η : ℝ, 0 ≤ η → η < Z.device.threshold →
              ∀ d : PostGate H z.names, d.Within η →
              let out := z.rows.net.noisy d.after (density (x ∘ z.source)) (f ∘ z.read)
              IsProbDist out ∧ variation out (expected u x f) ≤ ε) :=
  Launch.family h hf hq H hw.complete

/-- Specializing the installation to the supplied native alphabet
itself. The selector and memory have been physically compiled. -/
theorem Definition20.theorem12_13_selected
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet W).clocked, Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∃ w d : ℕ, ∃ C : Launch.Cost,
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
        (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        (∃ z, Launch.Built Z (maxPorts W) w d u ε z) ∧
        ∀ z, Launch.Built Z (maxPorts W) w d u ε z →
          C.Holds u z ε ∧ Launch.Physical z u Z.device.threshold ε := by
  let _ := h.sites
  obtain ⟨Z, hz, hp, hall⟩ :=
    Launch.family h hf hq (alphabet W).clocked (clocked_complete h.universal)
  obtain ⟨w, d, C, hc⟩ := hall (maxPorts W)
  exact ⟨Z, hz, hp, w, d, C, hc _ (clocked_arity h.universal)⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

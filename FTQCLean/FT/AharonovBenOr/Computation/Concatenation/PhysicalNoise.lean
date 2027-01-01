/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Threshold

/-!
# Theorem 14 for noise on every wire

In a laboratory every qudit has its own noise: decoherence, damping, inaccurate gates.
`theorem14_onWires` is Theorem 14 of Aharonov and Ben-Or for such noise. After every gate an
arbitrary channel acts on every output wire, and all these channels are at diamond distance at most
`δ` from the identity. There is a threshold for `δ`.

`FTQCLean/Quantum/Channel/Diamond/NearIdentity.lean` has the distance for the usual channels. For
qubits, an error with probability `p`, for example depolarizing noise, has `δ = 2 p`; amplitude
damping has `δ = 3 p`; a wrong unitary `U` has `δ = 2 ‖U - 1‖`; an interaction `U` with a fresh
environment also has `δ = 2 ‖U - 1‖`.

Source: D. Aharonov, M. Ben-Or, SIAM J. Comput. 38 (2008), Section 2 ("Connection to Specific Noise
Processes") and Theorem 14.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

open ComputationCode Target Entrance SupportedChannel

variable {T : Ports}

theorem output_card_le (Y : SetUp T) (g : (alphabet Y).Symbol) :
    Fintype.card ((alphabet Y).output g) ≤ maxPorts Y :=
  (le_max_right _ _).trans (ports_bound (W := Y) (some g))

/-- Theorem 14 of Aharonov and Ben-Or for independent noise on the wires. The bounds on the
compiled circuit are those of `theorem14`. -/
theorem theorem14_onWires {Y : SetUp T} (hw : Y.Valid) :
    ∃ (δ₀ : ℝ) (V : VotingRule T T), 0 < δ₀ ∧ ∀ L : SetUp T, L.Valid → ∃ C : Launch.Cost,
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source L) J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        let n := Fintype.card A
        let v := u.events.length
        ∃ z : Seam.Panel (alphabet Y) A B,
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (z.rows.net.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (z.rows.net.events.length : ℝ) ≤ v * C.program.size.cost v ε ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost v ε ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost v ε ∧
          (∃ r, V.Reads r z.read) ∧
          ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O)
            (K : z.names → ∀ g : (alphabet Y).Symbol, (alphabet Y).output g → KrausFamily T T)
            (hK : ∀ j g b, (K j g b).IsTP) (δ : ℝ), 0 ≤ δ → δ < δ₀ →
            (∀ j g b, IndependentNoise.diamondNorm ((K j g b).map - LinearMap.id) ≤ δ) →
            let out := z.rows.net.noisy (PostGate.onWires K hK).after (density (x ∘ z.source))
              (f ∘ z.read)
            IsProbDist out ∧ variation out (expected u x f) ≤ ε := by
  obtain ⟨μ, V, hμ, h⟩ := theorem14 hw
  have hn : (0 : ℝ) < maxPorts Y := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨μ / maxPorts Y, V, div_pos hμ hn, fun L hl => ?_⟩
  obtain ⟨C, hC⟩ := h L hl
  refine ⟨C, fun J A B u ht ε hε => ?_⟩
  obtain ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hz⟩ := hC J A B u ht ε hε
  refine ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun x O _ _ f K hK δ hδ hδ₀ hd => ?_⟩
  exact (hz x O f).2 (maxPorts Y * δ) (by positivity) ((lt_div_iff₀' hn).mp hδ₀) _
    (PostGate.onWires_within hK hδ hd (output_card_le Y))

end

end FTQCLean.AharonovBenOr.Network

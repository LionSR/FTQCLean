/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.SharedThreshold
import FTQCLean.FT.AharonovBenOr.Lattice.LayeredCircuits
import FTQCLean.FT.Threshold.CorrelatedThreshold

/-!
# Tests for Theorems 12, 14 and 15 with the threshold of a protocol family
-/

namespace FTQCLean.AharonovBenOr.Network

open Target ComputationCode

/-- One noise rate is good for the circuits over all universal gate sets. -/
example {T : Ports} {Y : SetUp T} (hw : Y.Valid) :
    ∃ p : ℝ, 0 < p ∧ ∀ L : SetUp T, L.Valid →
      ∃ z : ∀ C : Task (Target.source L), ℕ → Seam.Panel (alphabet Y) C.start C.stop,
        (simulationFamily z).Tolerates p := by
  obtain ⟨μ, V, hμ, h⟩ := theorem14_threshold hw
  refine ⟨μ / 2, half_pos hμ, fun L hl => ?_⟩
  obtain ⟨z, -, hz⟩ := h L hl
  exact ⟨z, ProtocolFamily.tolerates_of_lt_threshold (half_pos hμ).le
    ((half_lt_self hμ).trans_le hz)⟩

run_cmd
  for n in [``Definition20.theorem12_threshold, ``theorem14_threshold,
      ``Lattice.theorem15, ``Lattice.theorem15_threshold,
      ``Lattice.theorem15_unitaryCircuit, ``Lattice.theorem15_layeredCircuit,
      ``ProtocolFamily.Tolerates.correlated,
      ``ProtocolFamily.tolerates_ofAccurate] do
    for a in ← Lean.collectAxioms n do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "{n} depends on unexpected axiom {a}"

end FTQCLean.AharonovBenOr.Network

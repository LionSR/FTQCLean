/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Hardware

/-!
# The input-width resource statement for two universal alphabets
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

/-- The source and target use the same local letters T and may have
different universal gate sets. The supplied computation code uses
arbitrary local letters Q. The resource factors measure space from
input width, depth from original depth and size from original volume. -/
theorem Definition20.theorem14_selected_dimensions
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) {Y : SetUp T} (hw : Y.Valid) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ L : SetUp T, L.Valid → ∃ C : Launch.Cost,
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
          Launch.Physical z u μ ε := by
  let _ := h.sites
  obtain ⟨Z, _, hz⟩ := h.theorem14_selected_hardware hf hq
  obtain ⟨g, a, D, hp, hall⟩ := hz T _ (Alphabet.universal_target hw)
  refine ⟨D.threshold, hp, fun L hl => ?_⟩
  obtain ⟨w, d, C, ha⟩ := hall (Fintype.card L.arity)
  refine ⟨C, fun J A B u ht ε he => ?_⟩
  obtain ⟨hA, hB⟩ := source_ports hl u
  obtain ⟨⟨z, hb⟩, hh⟩ := ha _ (source_bounded hl) J A B u ht ε he
  obtain ⟨hc, hm⟩ := hh z hb
  obtain ⟨hs, ho⟩ := source_width u
  refine ⟨z, hc.once, hc.timed, ?_, hc.work.time, hc.work.size, hc.pins, ?_, hm⟩
  · simpa only [hs] using hc.work.space
  simpa only [ho] using hc.endPins

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

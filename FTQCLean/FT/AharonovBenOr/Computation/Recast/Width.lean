/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Native
import FTQCLean.FT.AharonovBenOr.Computation.Code.Source

/-!
# Theorems 12 and 13 with the supplied procedures and the original input width
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target Recast

variable {W : SetUp Q}

/-- For each fixed bound on the arity of the source letters there
are five physical cost factors. The threshold is chosen even before
this bound. The same receipt certifies both noise models. -/
theorem Definition20.theorem12_13_recast_width (h : Definition20 G W S q ℓ)
    (hi : Inventory h (alphabet W)) (hf : W.letters.Finite) (hq : 2 * ℓ ≤ q) :
    let _ := nonempty_sites h
    ∃ (t : Definition20 (alphabet W) W S q ℓ) (Z : Seam.Installation W S G.clocked),
      Follows h t ∧ Z.Ready t ∧ 0 < Z.device.threshold ∧
      ∀ k : ℕ, ∃ (w d : ℕ) (C : Launch.Cost),
      ∀ (J : Type) (A B : Ports) (u : Net (G.letters k).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
        let _ := (Alphabet.letters_ports u).1
        let _ := (Alphabet.letters_ports u).2
        let n := Fintype.card A
        let v := u.events.length
        ∃ z, Launch.Built Z (max 1 k) w d u ε z ∧
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (z.rows.net.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (z.rows.net.events.length : ℝ) ≤ v * C.program.size.cost v ε ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost v ε ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost v ε ∧
          Launch.Physical z u Z.device.threshold ε := by
  let _ := nonempty_sites h
  obtain ⟨t, ht⟩ := hi.native
  obtain ⟨Z, hz, hp, hall⟩ :=
    t.theorem14_selected hf hq G.clocked (Recast.hardware (h := h) hi.recovery)
  refine ⟨t, Z, ht, hz, hp, fun k => ?_⟩
  obtain ⟨w, d, C, ha⟩ := hall (max 1 k)
  refine ⟨w, d, C, fun J A B u hu ε he => ?_⟩
  obtain ⟨hA, hB⟩ := Alphabet.letters_ports u
  obtain ⟨⟨z, hb⟩, hc⟩ := ha _ (G.letters_bounded k) J A B u hu ε he
  obtain ⟨hc, hm⟩ := hc z hb
  obtain ⟨hs, ho⟩ := Alphabet.letters_width u
  refine ⟨z, hb, hc.once, hc.timed, ?_, hc.work.time, hc.work.size, hc.pins, ?_, hm⟩
  · simpa only [hs] using hc.work.space
  simpa only [ho] using hc.endPins

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

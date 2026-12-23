/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Hardware
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.SourceWidth

/-!
# The input-width and polynomial-time form for two Definition 19 families
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open CircuitCode Target

variable {W : SetUp Q}

/-- A polynomial-time triple of machines produces the actual table
and both word maps on every valid precision request. All five physical
costs are for that very table. `Press.Delivery.install` allows any
realization of it with the prescribed ownership, incidence and times. -/
theorem Definition20.theorem14_selected_programs
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters)
    {Y : SetUp T} (hw : Y.Valid) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ L : SetUp T, L.Valid → L.letters.Finite →
      FinitePrecision.PolySet L.letters →
      ∃ (M : Printer (Target.source L) (alphabet Y)) (P R : Processor)
        (b : Polynomial ℕ) (C : Launch.Cost),
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source L) J A B), u.Timed →
      ∀ (j : ℕ) (ε : ℝ), Precision j ε →
        let n := Fintype.card A
        let v := u.events.length
        ∃ (l : List (Token (alphabet Y).Symbol)) (p : CircuitCode.Wiring (alphabet Y))
          (z : Seam.Panel (alphabet Y) A B),
          Press.Delivery M P R C u j (b.eval (v + j)) l p z μ ε ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (p.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (p.size : ℝ) ≤ v * C.program.size.cost v ε ∧
          (p.inputs : ℝ) ≤ n * C.input.cost v ε ∧
          (p.outputs : ℝ) ≤ n * C.output.cost v ε := by
  let _ := h.sites
  let _ := hw.alphabet_size
  obtain ⟨Z, _, hz⟩ := h.theorem14_selected_hardware_executable hf hq hp
  obtain ⟨g, a, D, hm, _, hall⟩ := hz T _ (Alphabet.universal_target hw)
  refine ⟨D.threshold, hm, fun L hl ht he => ?_⟩
  let _ := source_finite ht
  obtain ⟨k, w, d, F, M, P, R, b, _, hc⟩ := hall _ (source_poly hl he)
  refine ⟨M, P, R, b, DigitPress.bill D T k w d, fun J A B u hu j ε hj => ?_⟩
  obtain ⟨hA, hB⟩ := source_ports hl u
  obtain ⟨⟨z, hi⟩, p, _, _, hr⟩ := hc J A B u hu j ε hj
  have hd := hr z hi
  obtain ⟨hx, hy, hv, hs, hk⟩ := hd.resources
  obtain ⟨ha, ho⟩ := source_width u
  refine ⟨_, p, z, hd, ?_, hk, hs, hx, ?_⟩
  · simpa only [ha] using hv
  simpa only [ho] using hy

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

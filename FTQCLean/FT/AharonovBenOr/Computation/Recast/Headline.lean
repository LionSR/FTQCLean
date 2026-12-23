/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Universal
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Width

/-!
# The polynomial-time version with the width of the original source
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

open CircuitCode

theorem Definition20.theorem12_13_recast_programs (h : Definition20 G W S q ℓ)
    (hi : Inventory h (alphabet W)) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ k : ℕ, Finite (G.letters k).Symbol →
      (∀ g : (G.letters k).Symbol, Program.PolyKraus (G.gate g.val)) →
      ∃ (M : Printer (G.letters k).clocked G.clocked) (L R : Processor)
        (b : Polynomial ℕ) (C : Launch.Cost),
      ∀ (J : Type) (A B : Ports) (u : Net (G.letters k).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
        let j := Program.request ε
        let n := Fintype.card A
        let v := u.events.length
        (j : ℝ) ≤ 20 * Entrance.logSize v ε ∧
        ∃ (l : List (Token G.clocked.Symbol)) (p : CircuitCode.Wiring G.clocked)
          (z : Seam.Panel G.clocked A B),
          Press.Delivery M L R C u j (b.eval (v + j)) l p z μ ε ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (p.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (p.size : ℝ) ≤ v * C.program.size.cost v ε ∧
          (p.inputs : ℝ) ≤ n * C.input.cost v ε ∧
          (p.outputs : ℝ) ≤ n * C.output.cost v ε := by
  let _ := nonempty_sites h
  obtain ⟨t, Z, _, _, hm, hall, _⟩ := h.theorem12_13_recast_executable hi hf hq hp
  refine ⟨Z.device.threshold, hm, fun k ht he => ?_⟩
  let _ := finite_clock (G := G.letters k)
  obtain ⟨a, w, d, D, M, L, R, b, _, hc⟩ := hall _ (writable_letters k he)
  refine ⟨M, L, R, b, Press.bill Z a w d, fun J A B u hu ε hε => ?_⟩
  obtain ⟨hA, hB⟩ := Alphabet.letters_ports u
  have hj := Precision.request hε
  obtain ⟨⟨z, hz⟩, p, _, _, hr⟩ := hc J A B u hu _ ε hj
  have hd := hr z hz
  obtain ⟨hx, hy, hv, hs, hk⟩ := hd.resources
  obtain ⟨ha, ho⟩ := Alphabet.letters_width u
  refine ⟨hj.log u.events_pos, _, p, z, hd, ?_, hk, hs, hx, ?_⟩
  · simpa only [ha] using hv
  simpa only [ho] using hy

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

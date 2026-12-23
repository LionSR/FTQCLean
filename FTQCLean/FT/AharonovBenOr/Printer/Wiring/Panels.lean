/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Tiling

/-!
# The full panel reconstructs the disjoint union with the right gate numbers
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {i : C → X × A} {o : D → X × B} {p : Wiring G} {x : A → ℕ} {y : B → ℕ}

theorem Describes.tiles (h : Describes u x y p) (hy : Numbering (A := B) y)
    (g : Tiling u X univ v i o) {z : X → ℕ} (hz : Numbering (A := X) z)
    (hn : Fintype.card X = n + 1) :
    Describes v (productOrder (A := X) (B := A) z x ∘ i)
      (productOrder (A := X) (B := B) z y ∘ o) (p.copies n) := by
  obtain ⟨hi, ho, ht⟩ := g.dimensions
  obtain ⟨hp, hq, hr, hs⟩ := p.copy_counts n
  rw [card_univ, hn] at hi ho
  refine ⟨by rw [hp, h.inputs, hi], by rw [hq, h.outputs, ho],
    hr.trans (h.ticks.trans ht.symm), fun b => ?_⟩
  obtain ⟨e, he, hj, hv⟩ := g.panels h z b
  refine ⟨e, he, ?_, ?_⟩
  · rw [hj, hz.sum (fun j => interval (b + j * p.size) p.size), interval_panels, hn, hs]
  intro f hf t a
  have ha : a ∘ (productOrder (A := X) (B := A) z x ∘ i) =
      (fun k => a (z (i k).1 * p.inputs + x (i k).2)) := by
    rw [h.inputs]
    rfl
  rw [ha, hv f hf t a]
  refine Prod.ext ?_ ?_
  · funext k
    have hk : z (o k).1 < n + 1 := by rw [← hn]; exact hz.lt _
    have hl : y (o k).2 < p.outputs := by rw [h.outputs]; exact hy.lt _
    change (p.row b t a (z (o k).1)).1 (y (o k).2) =
      ((p.copies n).run b t a).1 (z (o k).1 * Fintype.card B + y (o k).2)
    rw [← h.outputs]
    exact (p.panel_pin n b t a hk hl).symm
  dsimp only
  rw [hz.sum (fun j => (p.row b t a j).2), hn, p.panel_gates]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

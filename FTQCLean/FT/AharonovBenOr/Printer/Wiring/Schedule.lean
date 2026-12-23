/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Decode
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Addresses

/-!
# Decoding recovers the exact synchronized schedule up to occurrence names
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem clock_index {u v : Net G J A B} (h : Reorders u v) (f : J → ℕ) :
    Reorders (u.index f) (v.index f) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => exact a.seq b
  | par _ _ a b => exact a.par b
  | ports _ i o a => exact a.ports i o
  | assoc => exact .assoc _ _ _
  | spread => exact .spread _ _ _ _
  | swap u v w z h k =>
    exact .swap (u.index f) (v.index f) (w.index f) (z.index f)
      (by rw [Net.ticks_index, Net.ticks_index, h])
      (by rw [Net.ticks_index, Net.ticks_index, k])

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

theorem Indexed.reorder {v : Net G J A B} (h : Indexed u x y p) (g : Reorders u v) :
    Indexed v x y p := by
  obtain ⟨f, hf, hu⟩ := h.realize
  refine ⟨h.inputs, h.outputs, h.ticks.trans g.ticks, f,
    ((g.events.map f).symm.trans hf), ?_⟩
  intro t a
  exact (clock_diagram (clock_index g f) t (a ∘ x)).symm.trans (hu t a)

variable {z : Rows G J A B} {l : List (Token G.Symbol)}

theorem Scheduled.parse (h : Scheduled z x y l) (hn : z.net.events.Nodup) :
    ∃ p : Wiring G, p.Parses l ∧ Indexed z.net x y p := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨p, hp, hd⟩ := hu.parses
  exact ⟨p, hp, (hd.indexed (e.events.nodup_iff.mpr hn)).reorder e⟩

theorem Scheduled.read (h : Scheduled z x y l) (hn : z.net.events.Nodup) (hp : p.Parses l) :
    Indexed z.net x y p := by
  obtain ⟨p', hp', hz⟩ := h.parse hn
  rwa [hp.unique hp']

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

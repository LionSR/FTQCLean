/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Schedule
import FTQCLean.FT.AharonovBenOr.Printer.File.Output

/-!
# Agreement of clocks and all physical edges across realizations
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-- The occurrences of both networks are numbered by the same initial
segment. The predecessor records agree as multisets, and every output
pin has the same origin. The input and output types may differ. -/
structure SameGraph (u : Net G J A B) (x : A → ℕ) (y : B → ℕ)
    (v : Net G I C D) (z : C → ℕ) (w : D → ℕ) (n : ℕ) : Prop where
  inputs : Fintype.card A = Fintype.card C
  outputs : Fintype.card B = Fintype.card D
  ticks : u.ticks = v.ticks
  nodes : ∃ (f : J → ℕ) (g : I → ℕ),
    (u.events.map f).Perm (List.range n) ∧ (v.events.map g).Perm (List.range n) ∧
    ∀ (t : ℕ) (a : Leads G),
      let l := diagram (u.index f) t (a ∘ x)
      let r := diagram (v.index g) t (a ∘ z)
      l.2 = r.2 ∧ ∀ i j, y i = w j → l.1 i = r.1 j

variable {x : A → ℕ} {y : B → ℕ} {z : C → ℕ} {w : D → ℕ}
    {u : Rows G J A B} {v : Rows G I C D}

theorem Scheduled.same {l : List (Token G.Symbol)} (h : Scheduled u x y l)
    (k : Scheduled v z w l) (hu : u.net.events.Nodup) (hv : v.net.events.Nodup) :
    SameGraph u.net x y v.net z w (count l) := by
  obtain ⟨p, hp, a⟩ := h.parse hu
  have b := k.read hv hp
  obtain ⟨f, hf, he⟩ := a.realize
  obtain ⟨g, hg, hj⟩ := b.realize
  have hh := hf.length_eq
  rw [List.length_map, List.length_range] at hh
  rw [h.occurrences, hh]
  refine ⟨a.inputs.symm.trans b.inputs, a.outputs.symm.trans b.outputs,
    a.ticks.symm.trans b.ticks, f, g, hf, hg, ?_⟩
  intro t s
  dsimp only
  rw [he t s, hj t s]
  exact ⟨rfl, fun i j h => congrArg (p.run 0 t s).1 h⟩

theorem Printer.Fabricates.same {M : Printer K G} {k : ℕ} {a : Net K L X Y}
    (h : M.Fabricates a k u x y) (h' : M.Fabricates a k v z w)
    (hu : u.net.events.Nodup) (hv : v.net.events.Nodup) :
    SameGraph u.net x y v.net z w u.net.events.length := by
  obtain ⟨l, hl, hs⟩ := h
  obtain ⟨r, hr, hs'⟩ := h'
  rw [hr.canonical hl] at hs'
  rw [← hs.occurrences]
  exact hs.same hs' hu hv

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

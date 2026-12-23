/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Agreement

/-!
# Injectivity of the canonical numbering for distinct physical occurrences
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem assignment (e : Names J) (h : (e.map Prod.fst).Nodup) :
    ∃ f : J → ℕ, Assigns e f := by
  classical
  let P (j : J) := ∃ p ∈ e, p.1 = j
  let f (j : J) := if hp : P j then hp.choose.2 else 0
  refine ⟨f, fun p hp => ?_⟩
  have hc : P p.1 := ⟨p, hp, rfl⟩
  rw [show f p.1 = hc.choose.2 by simp only [f, dite_eq_left hc]]
  exact congrArg Prod.snd (Multiset.inj_on_of_nodup_map h hc.choose hc.choose_spec.1
    p hp hc.choose_spec.2)

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

structure Indexed (u : Net G J A B) (x : A → ℕ) (y : B → ℕ) (p : Wiring G) : Prop where
  inputs : p.inputs = Fintype.card A
  outputs : p.outputs = Fintype.card B
  ticks : p.ticks = u.ticks
  realize : ∃ f : J → ℕ, (u.events.map f).Perm (List.range p.size) ∧
    ∀ (t : ℕ) (a : Leads G), diagram (u.index f) t (a ∘ x) =
      ((p.run 0 t a).1 ∘ y, (p.run 0 t a).2)

theorem Describes.indexed (h : Describes u x y p) (hn : u.events.Nodup) :
    Indexed u x y p := by
  obtain ⟨e, he, hi, hu⟩ := h.names 0
  have hc : (e.map Prod.fst).Nodup := he.symm ▸ Multiset.coe_nodup.mpr hn
  obtain ⟨f, hf⟩ := assignment e hc
  refine ⟨h.inputs, h.outputs, h.ticks, f, ?_, hu f hf⟩
  rw [List.range_eq_range', ← Multiset.coe_eq_coe, ← Multiset.map_coe, ← he, Multiset.map_map]
  exact (Multiset.map_congr rfl hf).trans hi

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

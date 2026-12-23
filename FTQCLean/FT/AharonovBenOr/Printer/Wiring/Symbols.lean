/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Route

/-!
# The ordered measurement word at the external pins
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {x : A → ℕ}

def symbols (hx : Numbering (A := A) x) (a : A → E) :=
  List.ofFn fun j => a (hx.rank.symm j)

theorem symbols_length (hx : Numbering (A := A) x) (a : A → E) :
    (symbols hx a).length = Fintype.card A := List.length_ofFn

theorem symbols_at (hx : Numbering (A := A) x) (a : A → E) (i : A) :
    (symbols hx a)[x i]? = some (a i) := by
  rw [symbols, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hx.lt _),
    List.getElem_ofFn]
  change some (a (hx.rank.symm (hx.rank i))) = _
  rw [Equiv.symm_apply_apply]

theorem symbols_inj (hx : Numbering (A := A) x) : Function.Injective (symbols (E := E) hx) := by
  intro a b h
  funext i
  exact Option.some.inj ((symbols_at hx a i).symm.trans (h.symm ▸ symbols_at hx b i))

theorem symbols_eq (hx : Numbering (A := A) x) (a : A → E) {l : List E}
    (hl : l.length = Fintype.card A) (he : ∀ i, l[x i]? = some (a i)) :
    l = symbols hx a := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < Fintype.card A
  · obtain ⟨i, rfl⟩ := hx.cover hj
    rw [he, symbols_at hx]
  rw [List.getElem?_eq_none (by rwa [hl, ← not_lt]),
    List.getElem?_eq_none (by rwa [symbols_length, ← not_lt])]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

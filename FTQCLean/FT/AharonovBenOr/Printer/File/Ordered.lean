/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Format

/-!
# From a circuit with explicit port maps to normalized files
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def normalizeToken : Token E → List (Token E)
  | .inl g => [.inl g]
  | .inr (n, p, q) =>
    if n = 1 then [adjacent, permute p q] else [.inr (n, p, q)]

def normalize (l : List (Token E)) := l.flatMap normalizeToken

theorem port_order (x : A → ℕ) :
    RouteFor (A := A) (position A) x (order A x) := by
  refine ⟨natural_order _, List.length_ofFn, fun i => ?_⟩
  rw [order, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (natural_order A).lt _),
    List.getElem_ofFn]
  change some (x ((Fintype.equivFin A).symm (Fintype.equivFin A i))) = _
  rw [Equiv.symm_apply_apply]

theorem ordered_file (u : Net G J A B) :
    Spells u (position _) (position _) (normalize (encode u)) := by
  induction u with
  | gate => exact .gate _ _
  | thenDo u v hu hv =>
    rw [encode, normalize, List.flatMap_append, List.flatMap_append]
    exact hu.seq hv
  | @both A B C D u v hu hv =>
    rw [encode, normalize, List.flatMap_append, List.flatMap_append]
    have hi := port_order (A := side A C) (concatenate (position A) (position C))
    have ho := port_order (A := side B D) (concatenate (position B) (position D))
    have hp := (hu.par hv).numbers hi ho
    rw [List.append_assoc _ [adjacent]] at hp
    exact hp
  | @wires A B C D u i o hu =>
    rw [encode, normalize, List.flatMap_append]
    exact (hu.wires i o).numbers
      (port_order (A := C) (position A ∘ i)) (port_order (A := D) (position B ∘ o))

theorem Spells.numbered {u : Net G J A B} {x y l} (h : Spells u x y l) :
    Numbering (A := A) x ∧ Numbering (A := B) y := by
  induction h with
  | gate => exact ⟨natural_order _, natural_order _⟩
  | seq _ _ h k => exact ⟨h.1, k.2⟩
  | par _ _ h k => exact ⟨h.1.side k.1, h.2.side k.2⟩
  | wires _ i o h => exact ⟨h.1.along i, h.2.along o⟩
  | numbers _ i o _ => exact ⟨i.order, o.order⟩
  | tiles _ _ _ i o _ => exact ⟨i, o⟩

theorem Spells.index {u : Net G J A B} {x y l} (h : Spells u x y l) (f : J → L) :
    Spells (u.index f) x y l := by
  induction h with
  | gate => exact .gate _ _
  | seq _ _ h k => exact (h f).seq (k f)
  | par _ _ h k => exact (h f).par (k f)
  | wires _ i o h => exact (h f).wires i o
  | numbers _ i o h => exact (h f).numbers i o
  | tiles h p z i o _ => exact h.tiles (p.index f) z i o

def specify (u : Net G J A B) {x : A → ℕ} {y : B → ℕ}
    (a : Numbering (A := A) x) (b : Numbering (A := B) y) :=
  normalize (encode u) ++ [permute (routeList x a (position A)) (routeList y b (position B))]

theorem specified (u : Net G J A B) {x : A → ℕ} {y : B → ℕ}
    (a : Numbering (A := A) x) (b : Numbering (A := B) y) :
    Spells u x y (specify u a b) :=
  (ordered_file u).numbers (route_spec a _) (route_spec b _)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Alignment
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Naming

/-!
# A common assignment of physical names at a trace boundary

The two circuits share all input names and every event name in
order. The first circuit has no outputs. The second retains the
same information for a proof-only comparison.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
structure PairedScript (R : Companion G) (u : Script G A B) (v : Script G A D) : Prop where
  empty : IsEmpty B
  matchNames : ∀ {m : ℕ} (e : (Script.tag u).keys → Fin m),
    ∃ d : (Script.tag v).keys → Fin m, (Script.name u e).events = (Script.name v d).events ∧
      ∀ o : B → D, Shadow R id o (Script.name u e) (Script.name v d)

namespace PairedScript

variable {R : Companion G} {u : Script G A B} {v : Script G A D}

theorem before (h : PairedScript R u v) (w : Script G C A) :
    PairedScript R (w.thenDo u) (w.thenDo v) := by
  refine ⟨h.empty, ?_⟩
  intro m e
  obtain ⟨d, hd, hs⟩ := h.matchNames (fun i => e (Sum.inr i))
  let f : (Script.tag (w.thenDo v)).keys → Fin m := Sum.elim (fun i => e (Sum.inl i)) d
  refine ⟨f, ?_⟩
  rw [Script.name_seq w u e, Script.name_seq w v f]
  exact ⟨congrArg (fun t => (Script.name w (fun i => e (Sum.inl i))).events ++ t) hd,
    fun o => (Shadow.same _).thenDo (hs o)⟩

theorem par {w : Script G C E} {z : Script G C F} (h : PairedScript R u v)
    (k : PairedScript R w z) : PairedScript R (u.both w) (v.both z) := by
  let he : IsEmpty (side B E) := ⟨Sum.elim h.empty.false k.empty.false⟩
  refine ⟨he, ?_⟩
  intro m e
  obtain ⟨d, hd, hs⟩ := h.matchNames (fun i => e (Sum.inl i))
  obtain ⟨f, hf, ht⟩ := k.matchNames (fun i => e (Sum.inr i))
  let g : (Script.tag (v.both z)).keys → Fin m := Sum.elim d f
  refine ⟨g, ?_⟩
  rw [Script.name_pair u w e, Script.name_pair v z g]
  refine ⟨congrArg₂ List.append hd hf, ?_⟩
  intro o
  have a := (hs (fun x => (h.empty.false x).elim)).both (ht (fun x => (k.empty.false x).elim))
  have i : onBoth (id : A → A) (id : C → C) = id := by funext x; cases x <;> rfl
  rw [i, show onBoth (fun x : B => (h.empty.false x).elim : B → D)
    (fun x : E => (k.empty.false x).elim : E → F) = o from
      funext fun x => (he.false x).elim] at a
  exact a

theorem ports (h : PairedScript R u v) (i : C ≃ A) (o : E ≃ B) (p : F ≃ D) :
    PairedScript R (u.wires i o) (v.wires i p) := by
  refine ⟨⟨fun x => h.empty.false (o x)⟩, ?_⟩
  intro m e
  obtain ⟨d, hd, hs⟩ := h.matchNames e
  exact ⟨d, hd, fun _ => (hs (fun x => (h.empty.false x).elim)).wires i o i p
    (fun _ => rfl) (fun x => (h.empty.false (o x)).elim)⟩

end PairedScript

end

end FTQCLean.AharonovBenOr.LevelReduction

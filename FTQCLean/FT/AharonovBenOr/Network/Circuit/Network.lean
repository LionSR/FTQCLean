/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Layout
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Serial
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Parallel
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Endpoints
import QICLean.Channel.KrausMap.KrausFamilyProd

/-!
# Finite Kraus circuits and their fault paths

Vertices can load or discard wires, carry multiple input and
output wires, and have private Kraus indices. There is no implicit
identity vertex. A delay on a live wire must appear in the schedule.
A replacement may be chosen by inspecting the entire physical record.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

structure Alphabet (Q : Ports) where
  Symbol : Type
  input : Symbol → Ports
  output : Symbol → Ports
  gate : ∀ g, Device Q (input g) (output g)
  complete : ∀ g, (gate g).IsTP

inductive Net (G : Alphabet Q) (J : Type) : Ports → Ports → Type 1
  | gate (j : J) (g : G.Symbol) : Net G J (G.input g) (G.output g)
  | thenDo {A B C : Ports} (u : Net G J A B) (v : Net G J B C) : Net G J A C
  | both {A B C D : Ports} (u : Net G J A B) (v : Net G J C D) :
      Net G J (side A C) (side B D)
  | wires {A B C D : Ports} (u : Net G J A B) (d : C ≃ A) (e : D ≃ B) : Net G J C D

variable {G : Alphabet Q} {J K : Type}

structure Hardware (G : Alphabet Q) (J : Type) where
  replace : J → ∀ g, Device Q (G.input g) (G.output g)
  complete : ∀ j g, (replace j g).IsTP

def Alphabet.intact (G : Alphabet Q) (J : Type) : Hardware G J :=
  ⟨fun _ => G.gate, fun _ => G.complete⟩

def tensorDevice (L : Device Q A B) (R : Device Q C D) : Device Q (side A C) (side B D) :=
  (L.prod R).reindex (split A C Q) (split B D Q)

def alphabetSpace (G : Alphabet Q) (g : G.Symbol) : Space Q (G.output g) (G.input g) :=
  Submodule.span ℂ (Set.range (G.gate g).op)

namespace Net

def run (h : J → Bool) (d : Hardware G J) : {A B : Ports} → Net G J A B → Device Q A B
  | _, _, .gate j g => if h j then d.replace j g else G.gate g
  | _, _, .thenDo u v => (v.run h d).comp (u.run h d)
  | _, _, .both u v => tensorDevice (u.run h d) (v.run h d)
  | _, _, .wires u i o => (u.run h d).reindex (move Q i) (move Q o)

/-- The only enlarged factors are the specified vertices. A marked
vertex spans all operators on precisely its own ports. -/
def path (h : J → Bool) : {A B : Ports} → Net G J A B → Space Q B A
  | _, _, .gate j g => if h j then ⊤ else alphabetSpace G g
  | _, _, .thenDo u v => serial (v.path h) (u.path h)
  | _, _, .both u v => parallel (u.path h) (v.path h)
  | _, _, .wires u i o => route o i (u.path h)

theorem run_tp (h : J → Bool) (d : Hardware G J) (c : Net G J A B) : (c.run h d).IsTP := by
  induction c with
  | gate j g =>
    rw [run]
    split
    · exact d.complete j g
    exact G.complete g
  | thenDo u v hu hv => exact hv.comp hu
  | both u v hu hv => exact (hu.prod hv).reindex _ _
  | wires u i o hu => exact hu.reindex _ _

theorem run_mem (h : J → Bool) (d : Hardware G J) (c : Net G J A B) :
    ∀ i, (c.run h d).op i ∈ c.path h := by
  induction c with
  | gate j g =>
    have hgate (a : Bool) :
        let T := if a then d.replace j g else G.gate g
        ∀ i, T.op i ∈ (if a then ⊤ else alphabetSpace G g) := by
      cases a with
      | false => exact fun i => Submodule.subset_span ⟨i, rfl⟩
      | true => exact fun _ => Submodule.mem_top
    exact hgate (h j)
  | thenDo u v hu hv => exact fun i => serial_mem (hv i.1) (hu i.2)
  | both u v hu hv => exact fun i => parallel_mem (hu i.1) (hv i.2)
  | wires u i o hu => exact fun j => route_mem o i (hu j)

/-- Transport location names without changing any ports. -/
def index (f : J → K) : {A B : Ports} → Net G J A B → Net G K A B
  | _, _, .gate j g => .gate (f j) g
  | _, _, .thenDo u v => .thenDo (u.index f) (v.index f)
  | _, _, .both u v => .both (u.index f) (v.index f)
  | _, _, .wires u i o => .wires (u.index f) i o

theorem path_index (f : J → K) (h : K → Bool) (c : Net G J A B) :
    (c.index f).path h = c.path (h ∘ f) := by
  induction c <;> simp_all only [index, path, Function.comp_apply]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction

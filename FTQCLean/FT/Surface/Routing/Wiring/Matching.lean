/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Links

/-!
# Internal wiring as a partial matching of physical operands

A gate can use two operands at the same fault address. Each
operand can have at most one predecessor and one successor. We
join such matchings only at unoccupied input and output ports.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace Wiring

structure Matching (A : Type) where
  edge : A → A → Prop
  forward : ∀ {a b c}, edge a b → edge a c → b = c
  backward : ∀ {a b c}, edge a c → edge b c → a = b

namespace Matching

variable {A I : Type} {F G : Matching A} {t : A → ℕ}

def source (F : Matching A) (a : A) := ∀ b, ¬ F.edge b a

def sink (F : Matching A) (a : A) := ∀ b, ¬ F.edge a b

def timed (F : Matching A) (t : A → ℕ) :=
  ∀ ⦃a b⦄, F.edge a b → t b = t a + 1

def disjoint (F G : Matching A) :=
  ∀ ⦃a b⦄, G.edge a b → F.sink a ∧ F.source b

def add (F G : Matching A) (h : F.disjoint G) : Matching A where
  edge a b := F.edge a b ∨ G.edge a b
  forward := by
    rintro a b c (p|p) (q|q)
    · exact F.forward p q
    · exact ((h q).1 _ p).elim
    · exact ((h p).1 _ q).elim
    exact G.forward p q
  backward := by
    rintro a b c (p|p) (q|q)
    · exact F.backward p q
    · exact ((h q).2 _ p).elim
    · exact ((h p).2 _ q).elim
    exact G.backward p q

theorem timed.add (f : F.timed t) (g : G.timed t) (h : F.disjoint G) :
    (F.add G h).timed t := fun _ _ e => Or.elim e (fun a => f a) (fun a => g a)

theorem source.add {a : A} (f : F.source a) (g : G.source a) (h : F.disjoint G) :
    (F.add G h).source a := fun b e => Or.elim e (f b) (g b)

theorem sink.add {a : A} (f : F.sink a) (g : G.sink a) (h : F.disjoint G) :
    (F.add G h).sink a := fun b e => Or.elim e (f b) (g b)

def pair (p q : I ↪ A) : Matching A where
  edge a b := ∃ i, p i = a ∧ q i = b
  forward := by
    rintro _ _ _ ⟨i, rfl, rfl⟩ ⟨j, h, rfl⟩
    exact congrArg q (p.injective h).symm
  backward := by
    rintro _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, h⟩
    exact congrArg p (q.injective h).symm

theorem timed_pair {p q : I ↪ A} (h : ∀ i, t (q i) = t (p i) + 1) :
    (pair p q).timed t := by
  rintro _ _ ⟨i, rfl, rfl⟩
  exact h i

theorem disjoint_pair {p q : I ↪ A} (h : ∀ i, F.sink (p i)) (g : ∀ i, F.source (q i)) :
    F.disjoint (pair p q) := by
  rintro _ _ ⟨i, rfl, rfl⟩
  exact ⟨h i, g i⟩

end Matching

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

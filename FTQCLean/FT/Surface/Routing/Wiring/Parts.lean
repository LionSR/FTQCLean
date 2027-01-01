/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Matching

/-!
# Wiring many disjoint components

Local operand maps preserve the two sides of a coupled location.
Their addresses are disjoint even when the corresponding
physical layers occur at the same instant.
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

abbrev Pin (A : Type) := A × Bool

variable {A B I : Type}

def pins (e : B ↪ A) : Pin B ↪ Pin A := e.prodMap (.refl _)

structure Part (A : Type) where
  Port : Type
  atPort : Port ↪ A
  localEdges : Matching Port

namespace Part

variable (D : I → Part A)

def separate := ∀ ⦃i j⦄ (a : (D i).Port) (b : (D j).Port),
  (D i).atPort a = (D j).atPort b → i = j

def parallel (h : separate D) : Matching A where
  edge x y := ∃ i a b, (D i).atPort a = x ∧ (D i).atPort b = y ∧ (D i).localEdges.edge a b
  forward := by
    rintro _ _ _ ⟨i, a, b, rfl, rfl, p⟩ ⟨j, c, d, e, rfl, q⟩
    obtain rfl := h c a e
    obtain rfl := (D _).atPort.injective e
    exact congrArg (D _).atPort ((D _).localEdges.forward p q)
  backward := by
    rintro _ _ _ ⟨i, a, b, rfl, rfl, p⟩ ⟨j, c, d, rfl, e, q⟩
    obtain rfl := h d b e
    obtain rfl := (D _).atPort.injective e
    exact congrArg (D _).atPort ((D _).localEdges.backward p q)

variable (h : separate D)

theorem link {i : I} {a b : (D i).Port} (e : (D i).localEdges.edge a b) :
    (parallel D h).edge ((D i).atPort a) ((D i).atPort b) :=
  ⟨i, a, b, rfl, rfl, e⟩

theorem source {i : I} {a : (D i).Port} (e : (D i).localEdges.source a) :
    (parallel D h).source ((D i).atPort a) := by
  rintro _ ⟨j, b, c, rfl, eq, g⟩
  obtain rfl := h c a eq
  obtain rfl := (D _).atPort.injective eq
  exact e _ g

theorem sink {i : I} {a : (D i).Port} (e : (D i).localEdges.sink a) :
    (parallel D h).sink ((D i).atPort a) := by
  rintro _ ⟨j, b, c, eq, rfl, g⟩
  obtain rfl := h b a eq
  obtain rfl := (D _).atPort.injective eq
  exact e _ g

theorem timed {t : A → ℕ} (g : ∀ i, (D i).localEdges.timed (t ∘ (D i).atPort)) :
    (parallel D h).timed t := by
  rintro _ _ ⟨i, a, b, rfl, rfl, e⟩
  exact g i e

end Part

theorem Matching.timed.shift {F : Matching B} {t : B → ℕ} (h : F.timed t)
    {f : B → ℕ} (c : ℕ) (e : ∀ x, f x = c + t x) : F.timed f := by
  intro a b g
  rw [e, e, h g, add_assoc]

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

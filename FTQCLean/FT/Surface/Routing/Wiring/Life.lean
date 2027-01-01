/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Carrier

/-!
# Lifetimes in the allocated bank

Every used operand lies on a chain from birth to retirement. The
chain contains a physical occurrence in every intervening layer.
Two different births can receive the same physical name only when
the first lifetime has already ended.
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

namespace Flow

variable (C : Flow K r n k)

variable {a b c d : Leg K r n k}

theorem birth (h : C.used a) : ∃ b, C.born b ∧ C.Chain b a := by
  suffices ∀ t, instant a ≤ t → ∃ b, C.born b ∧ C.Chain b a from this _ le_rfl
  intro t
  induction t generalizing a with
  | zero =>
    intro e
    exact ⟨a, C.initial h (Nat.eq_zero_of_le_zero e), .refl⟩
  | succ t ih =>
    intro e
    rcases C.birth_or_link h with p|⟨q, link, _⟩
    · exact ⟨a, p, .refl⟩
    have := C.next link
    obtain ⟨b, hb, past⟩ := ih (C.connected link).1 (by omega)
    exact ⟨b, hb, .tail past link⟩

theorem retirement (h : C.used a) : ∃ d, C.retires d ∧ C.Chain a d := by
  have bound (p : Leg K r n k) : instant p < depth K r k := Epoch.before p.1
  suffices ∀ t, depth K r k ≤ instant a + 1 + t → ∃ d, C.retires d ∧ C.Chain a d from
    this (depth K r k) (by omega)
  intro t
  induction t generalizing a with
  | zero =>
    intro e
    have := bound a
    exact ⟨a, C.final h (by omega), .refl⟩
  | succ t ih =>
    intro e
    rcases C.retire_or_link h with p|⟨q, link, _⟩
    · exact ⟨a, p, .refl⟩
    have := C.next link
    obtain ⟨d, hd, later⟩ := ih (C.connected link).2 (by omega)
    exact ⟨d, hd, later.head link⟩

theorem end_to_end (h : C.used a) :
    ∃ b d, C.born b ∧ C.retires d ∧ C.Chain b a ∧ C.Chain a d ∧
      C.wire b = C.wire a ∧ C.wire a = C.wire d ∧
        ∀ t, instant b ≤ t → t ≤ instant d →
          ∃ u, C.used u ∧ instant u = t ∧ C.wire u = C.wire a := by
  obtain ⟨b, hb, past⟩ := C.birth h
  obtain ⟨d, hd, later⟩ := C.retirement h
  refine ⟨b, d, hb, hd, past, later, (C.continuous past).1, (C.continuous later).1, ?_⟩
  intro t l r
  obtain ⟨u, hu, g, _⟩ := C.carries_live (past.trans later) t l r
  refine ⟨u, ?_, hu, (C.continuous g).1.symm.trans (C.continuous past).1⟩
  rcases g.cases_tail with rfl|⟨_, _, link⟩
  · exact hb.1
  exact (C.connected link).2

theorem retire_before_reuse (h : C.Chain a b) (nxt : C.born c) (ne : a ≠ c)
    (earlier : instant a ≤ instant c) (same : C.wire a = C.wire c) :
    instant b < instant c := by
  by_contra! bad
  obtain ⟨u, eq, prev, _⟩ := C.carries_live h (instant c) earlier bad
  have hu := C.distinct eq ((C.continuous prev).1.symm.trans same)
  subst u
  rcases prev.cases_tail with rfl|⟨q, _, link⟩
  · exact ne rfl
  exact nxt.2 ⟨q, link⟩

end Flow

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

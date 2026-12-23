/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Synthesis

/-!
# Explicit source and target adapters and the two physical boundaries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

open Entrance

variable {K' : Alphabet R} {Z : Alphabet T} {u : Net K' J A B} {ε : ℝ}

def encodedPort (c : Coding Q S) (a : Adapter R (words Y Q))
    (g : Adapter Q (words X T)) (r : ℕ) (A : Ports) :=
  ((injectDigits g _).comp (c.load r (grid A Y))).comp (injectDigits a A)

def decodedPort (c : Coding Q S) (a : Adapter R (words Y Q))
    (g : Adapter Q (words X T)) (r : ℕ) (B : Ports) :=
  (readDigits a B).comp ((c.unpack r (grid B Y)).comp (readDigits g _))

def sourceBill (P : Budget) (Y : Ports) :=
  Budget.mk (enlargeBill P.space (Fintype.card Y)) P.time P.size

theorem register_bill (X : Ports) {a : Adapter R (words Y Q)} {P : Polylog}
    (h : ∀ U : Ports, (Fintype.card (region S r U) : ℝ) ≤
      Fintype.card U * P.cost (a.expand u).events.length ε) (he : 0 < ε) (B : Ports) :
    (Fintype.card (grid (region S r (grid B Y)) X) : ℝ) ≤
      Fintype.card B *
        (enlargeBill P (Fintype.card Y * Fintype.card X)).cost u.events.length ε := by
  have hh := h (grid B Y)
  rw [a.events, grid_card] at hh
  rw [grid_card]
  exact charge_factors u.events_pos he hh

theorem two_dimensions [Nonempty S] {p : ℕ} {P : Book G S m} {c : Coding Q S} {D : Companion G}
    (h : P.LocalRule c.cut 1) (hp : P.Aligned D) (hs : P.Schedule t p)
    (ht : 1 ≤ t) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (complete : ∀ (I : Type) (X Y : Ports) (z : Net G I X Y), Completed D z)
    (a : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (Z' : JointBackend (g.gates G) Z (accuracyIndex m 1))
    (hl : Script.Library (a.gates K') G w d) (hu : u.Timed) (he : 0 < ε) :
    ∃ (r : ℕ) (I : Ports) (z : Rows Z I
        (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)),
      (sourceBill (expandBill (charges w d p t m 1 1 1).increase
        (Fintype.card X * Z'.width) Z'.ticks Z'.slots) Y).Holds u z.net u.space ε ∧
      (∀ U : Ports, (Fintype.card (grid (region S r (grid U Y)) X) : ℝ) ≤
        Fintype.card U * (enlargeBill (charge w d (Fintype.card S) 1).increase
          (Fintype.card Y * Fintype.card X)).cost u.events.length ε) ∧
      Implemented (encodedPort c a g r A) (decodedPort c a g r B) z u Z'.threshold ε := by
  obtain ⟨r, I, z, hc, hr, hz⟩ := synthesize_backend h hp hs ht hb hm complete g Z' hl
    ((a.timed u).mpr hu) he
  exact ⟨r, I, z, original_bill hc he, register_bill (u := u) (a := a) X hr he,
    hz.adapt (injectDigits_tp a A) (readDigits_tp a B) (digit_source a u) he.le⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

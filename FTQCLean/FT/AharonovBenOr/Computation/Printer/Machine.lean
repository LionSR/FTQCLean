/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Bounds
import FTQCLean.FT.AharonovBenOr.Printer.File.Output

/-!
# A printed channel includes a complete schedule for its actual implementation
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

open PhysicalClock Entrance CircuitCode

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {K' : Alphabet R} {u : Net K' J A B} {Z : Alphabet T}

structure OpenOutput (M : Printer K' Z) (C : Budget) (E : Polylog)
    (c : Coding Q S) (a : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (u : Net K' J A B) (k r : ℕ) {I : Ports} (z : Rows Z I
      (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)) (μ ε : ℝ) : Prop where
  file : M.Fabricates u k z (hardwareOrder Y S X r A) (hardwareOrder Y S X r B)
  resource : C.Holds u z.net u.space ε
  registers : ∀ U : Ports, (Fintype.card (grid (region S r (grid U Y)) X) : ℝ) ≤
    Fintype.card U * E.cost u.events.length ε
  accurate : Implemented (encodedPort c a g r A) (decodedPort c a g r B) z u μ ε

theorem OpenOutput.recover {M : Printer K' Z} {C : Budget} {E : Polylog}
    {a : Adapter R (words Y Q)} {g : Adapter Q (words X T)}
    {I : Ports} {z : Rows Z I
      (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)} {μ : ℝ}
    (h : OpenOutput M C E c a g u k r z μ ε)
    {l : List (Token Z.Symbol)} (hl : M.Halts (query u k) l) :
    count l = z.net.events.length ∧
    ∃ b : Net Z I (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X),
      Spells b (hardwareOrder Y S X r A) (hardwareOrder Y S X r B) l ∧
      b.Timed ∧ b.events.Nodup ∧ CircuitCode.graph b = CircuitCode.graph z.net :=
  h.file.output h.accurate.timed h.accurate.once hl

def printedBill (q w d p a m e f t l : ℕ) (Y : Ports) : Budget :=
  adjusted q (sourceBill (expandBill (charges w d p a m 1 1 1) (e * f) t l) Y)

def printedRegister (q w d n j i : ℕ) :=
  raiseCharge q (enlargeBill (charge w d n 1) (j * i))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

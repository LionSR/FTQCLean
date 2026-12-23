/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Cost
import FTQCLean.FT.AharonovBenOr.Printer.File.Schedule

/-!
# The script presents the graph run by the calibrated hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam

variable [Nonempty S] [Nonempty A] [Nonempty B]
    {h : Definition20 (Target.alphabet W) W S q ℓ} {Z : Installation W S H}
    {D : Synthesis W G w d} {z : Seam.Panel H A B} {u : Net G J A B} {j : ℕ}

/-- A script determines the wiring, the ordered input copies, and the
reader on ordered output pins. The scheduling witness can regroup gates
only when tick numbers and the incidence graph are preserved. -/
def Matches (Z : Installation W S H) (r n : ℕ) (z : Seam.Panel H A B)
    (l : List (Token H.Symbol)) :=
  ∃ (a : z.pins → ℕ) (e : z.outputs ≃ region S r B),
    Raw A z.pins (position A) z.source a n ∧
    (∀ y : Wire z.outputs Q, z.read y = Z.code.reader.ballot r B (y ∘ e.symm)) ∧
    Scheduled z.rows a (regionOrder S r (position B) ∘ e) l

theorem laid_out {U : Net (Target.alphabet W).clocked I start (grid Q A)}
    {V : Net (Target.alphabet W).clocked I (grid Q A) B}
    {l a} (hu : Spells U (position start) (entries (A := A) Q (position A)) l)
    (hv : Spells V (entries (A := A) Q (position A)) (position B) a)
    (hz : Launch.LaidOut Z r U V z) :
    let t := U.ticks * Z.code.period ^ r
    Matches Z r (copiesPer S r t) z
      (expandFile Z.device.compiler (body Z.code.book Z.code.reader W.blank r t
        (Fintype.card A) (Fintype.card B) l a)) := by
  classical
  intro t
  obtain ⟨d, hd, Y, rfl⟩ := hz
  obtain ⟨i, hi, hh⟩ := protected_script Z.code.book Z.code.reader W.blank
    (natural_order A) hu hv hd
  have he : (bankOut Z.code.book r U B).ticks = t :=
    bank_ticks Z.code.book r U Z.code.schedule
  rw [← he]
  exact ⟨i, .refl _, hi, fun _ => rfl, _, expand_file Z.device.compiler hh, Y.orders⟩

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Machine
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Cost
import FTQCLean.FT.AharonovBenOr.Printer.File.Checked
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Tableau

/-!
# The printed incidence graph of every digit-converting layout
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Press

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    {L : Synthesis W (a.gates V) w d} {z : Seam.Panel Y A B}
    {h : Definition20 (Target.alphabet W) W S q ℓ} {u : Net V J A B} {j : ℕ}

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty E]

def decodePins (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    (Z : Installation W S H) (r : ℕ) (B : Ports) :=
  a.read (B := B) ∘ Z.code.reader.ballot r (grid B X) ∘ g.read

def Matches (_D : Transit.Backend Z g Y) (a : Adapter T (words X Q)) (r n : ℕ)
    (z : Seam.Panel Y A B) (l : List (Token Y.Symbol)) :=
  ∃ (i : z.pins → ℕ) (e : z.outputs ≃ grid (region S r (grid B X)) E)
    (p : CircuitCode.Wiring Y),
    Raw A z.pins (position A) z.source i n ∧ Numbering (A := z.pins) i ∧
    (∀ y : Wire z.outputs T, z.read y = decodePins g a Z r B (y ∘ e.symm)) ∧
    p.Parses l ∧ Indexed z.rows.net i (hardwareOrder X S E r B ∘ e) p

theorem laid_out {U : Net (Target.alphabet W).clocked I start (grid Q (grid A X))}
    {V : Net (Target.alphabet W).clocked I (grid Q (grid A X)) (grid B X)}
    {l b} (hu : Spells U (position start)
      (entries (A := grid A X) Q (CircuitCode.blocksOf X (position A))) l)
    (hv : Spells V (entries (A := grid A X) Q (CircuitCode.blocksOf X (position A)))
      (CircuitCode.blocksOf X (position B)) b)
    (hd : Vacant D.compiler) (ho : z.rows.net.events.Nodup)
    (hz : Transit.OnHardware D a r U V z) :
    let t := U.ticks * Z.code.period ^ r
    Matches D a r (Fintype.card E * copiesPer S r t * Fintype.card X) z
      (expandFile D.compiler (body W.blank g a Z.code.book Z.code.reader r t
        (Fintype.card A) (Fintype.card B) l b)) := by
  classical
  intro t
  obtain ⟨d, hy, q, rfl⟩ := hz
  obtain ⟨i, hi, hn, p, hp, hh⟩ := protected_script W.blank g a Z.code.book Z.code.reader
    (natural_order A) D.schedule hd hu hv hy
  have he : (bankOut Z.code.book r U (grid B X)).ticks = t :=
    bank_ticks Z.code.book r U Z.code.schedule
  rw [← he]
  exact ⟨i, .refl _, p, hi, hn, fun _ => rfl, hp,
    (hh.indexed (q.orders.events.nodup_iff.mpr ho)).reorder q.orders⟩

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

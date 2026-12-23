/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Stripes
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Segments
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Registers

/-!
# Producing the entire timed memory bank with explicit pin order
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

def byColumn (x : S → ℕ) (y : A → ℕ) (i : grid A S) := x i.2 * Fintype.card A + y i.1

theorem column_order {p : S → ℕ} {a : A → ℕ}
    (hp : Numbering (A := S) p) (ha : Numbering (A := A) a) :
    Numbering (A := grid A S) (byColumn (S := S) (A := A) p a) :=
  (hp.product ha).along (C := grid A S) (Equiv.prodComm A S)

theorem spread_file (S : Ports) [Nonempty S] {u : Net G J A B} {a b l}
    (h : Spells u a b l) {p : S → ℕ} (hp : Numbering (A := S) p) :
    Spells (spread u S).net (byColumn (S := S) (A := A) p a)
      (byColumn (S := S) (A := B) p b) (repeatFile (Fintype.card S) l) :=
  h.tiles (rack_columns u (S := S) (fun i => label S J i)) hp
    (column_order hp h.numbered.1) (column_order hp h.numbered.2)

theorem column_one (p : S → ℕ) :
    (byColumn (S := S) (A := one) p (position one)) ∘ (fun i : S => ((), i)) = p := by
  funext i
  have hh : position one () < 1 := (natural_order one).lt ()
  change p i * Fintype.card Unit + position one () = _
  rw [Fintype.card_unit, Nat.mul_one]
  omega

def arrayFile (x : Q) (t n : ℕ) := repeatFile n (tape x t)

theorem array_fast (x : Q) (e : (alphabet x).Symbol ≃ Fin n) :
    Fast₂ unary unary (file (symbol e)) (arrayFile x) :=
  (flexible_repeat _).comp Fast.snd ((tape_fast x e).comp Fast.fst)

theorem array_script (x : Q) (ht : 0 < t) (S : Ports) [Nonempty S]
    {p : S → ℕ} (hp : Numbering (A := S) p) :
    let z := Selector.memory x t ht
    Fintype.card z.pins = copies t ∧
    ∃ a : z.pins → ℕ, Numbering (A := z.pins) a ∧
      Spells (z.net S) (byColumn (S := S) (A := z.pins) p a) p
        (arrayFile x t (Fintype.card S)) := by
  intro z
  obtain ⟨hc, a, ha⟩ := memory_script x ht
  have hr := spread_file S ha hp
  have h := hr.wires (Equiv.refl _) (Launch.readOrder S)
  have he : byColumn (S := S) (A := one) p (position one) ∘ Launch.readOrder S = p :=
    column_one (S := S) p
  rw [he] at h
  exact ⟨hc, a, ha.numbered.1, h⟩

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

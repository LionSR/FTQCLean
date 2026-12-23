/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Vacant
import FTQCLean.FT.AharonovBenOr.Printer.Raw.File

/-!
# Canonical substitution at an arbitrary closed input boundary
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

open InputMap

theorem unprimed {Z : Implementation (alphabet G) H n} (hz : Vacant Z)
    (u : Net G J A B) (p : Plan Q A) (ha : IsEmpty A) :
    Z.expand (u.primeInputs p) = Z.expand (u.primeInputs none) := by
  induction u with
  | gate j i =>
    exact congrArg (fun v => v.index (Prod.mk j)) (hz i p ha)
  | thenDo u v hu hv =>
    rw [Net.primeInputs, Net.primeInputs, Implementation.expand, Implementation.expand, hu _ ha]
  | both u v hu hv =>
    have hl := hu (along p Sum.inl) ⟨fun i => ha.false (.inl i)⟩
    have hr := hv (along p Sum.inr) ⟨fun i => ha.false (.inr i)⟩
    rw [Net.primeInputs, Net.primeInputs, Implementation.expand, Implementation.expand, hl, hr]
    rfl
  | wires u i o hu =>
    have hh := hu (along p i.symm) ⟨fun j => ha.false (i.symm j)⟩
    rw [Net.primeInputs, Net.primeInputs, Implementation.expand, Implementation.expand, hh]
    rfl

theorem prepared (g : Adapter Q (words E T)) {V : Alphabet T}
    {Z : Implementation (alphabet (g.gates G)) V n} (hz : Vacant Z)
    {u : Net G J A B} {a b l} (hu : Spells u a b l)
    (p : Plan T (grid A E)) (ha : IsEmpty A) :
    RawRead g Z u p a b (laterFile g G l) := by
  unfold RawRead
  rw [unprimed hz (g.expand u) p ⟨fun i => ha.false i.1⟩]
  exact (expand_file Z (digit_file g hu).ordinary).parses

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

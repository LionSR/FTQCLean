/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.File
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Machine

/-!
# A polynomial-time circuit printer for the digit-converting hardware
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

open Selector Press

variable [Nonempty S] (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V Y : Alphabet T} (D : Bank (Launch.symbols (a.gates V) x) G w d)
    (P : Book G S m) (R : Reader G S m)
    (Z : Implementation (InputMap.alphabet (g.gates (menu G x))) Y s)
    (k c : ℕ) {period : ℕ} (ht : 0 < period)

include ht in
theorem machine [Finite V.Symbol] [Finite G.Symbol] :
    ∃ M : Printer V Y, ∀ u, M.Halts u (printed x g a D P R Z k period c u) := by
  let _ := Fintype.ofFinite V.Symbol
  let _ := Fintype.ofFinite G.Symbol
  let _ : Finite (g.gates (menu G x)).Symbol := menu_finite G x
  let _ : Finite (InputMap.alphabet (g.gates (menu G x))).Symbol := input_symbols
  let _ := Fintype.ofFinite (InputMap.alphabet (g.gates (menu G x))).Symbol
  let e := Fintype.equivFin V.Symbol
  let f := Fintype.equivFin G.Symbol
  let h := Fintype.equivFin (InputMap.alphabet (g.gates (menu G x))).Symbol
  obtain ⟨U, hs, hv⟩ := finite_menu (bodyFile Z)
  obtain ⟨b, hb⟩ := dictionary hs
  have hc := (expand_fast Z h b).comp (paper_fast x g a D P R k c ht e f _)
  obtain ⟨M, q, hq⟩ := hc.budget (Bound.same _)
  exact ⟨⟨symbol e, b, U, M, q, input_inj (symbol_inj e), hs, restricted_file hb⟩,
    fun u => ⟨hv 1 _, hq u⟩⟩

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
